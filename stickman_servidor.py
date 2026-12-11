# -*- coding: utf-8 -*-
# STICKMAN FIGHT - servidor de AMIGOS (busca de contas e pedidos de amizade online)
# + CONVITES DE PARTIDA e SALA da luta online (veja "convites" e "sala" mais abaixo)
#
# Só usa a biblioteca padrão do Python (nada para instalar). Como rodar, num computador/servidor
# que fique ligado e que os outros jogadores consigam acessar:
#
#     python stickman_servidor.py            (porta 8765 + SALA na 8766)
#     python stickman_servidor.py 9000       (outra porta: a SALA fica na porta seguinte, 9001)
#
# São DUAS portas: a do HTTP (contas, amigos, convites) e a da SALA (TCP), que liga os dois aparelhos
# durante a luta. No jogo, SALA_PORTA tem que ser a porta da SALA (padrão 8766). Pela internet as duas
# precisam estar abertas (redirecionamento no roteador, VPS...). Um túnel só de HTTPS não serve para a
# SALA: ela precisa de uma porta TCP de verdade (ex.: Tailscale, VPS, ou túnel TCP).
#
# Depois, no stickman_fight.py, coloque o endereço em SERVIDOR_URL, por exemplo:
#     SERVIDOR_URL = "http://192.168.0.10:8765"        (mesma rede Wi-Fi)
#     SERVIDOR_URL = "https://meu-servidor.exemplo.com"  (na internet, de preferência com HTTPS)
#
# IMPORTANTE: este servidor fala HTTP simples. Pela internet, ponha ele atrás de um HTTPS
# (nginx/Caddy, Cloudflare Tunnel, Tailscale...), senão nome e senha viajam sem proteção.
#
# O que o servidor guarda (arquivo stickman_online.json): nome, ID, senha embaralhada (PBKDF2),
# lista de amigos e pedidos, e também as MOEDAS e o PROGRESSO de cada conta (personagens comprados,
# espadas, níveis...). O jogo envia isso sozinho sempre que algo muda e baixa de novo ao entrar na conta.
# O que ele mostra para os outros jogadores na busca: só NOME e ID (moedas e progresso são privados).

import hashlib
import json
import os
import random
import secrets
import socket
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BASE = os.path.dirname(os.path.abspath(__file__))
ARQUIVO = os.path.join(os.environ.get("DADOS_DIR") or BASE, "stickman_online.json")   # na nuvem: DADOS_DIR = pasta com disco que não apaga
# Porta: argumento > variável PORT (Render, Railway, Fly... definem sozinhos) > 8765
if len(sys.argv) > 1 and sys.argv[1].isdigit():
    PORTA = int(sys.argv[1])
elif os.environ.get("PORT", "").isdigit():
    PORTA = int(os.environ["PORT"])
else:
    PORTA = 8765
PORTA_SALA = PORTA + 1      # porta da SALA da partida online (no jogo: SALA_PORTA)

NOME_MAX = 12
SENHA_MIN, SENHA_MAX = 4, 16
VOLTAS = 60000
MAX_CORPO = 8192            # bytes que uma requisição pode ter
MAX_CHAVES = 120            # quantidade máxima de itens no progresso / nas moedas de uma conta
MOEDA_MAX = 10 ** 7         # limite de moedas por tipo (evita número absurdo)
PROG_NUM_MAX = 10 ** 6      # limite de valores numéricos do progresso (níveis etc.)
MAX_RESULTADOS = 20         # quantas contas a busca devolve
MAX_PEDIDOS_ENVIADOS = 50   # pedidos pendentes ao mesmo tempo, por conta
TOKEN_VALE = 12 * 3600      # segundos que o login vale
TENTATIVAS_MAX = 8          # senhas erradas seguidas (por conta) antes de esperar
TENTATIVAS_ESPERA = 60      # segundos de espera depois disso

ONLINE_SEG = 15             # conta vista nos últimos X segundos = ONLINE (o jogo procura convites a cada 2,5 s)
CONVITE_SEG = 60            # convite de partida sem resposta expira
SALA_SEG = 90               # tempo para os dois entrarem na sala depois do aceite
SALA_LINHA_MAX = 2048       # tamanho máximo da 1ª linha (entrada) na sala

TRAVA = threading.Lock()
TOKENS = {}                 # token -> (nome, expira_em)
ERROS_SENHA = {}            # nome -> (quantidade, desde)
VISTO = {}                  # id -> última vez que a conta falou com o servidor (para mostrar ONLINE)
CONVITES = {}               # convite -> dict(de, para, estado, sala, criado)    (só na memória)
SALAS = {}                  # sala -> dict(host, guest, criado, conns)           (só na memória)


def norm(txt):
    return " ".join(str(txt).split()).upper()


def hash_senha(senha, salt_hex):
    return hashlib.pbkdf2_hmac("sha256", senha.upper().encode("utf-8"),
                               bytes.fromhex(salt_hex), VOLTAS).hex()


def ler():
    try:
        with open(ARQUIVO, "r", encoding="utf-8") as fh:
            db = json.load(fh)
        if isinstance(db, dict) and isinstance(db.get("contas"), dict):
            return db
    except FileNotFoundError:
        pass
    except Exception:
        try:
            os.replace(ARQUIVO, ARQUIVO + ".bak")      # arquivo corrompido: guarda cópia
        except Exception:
            pass
    return {"contas": {}}


def gravar(db):
    tmp = ARQUIVO + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(db, fh)
    os.replace(tmp, ARQUIVO)


def novo_id(db):
    usados = set(str(c["id"]) for c in db["contas"].values())
    rng = random.SystemRandom()
    digitos = 6
    while True:
        for _ in range(200):
            n = str(rng.randint(10 ** (digitos - 1), 10 ** digitos - 1))
            if n not in usados:
                return n
        digitos += 1


def por_id(db, cid):
    for c in db["contas"].values():
        if str(c["id"]) == str(cid):
            return c
    return None


def publico(c):
    return {"nome": c["nome"], "id": str(c["id"])}


def conta_do_token(db, token):
    info = TOKENS.get(token)
    if not info or info[1] < time.time():
        TOKENS.pop(token, None)
        return None
    return db["contas"].get(info[0])


# ------------------------------------------------------------- ações --------
def acao_entrar(db, d):
    """Entra na conta online; se o nome ainda não existe, cria (com a mesma senha do jogo)."""
    nome = norm(d.get("nome", ""))
    senha = str(d.get("senha", ""))
    if not nome or len(nome) > NOME_MAX or not all(ch.isalnum() or ch == " " for ch in nome):
        return 400, {"erro": "NOME INVÁLIDO"}
    if not (SENHA_MIN <= len(senha) <= SENHA_MAX) or " " in senha:
        return 400, {"erro": "SENHA INVÁLIDA"}
    qtd, desde = ERROS_SENHA.get(nome, (0, 0))
    if qtd >= TENTATIVAS_MAX and time.time() - desde < TENTATIVAS_ESPERA:
        return 429, {"erro": "MUITAS TENTATIVAS, ESPERE UM POUCO"}
    conta = db["contas"].get(nome)
    if conta is None:
        salt = secrets.token_hex(16)
        conta = {"nome": nome, "id": novo_id(db), "salt": salt, "senha": hash_senha(senha, salt),
                 "amigos": [], "recebidos": [], "enviados": [], "progresso": {}, "moedas": {}}
        db["contas"][nome] = conta
        gravar(db)
    elif not secrets.compare_digest(hash_senha(senha, conta["salt"]), conta["senha"]):
        ERROS_SENHA[nome] = (qtd + 1 if time.time() - desde < TENTATIVAS_ESPERA else 1, time.time())
        return 403, {"erro": "NOME JÁ USADO ONLINE (SENHA DIFERENTE)"}
    ERROS_SENHA.pop(nome, None)
    token = secrets.token_hex(24)
    TOKENS[token] = (nome, time.time() + TOKEN_VALE)
    return 200, {"token": token, "nome": conta["nome"], "id": str(conta["id"])}


def acao_buscar(db, eu, d):
    q = norm(d.get("q", ""))
    if not q:
        return 400, {"erro": "DIGITE UM NOME OU ID"}
    achados = []
    for c in db["contas"].values():
        if c is eu:
            continue
        if q == str(c["id"]) or q in c["nome"]:
            achados.append(c)
    achados.sort(key=lambda c: (c["nome"] != q, c["nome"]))        # nome exato primeiro
    amigos, env, rec = set(eu["amigos"]), set(eu["enviados"]), set(eu["recebidos"])
    saida = []
    for c in achados[:MAX_RESULTADOS]:
        cid = str(c["id"])
        rel = "amigo" if cid in amigos else ("enviado" if cid in env else ("recebido" if cid in rec else "nenhum"))
        item = publico(c)
        item["rel"] = rel
        saida.append(item)
    return 200, {"contas": saida}


def acao_pedir(db, eu, d):
    alvo = por_id(db, d.get("id", ""))
    if alvo is None:
        return 404, {"erro": "CONTA NÃO ENCONTRADA"}
    eid, aid = str(eu["id"]), str(alvo["id"])
    if eid == aid:
        return 400, {"erro": "ESSA É A SUA CONTA"}
    if aid in eu["amigos"]:
        return 400, {"erro": "VOCÊS JÁ SÃO AMIGOS"}
    if aid in eu["enviados"]:
        return 400, {"erro": "PEDIDO JÁ ENVIADO"}
    if aid in eu["recebidos"]:                     # a pessoa já tinha pedido: vira amizade na hora
        eu["recebidos"].remove(aid)
        if eid in alvo["enviados"]:
            alvo["enviados"].remove(eid)
        eu["amigos"].append(aid)
        alvo["amigos"].append(eid)
        gravar(db)
        return 200, {"ok": "VOCÊS VIRARAM AMIGOS!"}
    if len(eu["enviados"]) >= MAX_PEDIDOS_ENVIADOS:
        return 400, {"erro": "PEDIDOS DEMAIS ESPERANDO"}
    eu["enviados"].append(aid)
    alvo["recebidos"].append(eid)
    gravar(db)
    return 200, {"ok": "PEDIDO ENVIADO"}


def lista_de(db, ids):
    out = []
    for cid in ids:
        c = por_id(db, cid)
        if c is not None:
            out.append(publico(c))
    return out


def acao_pedidos(db, eu, d):
    return 200, {"contas": lista_de(db, eu["recebidos"])}


def online(cid):
    return time.time() - VISTO.get(str(cid), 0) < ONLINE_SEG


def acao_amigos(db, eu, d):
    contas = lista_de(db, eu["amigos"])
    for c in contas:
        c["online"] = online(c["id"])
    contas.sort(key=lambda c: (not c["online"], c["nome"]))        # quem está online primeiro
    return 200, {"contas": contas}


def acao_responder(db, eu, d):
    de = por_id(db, d.get("id", ""))
    if de is None or str(de["id"]) not in eu["recebidos"]:
        return 404, {"erro": "PEDIDO NÃO ENCONTRADO"}
    eid, did = str(eu["id"]), str(de["id"])
    eu["recebidos"].remove(did)
    if eid in de["enviados"]:
        de["enviados"].remove(eid)
    if d.get("aceitar"):
        if did not in eu["amigos"]:
            eu["amigos"].append(did)
        if eid not in de["amigos"]:
            de["amigos"].append(eid)
        msg = "AGORA %s É SEU AMIGO" % de["nome"]
    else:
        msg = "PEDIDO RECUSADO"
    gravar(db)
    return 200, {"ok": msg}


def _chave_ok(k):
    return isinstance(k, str) and 0 < len(k) <= 40 and all(ch.islower() or ch.isdigit() or ch == "_" for ch in k)


def _limpar_prog(d):
    """Aceita só chaves simples e valores bool / número pequeno / texto curto. Devolve dict limpo ou None."""
    if not isinstance(d, dict) or len(d) > MAX_CHAVES:
        return None
    out = {}
    for k, v in d.items():
        if not _chave_ok(k):
            return None
        if isinstance(v, bool):
            out[k] = v
        elif isinstance(v, int) and 0 <= v <= PROG_NUM_MAX:
            out[k] = v
        elif isinstance(v, str) and len(v) <= 30:
            out[k] = v
        else:
            return None
    return out


def _limpar_moedas(d):
    if not isinstance(d, dict) or len(d) > MAX_CHAVES:
        return None
    out = {}
    for k, v in d.items():
        if not _chave_ok(k) or isinstance(v, bool) or not isinstance(v, int) or not (0 <= v <= MOEDA_MAX):
            return None
        out[k] = v
    return out


def acao_carregar(db, eu, d):
    """Devolve as moedas e o progresso guardados desta conta (vazios se ainda não salvou nada)."""
    return 200, {"progresso": eu.get("progresso") or {}, "moedas": eu.get("moedas") or {}}


def acao_salvar(db, eu, d):
    """Guarda as moedas e o progresso da conta que está logada (cada conta só mexe na própria)."""
    prog = _limpar_prog(d.get("progresso"))
    moedas = _limpar_moedas(d.get("moedas"))
    if prog is None or moedas is None:
        return 400, {"erro": "DADOS INVÁLIDOS"}
    eu["progresso"] = prog
    eu["moedas"] = moedas
    gravar(db)
    return 200, {"ok": "SALVO"}


# ---------------------------------------------------------- convites -------
# Fluxo: A chama "convidar" (id do amigo) -> B vê o convite em "convites" -> B chama "convite_responder"
# (aceitar) e recebe o código da SALA -> A descobre pelo "convite_status" que foi aceito e pega a mesma SALA.
# Os dois conectam na porta da SALA e o servidor repassa os botões de um para o outro.
def limpar_convites():
    agora = time.time()
    for k, cv in list(CONVITES.items()):
        if cv["estado"] == "esperando" and agora - cv["criado"] > CONVITE_SEG:
            cv["estado"] = "expirado"
        if agora - cv["criado"] > CONVITE_SEG * 3:
            del CONVITES[k]


def acao_convidar(db, eu, d):
    alvo = por_id(db, d.get("id", ""))
    eid = str(eu["id"])
    if alvo is None:
        return 404, {"erro": "CONTA NÃO ENCONTRADA"}
    if str(alvo["id"]) not in eu["amigos"]:
        return 400, {"erro": "SÓ DÁ PARA CONVIDAR AMIGOS"}
    if not online(alvo["id"]):
        return 400, {"erro": "%s NÃO ESTÁ ONLINE" % alvo["nome"]}
    for cv in CONVITES.values():                   # um convite por vez: o novo cancela o anterior
        if cv["de"] == eid and cv["estado"] == "esperando":
            cv["estado"] = "cancelado"
    k = secrets.token_hex(8)
    CONVITES[k] = {"de": eid, "para": str(alvo["id"]), "estado": "esperando", "sala": None, "criado": time.time()}
    return 200, {"convite": k}


def acao_convites(db, eu, d):
    """Convites de partida recebidos e ainda esperando resposta."""
    eid = str(eu["id"])
    out = []
    for k, cv in CONVITES.items():
        if cv["para"] == eid and cv["estado"] == "esperando":
            de = por_id(db, cv["de"])
            if de is not None:
                out.append({"convite": k, "nome": de["nome"], "id": str(de["id"])})
    return 200, {"recebidos": out}


def acao_convite_status(db, eu, d):
    cv = CONVITES.get(str(d.get("convite", "")))
    if cv is None or cv["de"] != str(eu["id"]):
        return 200, {"estado": "expirado"}
    return 200, {"estado": cv["estado"], "sala": cv["sala"]}


def acao_convite_responder(db, eu, d):
    cv = CONVITES.get(str(d.get("convite", "")))
    if cv is None or cv["para"] != str(eu["id"]):
        return 404, {"erro": "CONVITE NÃO ENCONTRADO"}
    if cv["estado"] != "esperando":
        return 400, {"erro": "O CONVITE JÁ ACABOU"}
    if not d.get("aceitar"):
        cv["estado"] = "recusado"
        return 200, {"ok": "CONVITE RECUSADO"}
    sala = secrets.token_hex(8)
    SALAS[sala] = {"host": cv["de"], "guest": cv["para"], "criado": time.time(), "conns": {}}
    cv["estado"], cv["sala"] = "aceito", sala
    de = por_id(db, cv["de"])
    return 200, {"sala": sala, "nome": de["nome"] if de else ""}


def acao_convite_cancelar(db, eu, d):
    cv = CONVITES.get(str(d.get("convite", "")))
    if cv is not None and cv["de"] == str(eu["id"]) and cv["estado"] == "esperando":
        cv["estado"] = "cancelado"
    return 200, {"ok": "CANCELADO"}


ACOES = {"carregar": acao_carregar, "salvar": acao_salvar, "buscar": acao_buscar, "pedir": acao_pedir, "pedidos": acao_pedidos,
         "amigos": acao_amigos, "responder": acao_responder,
         "convidar": acao_convidar, "convites": acao_convites, "convite_status": acao_convite_status,
         "convite_responder": acao_convite_responder, "convite_cancelar": acao_convite_cancelar}
ROTAS_SILENCIOSAS = ("/convites", "/convite_status")    # chamadas a cada 1-2 s: não enchem o log


class Handler(BaseHTTPRequestHandler):
    server_version = "StickmanAmigos/1"

    def log_message(self, fmt, *args):             # não grava senhas/dados no log
        if getattr(self, "path", "") in ROTAS_SILENCIOSAS and "200" in (fmt % args):
            return
        sys.stderr.write("%s %s\n" % (self.address_string(), fmt % args))

    def _resp(self, codigo, obj):
        corpo = json.dumps(obj).encode("utf-8")
        self.send_response(codigo)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(corpo)))
        self.end_headers()
        self.wfile.write(corpo)

    def do_GET(self):
        self._resp(200, {"stickman": "ok"})        # teste rápido no navegador

    def do_POST(self):
        try:
            n = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            n = -1
        if n < 0 or n > MAX_CORPO:
            return self._resp(413, {"erro": "PEDIDO GRANDE DEMAIS"})
        try:
            d = json.loads(self.rfile.read(n).decode("utf-8") or "{}")
            if not isinstance(d, dict):
                raise ValueError
        except Exception:
            return self._resp(400, {"erro": "PEDIDO INVÁLIDO"})
        rota = self.path.strip("/")
        with TRAVA:
            db = ler()
            if rota == "entrar":
                codigo, obj = acao_entrar(db, d)
            elif rota in ACOES:
                eu = conta_do_token(db, str(d.get("token", "")))
                if eu is None:
                    codigo, obj = 401, {"erro": "ENTRE DE NOVO"}
                else:
                    VISTO[str(eu["id"])] = time.time()        # está com o jogo aberto: aparece ONLINE
                    limpar_convites()
                    codigo, obj = ACOES[rota](db, eu, d)
            else:
                codigo, obj = 404, {"erro": "NÃO EXISTE"}
        self._resp(codigo, obj)


# -------------------------------------------------------------- sala --------
# Cada jogador conecta na PORTA_SALA e manda 1 linha: {"t":"entrar","sala":"...","papel":"host"|"guest"}.
# Quando os dois chegam, o servidor manda {"t":"par"} para os dois e daí só repassa os bytes
# (cada linha é um pacote de botões da luta). O código da sala só existe para quem foi convidado/aceitou.
def _sala_ler_linha(sock):
    buf = b""
    while not buf.endswith(b"\n"):
        ch = sock.recv(1)
        if not ch:
            raise IOError("fechou")
        buf += ch
        if len(buf) > SALA_LINHA_MAX:
            raise IOError("linha grande")
    return json.loads(buf.decode("utf-8"))


def _sala_mandar(sock, obj):
    sock.sendall((json.dumps(obj) + "\n").encode("utf-8"))


def _sala_fechar(sock):
    try:
        sock.shutdown(socket.SHUT_RDWR)
    except Exception:
        pass
    try:
        sock.close()
    except Exception:
        pass


def _sala_repassar(a, b):
    try:
        while True:
            d = a.recv(4096)
            if not d:
                break
            b.sendall(d)
    except Exception:
        pass
    _sala_fechar(a)                                # um saiu: fecha os dois
    _sala_fechar(b)


def _sala_atender(sock):
    try:
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        sock.settimeout(15)
        d = _sala_ler_linha(sock)
        sala, papel = str(d.get("sala", "")), d.get("papel")
        with TRAVA:
            s = SALAS.get(sala)
            if s is None or papel not in ("host", "guest") or papel in s["conns"]:
                _sala_mandar(sock, {"t": "erro", "msg": "SALA NÃO ENCONTRADA"})
                _sala_fechar(sock)
                return
            s["conns"][papel] = sock
            completa = len(s["conns"]) == 2
            if completa:
                del SALAS[sala]
        if not completa:
            return                                 # espera o outro (quem chegar por último liga os dois)
        a, b = s["conns"]["host"], s["conns"]["guest"]
        for x in (a, b):
            x.settimeout(None)
            _sala_mandar(x, {"t": "par"})
        threading.Thread(target=_sala_repassar, args=(a, b), daemon=True).start()
        threading.Thread(target=_sala_repassar, args=(b, a), daemon=True).start()
    except Exception:
        _sala_fechar(sock)


def _sala_vigiar():
    """Fecha salas em que o amigo nunca chegou."""
    while True:
        time.sleep(5)
        with TRAVA:
            for k, s in list(SALAS.items()):
                if time.time() - s["criado"] > SALA_SEG:
                    for x in s["conns"].values():
                        try:
                            _sala_mandar(x, {"t": "erro", "msg": "O AMIGO NÃO ENTROU"})
                        except Exception:
                            pass
                        _sala_fechar(x)
                    del SALAS[k]


def servidor_sala():
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("0.0.0.0", PORTA_SALA))
    srv.listen(64)
    while True:
        c, _end = srv.accept()
        threading.Thread(target=_sala_atender, args=(c,), daemon=True).start()


if __name__ == "__main__":
    srv = ThreadingHTTPServer(("0.0.0.0", PORTA), Handler)
    threading.Thread(target=servidor_sala, daemon=True).start()
    threading.Thread(target=_sala_vigiar, daemon=True).start()
    print("Servidor de amigos do STICKMAN FIGHT na porta %d (Ctrl+C para parar)" % PORTA)
    print("SALA das partidas online na porta %d (no jogo: SALA_PORTA = %d)" % (PORTA_SALA, PORTA_SALA))
    print("Dados em:", ARQUIVO)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nServidor parado.")

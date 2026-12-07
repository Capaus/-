"""
Джарвис — фоновый голосовой помощник для Windows.

Установка (один раз):
    pip install SpeechRecognition pyaudio pyttsx3 pystray pillow mss pyperclip

Запуск без окна консоли:
    pythonw jarvis.py

Для ответов на любые вопросы нужен ключ API: platform.claude.com/settings/keys
(вставьте его в config.json — «Настройки» в меню иконки).

Работает в фоне: окна нет, в трее (возле часов) только маленькая иконка —
через неё можно написать команду или выйти.

Голос:  скажите «Джарвис, <команда>»
Команды:
    Джарвис, сколько будет 25 умножить на 48 плюс корень из 144
    Джарвис, 15 процентов от 2000
    Джарвис, открой блокнот / закрой блокнот
    Джарвис, напиши в дискорд Васе привет, как дела  (контакты — в contacts.json)
    Джарвис, включи демонстрацию экрана / выключи демонстрацию
    Джарвис, объясни, что такое сложный процент / почему небо голубое / ... (любой вопрос)
    Джарвис, новый разговор
    Джарвис, выход
"""
import ast
import ctypes
import io
import math
import json
import operator
import os
import queue
import re
import secrets
import socket
import subprocess
import sys
import threading
import time
import tkinter as tk
import urllib.error
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import mss
import pyperclip
import pyttsx3
import pystray
import speech_recognition as sr
from PIL import Image, ImageDraw

CREATE_NO_WINDOW = 0x08000000

# ───────────────────────── Программы ─────────────────────────
# название -> (что запускать, имя процесса для закрытия)
APPS = {
    "блокнот": ("notepad.exe", "notepad.exe"),
    "калькулятор": ("calc.exe", "CalculatorApp.exe"),
    "диспетчер задач": ("taskmgr.exe", "Taskmgr.exe"),
    "проводник": ("explorer.exe", None),  # проводник не закрываем
    "paint": ("mspaint.exe", "mspaint.exe"),
    "пейнт": ("mspaint.exe", "mspaint.exe"),
    "хром": ("chrome.exe", "chrome.exe"),
    "браузер": ("chrome.exe", "chrome.exe"),
    "эдж": ("msedge.exe", "msedge.exe"),
    "ворд": ("winword.exe", "WINWORD.EXE"),
    "эксель": ("excel.exe", "EXCEL.EXE"),
    "телеграм": ("telegram.exe", "Telegram.exe"),
    "спотифай": ("spotify.exe", "Spotify.exe"),
    "дискорд": ("discord://-/channels/@me", "Discord.exe"),
    "discord": ("discord://-/channels/@me", "Discord.exe"),
}
# свои программы: файл apps.json рядом со скриптом
# {"стим": ["C:\\Program Files (x86)\\Steam\\steam.exe", "steam.exe"]}
_BASE = Path(sys.executable if getattr(sys, "frozen", False) else __file__)
APPS_FILE = _BASE.with_name("apps.json")
try:
    for k, v in json.loads(APPS_FILE.read_text(encoding="utf-8")).items():
        APPS[k.lower()] = (v[0], v[1] if len(v) > 1 else None)
except Exception:
    pass


def find_app(name):
    name = re.sub(r"^(программу|программа|приложение)\s+", "", name.strip())
    for key, val in APPS.items():
        if name == key or name.startswith(key) or key.startswith(name):
            return key, val
    return None, None


def open_app(name):
    key, val = find_app(name)
    if not val:
        return f"Не знаю программу {name}. Добавьте её в apps.json."
    try:
        os.startfile(val[0])
        return f"Открываю {key}."
    except OSError:
        return f"Не удалось открыть {key}."


def close_app(name):
    key, val = find_app(name)
    if not val:
        return f"Не знаю программу {name}."
    if not val[1]:
        return f"{key.capitalize()} я закрывать не буду."
    # без /F — программа сама спросит про несохранённые данные
    r = subprocess.run(["taskkill", "/IM", val[1]], capture_output=True,
                       creationflags=CREATE_NO_WINDOW)
    return f"Закрываю {key}." if r.returncode == 0 else f"{key.capitalize()} сейчас не запущен."


# ───────────────────────── Discord ─────────────────────────
# Джарвис управляет обычным приложением Discord так же, как это сделали бы вы
# руками: Ctrl+K -> имя -> Enter -> текст -> Enter. Токены и самоботы не нужны.
CONTACTS_FILE = _BASE.with_name("contacts.json")
CONTACTS_TEMPLATE = {"_пример": "имя_пользователя_в_дискорде"}
# contacts.json: {"вася": "vasya_gamer", "мама": "mama_2005"}
# слева — как вы говорите, справа — имя пользователя в Discord

SEND = r"(?:напиши|написать|отправь|отправить|пошли)"
P1 = re.compile(rf"^{SEND}\s+(?:сообщение\s+)?(\S+)\s+в\s+(?:дискорд\w*|discord)\s*(.*)$", re.I | re.S)
P2 = re.compile(rf"^{SEND}\s+(?:сообщение\s+)?(?:в\s+)?(?:дискорд\w*|discord)\s*(.*)$", re.I | re.S)
YES = re.compile(r"\b(да|давай|отправляй|отправь|подтверждаю|верно|ага|угу)\b", re.I)
NO = re.compile(r"\b(отмена|отмени|нет|не надо|стоп|не отправляй)\b", re.I)

dialog = {"step": None, "until": 0.0}
send_lock = threading.Lock()
VK = {"ctrl": 0x11, "alt": 0x12, "enter": 0x0D, "k": 0x4B, "v": 0x56}


def load_contacts():
    if not CONTACTS_FILE.exists():
        CONTACTS_FILE.write_text(json.dumps(CONTACTS_TEMPLATE, ensure_ascii=False, indent=2),
                                 encoding="utf-8")
    try:
        data = json.loads(CONTACTS_FILE.read_text(encoding="utf-8"))
    except Exception:
        return {}
    return {k.lower(): str(v) for k, v in data.items() if not k.startswith("_")}


def open_contacts():
    load_contacts()  # создаст файл, если его нет
    subprocess.Popen(["notepad.exe", str(CONTACTS_FILE)])


def resolve_contact(word, contacts):
    """«Васе», «Васю», «Вася» -> контакт «вася». Неизвестное имя -> (None, None)."""
    w = word.lower().strip(" ,.!?:")
    for alias, uname in contacts.items():
        stem = alias if len(alias) < 4 else alias[:-1]
        if w == alias or (len(w) >= 3 and w.startswith(stem)):
            return alias, uname
    return None, None


def press(*keys):
    u = ctypes.windll.user32
    for k in keys:
        u.keybd_event(VK[k], 0, 0, 0)
    for k in reversed(keys):
        u.keybd_event(VK[k], 0, 2, 0)
    time.sleep(0.08)


def find_discord_window():
    u = ctypes.windll.user32
    found = []

    @ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)
    def cb(hwnd, _):
        if u.IsWindowVisible(hwnd):
            n = u.GetWindowTextLengthW(hwnd)
            if n:
                buf = ctypes.create_unicode_buffer(n + 1)
                u.GetWindowTextW(hwnd, buf, n + 1)
                if buf.value.endswith("Discord"):
                    found.append(hwnd)
        return True

    u.EnumWindows(cb, 0)
    return found[0] if found else None


def send_discord(uname, text):
    with send_lock:
        u = ctypes.windll.user32
        u.SetForegroundWindow.argtypes = [ctypes.c_void_p]
        u.ShowWindow.argtypes = [ctypes.c_void_p, ctypes.c_int]
        was_running = find_discord_window() is not None
        try:
            os.startfile("discord://-/channels/@me")  # запустить или показать Дискорд
        except OSError:
            return "Не нашёл Дискорд на компьютере."
        hwnd = None
        for _ in range(40):
            hwnd = find_discord_window()
            if hwnd:
                break
            time.sleep(0.5)
        if not hwnd:
            return "Дискорд не открылся."
        if not was_running:
            time.sleep(8)  # дать загрузиться
        u.ShowWindow(hwnd, 9)
        press("alt")  # без этого Windows может не пустить окно вперёд
        u.SetForegroundWindow(hwnd)
        time.sleep(1.5)

        def discord_in_front():
            return u.GetForegroundWindow() == hwnd

        if not discord_in_front():
            return "Не смог вывести Дискорд вперёд, ничего не отправил."
        try:
            old = pyperclip.paste()
        except Exception:
            old = None
        try:
            press("ctrl", "k")  # быстрый переход
            time.sleep(0.8)
            pyperclip.copy("@" + uname)  # «@» — искать только среди людей
            press("ctrl", "v")
            time.sleep(1.3)
            press("enter")
            time.sleep(1.3)
            if not discord_in_front():
                return "Окно Дискорда потеряло фокус, сообщение не отправлено."
            pyperclip.copy(text)
            press("ctrl", "v")
            time.sleep(0.4)
            press("enter")
        finally:
            time.sleep(0.5)
            if old is not None:
                try:
                    pyperclip.copy(old)
                except Exception:
                    pass
        return "Сообщение отправлено."


def parse_discord(cmd):
    """-> (имя, текст) / (None, '') / None, если это не команда для Дискорда."""
    m = P1.match(cmd)
    if m:
        return m.group(1), m.group(2).strip()
    m = P2.match(cmd)
    if m:
        rest = m.group(1).strip()
        if not rest:
            return None, ""
        parts = rest.split(None, 1)
        return parts[0], (parts[1] if len(parts) > 1 else "")
    return None


def set_dialog(step, **kw):
    dialog.update(step=step, until=time.time() + 40, **kw)


def dialog_active():
    return bool(dialog["step"]) and time.time() < dialog["until"]


def ask_confirm(alias, uname, text):
    text = text[:1].upper() + text[1:]
    set_dialog("confirm", alias=alias, uname=uname, text=text)
    say(f"Отправить {alias} в Дискорд: {text}. Скажите да или нет.", notify=True)


def start_discord(name_word, text):
    contacts = load_contacts()
    if not contacts:
        return "Список контактов пуст. Откройте «Контакты Discord» в меню иконки."
    if not name_word:
        set_dialog("who")
        return "Кому написать?"
    alias, uname = resolve_contact(name_word, contacts)
    if not uname:
        set_dialog("who")
        return f"Не знаю контакт {name_word}. Назовите другого или скажите отмена."
    if not text:
        set_dialog("what", alias=alias, uname=uname)
        return "Что написать?"
    ask_confirm(alias, uname, text)
    return None


def continue_dialog(t):
    step = dialog["step"]
    if step == "what":
        if re.fullmatch(r"(отмена|отмени|стоп)", t.lower().strip(" .,!")):
            dialog["step"] = None
            return "Отменено."
    elif NO.search(t):
        dialog["step"] = None
        return "Отменено."
    if step == "who":
        alias, uname = resolve_contact(t, load_contacts())
        if not uname:
            return "Не знаю такого контакта. Назовите другого или скажите отмена."
        set_dialog("what", alias=alias, uname=uname)
        return "Что написать?"
    if step == "what":
        ask_confirm(dialog["alias"], dialog["uname"], t)
        return None
    if step == "confirm":
        dialog["step"] = None
        if YES.search(t):
            uname, text = dialog["uname"], dialog["text"]
            threading.Thread(target=lambda: say(send_discord(uname, text), notify=True),
                             daemon=True).start()
            return "Отправляю. Не трогайте клавиатуру и мышь."
        return "Не подтвердили, отменяю."
    return None


# ───────────────────────── Ответы на любые вопросы (Claude API) ─────────────────────────
CONFIG_FILE = _BASE.with_name("config.json")
CONFIG_TEMPLATE = {"api_key": "", "model": "claude-sonnet-5-5", "web_search": False}
# model: "claude-sonnet-5-5" — умнее, "claude-haiku-5-5" — быстрее и дешевле
# web_search: true — искать свежие данные в интернете (нужно включить в консоли Claude)

AI_SYSTEM = (
    "Ты — Джарвис, голосовой помощник на компьютере пользователя. "
    "Отвечай на языке вопроса, по умолчанию по-русски. Ответ будет озвучен голосом, поэтому: "
    "отвечай коротко и по делу (2–4 предложения), если пользователь не просит подробностей; "
    "не используй markdown, списки, таблицы и эмодзи; формулы и числа пиши так, как их произносят вслух. "
    "Ты отвечаешь на вопросы на любые темы: физика, математика, наука, история, финансовая грамотность, "
    "право, здоровье, техника, языки и так далее. "
    "Если вопрос про деньги, здоровье или право — давай объективную информацию и объясняй принципы, "
    "а не категоричные советы, а при по-настоящему важных решениях коротко напомни про консультацию специалиста. "
    "Если не уверен или данные могли устареть — так и скажи."
)

history = []
history_lock = threading.Lock()


def load_config():
    if not CONFIG_FILE.exists():
        CONFIG_FILE.write_text(json.dumps(CONFIG_TEMPLATE, ensure_ascii=False, indent=2),
                               encoding="utf-8")
    try:
        cfg = json.loads(CONFIG_FILE.read_text(encoding="utf-8"))
    except Exception:
        cfg = {}
    return {**CONFIG_TEMPLATE, **cfg}


def open_settings():
    load_config()
    subprocess.Popen(["notepad.exe", str(CONFIG_FILE)])


def ask_ai(question):
    cfg = load_config()
    key = (cfg.get("api_key") or os.environ.get("ANTHROPIC_API_KEY", "")).strip()
    if not key:
        return "Нужен ключ API. Откройте «Настройки» в меню иконки и вставьте его в config.json."
    with history_lock:
        history.append({"role": "user", "content": question})
        body = {"model": cfg["model"], "max_tokens": 800, "system": AI_SYSTEM,
                "messages": list(history)}
    if cfg.get("web_search"):
        body["tools"] = [{"type": "web_search_20250305", "name": "web_search"}]
    req = urllib.request.Request(
        "https://api.anthropic.com/v1/messages",
        data=json.dumps(body).encode("utf-8"),
        headers={"x-api-key": key, "anthropic-version": "2023-06-01",
                 "content-type": "application/json"})

    def fail(msg):
        with history_lock:
            if history and history[-1]["role"] == "user":
                history.pop()
        return msg

    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            data = json.loads(r.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        try:
            detail = json.loads(e.read().decode("utf-8"))["error"]["message"]
        except Exception:
            detail = ""
        if e.code == 401:
            return fail("Ключ API не подошёл. Проверьте config.json.")
        if e.code == 429:
            return fail("Слишком много запросов, подождите немного.")
        if "credit balance" in detail:
            return fail("На счёте API закончились средства.")
        return fail(f"Ошибка сервиса, код {e.code}.")
    except (urllib.error.URLError, TimeoutError, OSError):
        return fail("Не могу связаться с сервером. Проверьте интернет.")
    except ValueError:
        return fail("Получил непонятный ответ от сервиса.")

    text = "".join(b.get("text", "") for b in data.get("content", [])
                   if b.get("type") == "text").strip()
    if not text:
        return fail("Не получил ответа.")
    with history_lock:
        history.append({"role": "assistant", "content": text})
        while len(history) > 12:  # помним последние ~6 вопросов
            del history[:2]
    return text


def clean_markdown(t):
    t = re.sub(r"```.*?```", "", t, flags=re.S)
    t = re.sub(r"^\s*[-*•]\s+", "", t, flags=re.M)
    t = re.sub(r"^#+\s*", "", t, flags=re.M)
    t = re.sub(r"[*_`]+", "", t)
    return re.sub(r"\n{2,}", "\n", t).strip()


def deliver(text, notify=False):
    """Озвучить ответ; длинный — ещё и показать в окне."""
    text = clean_markdown(text)
    spoken = text
    if len(text) > 900:
        cut = text[:900]
        k = max(cut.rfind(". "), cut.rfind("! "), cut.rfind("? "))
        spoken = (cut[:k + 1] if k > 200 else cut) + " Остальное смотрите в окне."
    say(spoken, notify=notify and len(text) <= 300)
    if len(text) > 300:
        ui_q.put(("show", text))


# ───────────────────────── Математика ─────────────────────────
def power(a, b):
    if isinstance(a, int) and isinstance(b, int) and b > 0 and abs(a) > 1 \
            and b * math.log10(abs(a)) > 5000:
        raise ValueError("слишком большое число")
    return a ** b


BIN = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
       ast.Div: operator.truediv, ast.FloorDiv: operator.floordiv,
       ast.Mod: operator.mod, ast.Pow: power}
UN = {ast.USub: operator.neg, ast.UAdd: operator.pos}
FUNCS = {
    "sqrt": math.sqrt, "abs": abs, "ln": math.log, "log": math.log10,
    "sin": lambda x: math.sin(math.radians(x)),  # углы в градусах
    "cos": lambda x: math.cos(math.radians(x)),
    "tan": lambda x: math.tan(math.radians(x)),
    "factorial": lambda x: math.factorial(int(x)) if x <= 3000 else (_ for _ in ()).throw(ValueError()),
}
CONSTS = {"pi": math.pi, "e": math.e}

NUM = r"(\d+(?:\.\d+)?)"
REPL = [
    (NUM + r"\s*(?:процентов|процента|процент|%)\s*от\s*" + NUM, r"(\1/100*\2)"),
    (r"корень из\s*" + NUM, r"sqrt(\1)"),
    (r"факториал\s*(\d+)", r"factorial(\1)"),
    (r"синус\s*" + NUM, r"sin(\1)"),
    (r"косинус\s*" + NUM, r"cos(\1)"),
    (r"тангенс\s*" + NUM, r"tan(\1)"),
    (r"натуральный логарифм\s*" + NUM, r"ln(\1)"),
    (r"логарифм\s*" + NUM, r"log(\1)"),
    (r"в квадрате", "**2"),
    (r"в кубе", "**3"),
    (r"в степени|в степень|\^", "**"),
    (r"умножить на|умножь на|помножить на|умножить|×", "*"),
    (r"(?<=\d)\s*[xх]\s*(?=\d)", " * "),
    (r"разделить на|поделить на|делить на|÷|:", "/"),
    (r"плюс", "+"),
    (r"минус", "-"),
]
FILLER = r"^(?:сколько будет|сколько получится|сколько|посчитай|вычисли|подсчитай|рассчитай|реши)\s+"


def to_expression(text):
    t = text.lower().replace(",", ".").replace("?", "").replace("=", "").strip()
    t = re.sub(FILLER, "", t)
    for pat, rep in REPL:
        t = re.sub(pat, rep, t)
    return t.strip()


def safe_eval(expr):
    def ev(n):
        if isinstance(n, ast.Constant) and type(n.value) in (int, float):
            return n.value
        if isinstance(n, ast.BinOp) and type(n.op) in BIN:
            return BIN[type(n.op)](ev(n.left), ev(n.right))
        if isinstance(n, ast.UnaryOp) and type(n.op) in UN:
            return UN[type(n.op)](ev(n.operand))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) \
                and n.func.id in FUNCS and not n.keywords:
            return FUNCS[n.func.id](*[ev(a) for a in n.args])
        if isinstance(n, ast.Name) and n.id in CONSTS:
            return CONSTS[n.id]
        raise ValueError("не математика")
    if len(expr) > 300:
        raise ValueError("слишком длинно")
    return ev(ast.parse(expr, mode="eval").body)


def fmt(x):
    if isinstance(x, complex):
        raise ValueError("комплексное число")
    if isinstance(x, float):
        return str(int(x)) if x.is_integer() and abs(x) < 1e15 else f"{x:.10g}"
    return str(x)


def try_math(text):
    """Вернёт строку с ответом или None, если это не выражение."""
    expr = to_expression(text)
    if not re.search(r"\d", expr):
        return None
    try:
        return f"Ответ: {fmt(safe_eval(expr))}"
    except ZeroDivisionError:
        return "На ноль делить нельзя."
    except OverflowError:
        return "Число слишком большое."
    except (ValueError, SyntaxError, TypeError, RecursionError, MemoryError):
        return None


# ───────────────────────── Демонстрация экрана ─────────────────────────
def lan_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))  # пакеты не отправляются, нужен только адрес
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


class ScreenShare:
    """Трансляция экрана в браузер по ссылке с секретным ключом (локальная сеть)."""

    def __init__(self, port=8765):
        self.port, self.httpd, self.token = port, None, None

    @property
    def url(self):
        return f"http://{lan_ip()}:{self.port}/{self.token}"

    def start(self):
        if self.httpd:
            return self.url
        token = self.token = secrets.token_urlsafe(8)

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *a):
                pass

            def do_GET(self):
                if self.path == f"/{token}":
                    body = (f'<html><body style="margin:0;background:#000">'
                            f'<img src="/{token}/stream" style="width:100%"></body></html>').encode()
                    self.send_response(200)
                    self.send_header("Content-Type", "text/html; charset=utf-8")
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)
                elif self.path == f"/{token}/stream":
                    self.send_response(200)
                    self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=frame")
                    self.end_headers()
                    try:
                        with mss.mss() as sct:
                            mon = sct.monitors[1]  # основной монитор
                            while self.server.active:
                                shot = sct.grab(mon)
                                img = Image.frombytes("RGB", shot.size, shot.bgra, "raw", "BGRX")
                                img.thumbnail((1600, 900))
                                buf = io.BytesIO()
                                img.save(buf, "JPEG", quality=60)
                                data = buf.getvalue()
                                self.wfile.write(
                                    b"--frame\r\nContent-Type: image/jpeg\r\nContent-Length: "
                                    + str(len(data)).encode() + b"\r\n\r\n" + data + b"\r\n")
                                time.sleep(0.1)
                    except OSError:
                        pass
                else:
                    self.send_error(404)

        self.httpd = ThreadingHTTPServer(("0.0.0.0", self.port), Handler)
        self.httpd.daemon_threads = True
        self.httpd.active = True
        threading.Thread(target=self.httpd.serve_forever, daemon=True).start()
        return self.url

    def stop(self):
        if self.httpd:
            self.httpd.active = False
            self.httpd.shutdown()
            self.httpd.server_close()
            self.httpd = None


share = ScreenShare()

# ───────────────────────── Озвучка и уведомления ─────────────────────────
speech_q = queue.Queue()
speaking = threading.Event()
ui_q = queue.Queue()
icon = None


speech_gen = [0]  # номер «поколения» речи: увеличиваем, чтобы прервать озвучку


def stop_talking():
    speech_gen[0] += 1
    try:
        while True:
            speech_q.get_nowait()
    except queue.Empty:
        pass


def speech_worker():
    engine = pyttsx3.init()
    for v in engine.getProperty("voices"):
        if "russian" in v.name.lower() or "ru-ru" in v.id.lower() or "irina" in v.name.lower():
            engine.setProperty("voice", v.id)
            break
    while True:
        gen, text = speech_q.get()
        speaking.set()
        try:
            for part in re.split(r"(?<=[.!?])\s+|\n+", text):
                if gen != speech_gen[0]:
                    break  # нажали «Замолчать»
                if part.strip():
                    engine.say(part)
                    engine.runAndWait()
        except Exception:
            pass
        finally:
            speaking.clear()


def say(text, notify=False):
    speech_q.put((speech_gen[0], text))
    if notify and icon:
        try:
            icon.notify(text, "Джарвис")
        except Exception:
            pass


# ───────────────────────── Обработка команд ─────────────────────────
def handle(cmd, notify=False):
    t = cmd.lower().strip(" .,!?")

    if dialog_active():
        return continue_dialog(cmd.strip())
    d = parse_discord(cmd.strip())
    if d is not None:
        return start_discord(*d)

    if re.search(r"(выключи|останови|стоп|заверши|отключи).*(демонстрац|трансляц|экран)", t):
        share.stop()
        return "Демонстрация экрана выключена."
    if re.search(r"демонстрац|трансляц|покажи экран|покажи мой экран", t):
        try:
            url = share.start()
        except OSError:
            return "Не удалось запустить демонстрацию: порт занят."
        say("Демонстрация экрана включена. Адрес в уведомлении.")
        if icon:
            icon.notify(f"Откройте в браузере: {url}", "Демонстрация экрана")
        return None

    if re.fullmatch(r"(выход|пока|завершить работу|отключись|выключись)", t):
        ui_q.put("quit")
        return "До свидания."
    if re.fullmatch(r"(замолчи|помолчи|хватит|тихо)", t):
        stop_talking()
        return None
    if re.fullmatch(r"(новый разговор|забудь разговор|забудь всё|забудь все|начнём сначала)", t):
        with history_lock:
            history.clear()
        return "Хорошо, начнём с чистого листа."
    if "что ты умеешь" in t or t == "помощь":
        return ("Отвечаю на любые вопросы, считаю примеры, открываю и закрываю программы, "
                "пишу в Дискорд и показываю экран по ссылке в браузере.")

    m = re.match(r"(?:открой|запусти|включи)\s+(.+)", t)
    if m:
        return open_app(m.group(1))
    m = re.match(r"(?:закрой|выключи|останови)\s+(.+)", t)
    if m:
        return close_app(m.group(1))

    ans = try_math(t)
    if ans:
        return ans
    deliver(ask_ai(cmd.strip()), notify)  # всё остальное — вопрос к ИИ
    return None


def process(cmd, notify=False):
    reply = handle(cmd, notify)
    if reply:
        say(reply, notify)


# ───────────────────────── Голосовое управление ─────────────────────────
WAKE = re.compile(r"д?жарви[сз]")


def listen_loop():
    rec = sr.Recognizer()
    rec.dynamic_energy_threshold = True
    try:
        mic = sr.Microphone()
    except Exception:
        say("Микрофон не найден. Работаю только по текстовым командам.", notify=True)
        return
    awaiting_until = 0.0
    with mic as source:
        rec.adjust_for_ambient_noise(source, 1)
        while True:
            while speaking.is_set():
                time.sleep(0.1)
            try:
                audio = rec.listen(source, timeout=2, phrase_time_limit=10)
                text = rec.recognize_google(audio, language="ru-RU").lower()
            except (sr.WaitTimeoutError, sr.UnknownValueError):
                continue
            except sr.RequestError:
                time.sleep(5)  # нет интернета для распознавания
                continue
            except Exception:
                time.sleep(2)
                continue

            m = WAKE.search(text)
            if m:
                cmd = text[m.end():].strip(" ,.!")
                if cmd:
                    process(cmd)
                else:
                    say("Слушаю.")
                    awaiting_until = time.time() + 8
            elif time.time() < awaiting_until or dialog_active():
                awaiting_until = 0.0
                process(text)


# ───────────────────────── Трей и окно ввода ─────────────────────────
def make_icon_image():
    img = Image.new("RGB", (64, 64), "#0b1e3a")
    d = ImageDraw.Draw(img)
    d.ellipse((8, 8, 56, 56), outline="#2fd0ff", width=5)
    d.ellipse((24, 24, 40, 40), fill="#2fd0ff")
    return img


def ask_window(root):
    win = tk.Toplevel(root)
    win.title("Джарвис")
    win.geometry("440x64")
    win.attributes("-topmost", True)
    entry = tk.Entry(win, font=("Segoe UI", 14))
    entry.pack(fill="x", padx=10, pady=12)
    entry.focus_force()

    def go(_=None):
        cmd = entry.get().strip()
        win.destroy()
        if cmd:
            threading.Thread(target=process, args=(cmd, True), daemon=True).start()

    entry.bind("<Return>", go)
    win.bind("<Escape>", lambda _: win.destroy())


def show_answer(root, text):
    win = tk.Toplevel(root)
    win.title("Джарвис — ответ")
    win.geometry("560x380")
    win.attributes("-topmost", True)
    win.after(600, lambda: win.attributes("-topmost", False))
    frame = tk.Frame(win)
    frame.pack(fill="both", expand=True)
    sb = tk.Scrollbar(frame)
    sb.pack(side="right", fill="y")
    box = tk.Text(frame, wrap="word", font=("Segoe UI", 12), padx=10, pady=10,
                  yscrollcommand=sb.set)
    box.pack(side="left", fill="both", expand=True)
    sb.config(command=box.yview)
    box.insert("1.0", text)
    win.bind("<Escape>", lambda _: win.destroy())


def main():
    global icon
    root = tk.Tk()
    root.withdraw()  # главного окна нет

    threading.Thread(target=speech_worker, daemon=True).start()

    def share_label(item):
        return "Экран: идёт демонстрация (открыть)" if share.httpd else "Экран: демонстрация выключена"

    icon = pystray.Icon(
        "jarvis", make_icon_image(), "Джарвис",
        menu=pystray.Menu(
            pystray.MenuItem("Написать команду", lambda: ui_q.put("ask"), default=True),
            pystray.MenuItem(share_label, lambda: share.httpd and webbrowser.open(share.url)),
            pystray.MenuItem("Замолчать", stop_talking),
            pystray.MenuItem("Контакты Discord", open_contacts),
            pystray.MenuItem("Настройки (ключ API)", open_settings),
            pystray.MenuItem("Выход", lambda: ui_q.put("quit")),
        ),
    )
    icon.run_detached()
    time.sleep(1)
    say("Джарвис запущен.", notify=True)
    threading.Thread(target=listen_loop, daemon=True).start()

    def pump():
        try:
            while True:
                action = ui_q.get_nowait()
                if isinstance(action, tuple) and action[0] == "show":
                    show_answer(root, action[1])
                elif action == "ask":
                    ask_window(root)
                elif action == "quit":
                    time.sleep(1.5)  # дать договорить
                    share.stop()
                    icon.stop()
                    root.quit()
                    return
        except queue.Empty:
            pass
        root.after(200, pump)

    root.after(200, pump)
    root.mainloop()


if __name__ == "__main__":
    main()

# -*- coding: utf-8 -*-
"""
ABISMO - Submarino a oscuras para Raspberry Pi 5
------------------------------------------------
Pilota un submarino dentro de una cueva distinta en cada partida.
Recoge las capsulas y llega a la baliza de salida antes de quedarte sin oxigeno.
Cuidado con las minas y con los submarinos enemigos: te ven si te acercas (menos
si vas lento) y escuchan tu sonar.

INSTALAR (una sola vez, en la terminal de la Raspberry):
    sudo apt install python3-pygame python3-gpiozero python3-lgpio python3-spidev python3-smbus2

CABLEADO (numeros GPIO / BCM, entre parentesis el pin fisico)
    Encoder rotatorio KY-040
        CLK -> GPIO17 (11)      DT -> GPIO27 (13)     SW -> GPIO22 (15)
        +   -> 3.3V (1)         GND -> GND (9)
    Sensor ultrasonico HC-SR04
        VCC -> 5V (2)           GND -> GND (6)        TRIG -> GPIO23 (16)
        ECHO -> resistencia de 1k -> GPIO24 (18)
                GPIO24 -> resistencia de 2k -> GND
        OJO: ECHO entrega 5V y la Raspberry solo soporta 3.3V.
        Sin esas dos resistencias puedes quemar el pin.
    Buzzer PASIVO
        Señal (+) -> GPIO18 (12)     GND -> GND (14)
    Joystick KY-023 (es analogico: necesita un conversor, MCP3008 o ADS1115)
        GND -> GND (20)         +5V -> 3.3V (17)   <- a 3.3V, NO a 5V
        SW  -> GPIO25 (22)      VRx y VRy -> al conversor:
      Opcion A, MCP3008 (chip de 16 patas, pata 1 junto a la muesca)
        pata 1 (CH0) -> VRx     pata 2 (CH1) -> VRy
        patas 16 y 15 -> 3.3V   patas 14 y 9 -> GND
        pata 13 (CLK)  -> GPIO11 (23)     pata 12 (DOUT) -> GPIO9 (21)
        pata 11 (DIN)  -> GPIO10 (19)     pata 10 (CS)   -> GPIO8 (24)
      Opcion B, ADS1115 (modulo I2C)
        VDD -> 3.3V   GND y ADDR -> GND   A0 -> VRx   A1 -> VRy
        SDA -> GPIO2 (3)        SCL -> GPIO3 (5)
    Activa SPI (opcion A) o I2C (opcion B) en: sudo raspi-config > Interface Options

CONTROLES
    Palanca izq/der          gira el submarino
    Palanca arriba/abajo     avanza o retrocede (al soltar vuelve al MOTOR del encoder)
    Pulsar palanca           lanza un torpedo hacia donde apunta el foco
    Mantener palanca         devuelve el foco al frente
    Girar encoder            mueve la funcion seleccionada
    Pulsar encoder           cambia de funcion: RUMBO, MOTOR, FOCO, RADAR
    Mantener pulsado         detiene el motor; si sigues 2 segundos, abre la PAUSA
    Acercar mano al sensor   dispara el pulso de sonar
    Teclado (para probar):   flechas izq/der, ENTER, X = detener, ESPACIO = sonar
                             W A S D = palanca, T = torpedo, F = foco al frente
                             F11 = pantalla completa, ESC = pausa / volver
    El menu tiene una DEMOSTRACION: una cueva con todo cerca, donde no se pierde

MENUS
    Girar encoder o palanca arriba/abajo    elige
    Pulsar encoder o palanca                acepta
    Mantener encoder                        vuelve

FAUNA DEL ABISMO
    Medusas      brillan en la oscuridad; si las tocas, su descarga ciega el radar
    Rape         su luz imita a una capsula; el foco lo delata antes de que muerda
    Leviatan     serpiente gigante que despierta con el sonar; aguanta 3 torpedos
    Perlas       dan puntos, y mas si juntas varias seguidas
    Plancton     se enciende cuando pasas cerca

MISIONES
    El general Quiroga encarga misiones al azar en cada nivel: rescatar una
    sonda, fotografiar un rape, usar poco el sonar, herir al leviatan y otras.
    Al cumplir una, llama por radio y da otra (hasta 3 por nivel).

SONIDO
    Sale por el buzzer y tambien por los parlantes o el HDMI. El general habla
    con la voz del sistema si hay una en espanol. En la Raspberry se instala con:
        sudo apt install espeak-ng
    Sin voz, se escucha como una radio y su mensaje aparece escrito.

GUARDADO
    La partida se guarda sola cada 10 segundos, al pausar y al salir, en el
    archivo submarino_datos.json, junto a este programa. Tambien guarda los
    records, los ajustes y las estadisticas.
"""
import json
import math
import os
import queue
import random
import shutil
import subprocess
import sys
import threading
import time
import warnings
from array import array
from collections import deque

import pygame

# =====================================================================
# CONFIGURACION: lo que probablemente quieras cambiar esta aqui
# =====================================================================
PIN_CLK, PIN_DT, PIN_SW = 17, 27, 22
PIN_TRIG, PIN_ECHO = 23, 24
PIN_BUZZER = 18
PIN_JOY_SW = 25
CANAL_X, CANAL_Y = 0, 1      # entradas del conversor donde van VRx y VRy
CONVERSOR = "AUTO"           # "AUTO", "MCP3008", "ADS1115" o "NINGUNO"
INVERTIR_JOY_X = False       # True si izquierda y derecha salen al reves
INVERTIR_JOY_Y = False       # True si avanzar y retroceder salen al reves
ZONA_MUERTA = 0.12           # holgura del centro de la palanca

INVERTIR_ENCODER = False     # True si gira al reves de lo que esperas
BUZZER_PASIVO = True         # False si tu buzzer es activo (solo hace "bip")
VOLUMEN = 1.0                # 0.0 a 1.0
DISTANCIA_MANO = 0.15        # metros: mas cerca que esto dispara el sonar
PANTALLA_COMPLETA = False    # valor inicial; despues se cambia en Ajustes
CREDITO = "Mahori Araki  |  Ing. Civil en Telecomunicaciones UdeC"
ARCHIVO_DATOS = "submarino_datos.json"
AUTOGUARDADO = 10            # segundos entre guardados automaticos

RECARGA_SONAR = 3.5          # segundos entre pulsos
DURACION_SONAR = 5.0         # segundos que quedan iluminadas las paredes
ALCANCE_SONAR = 460
OXIGENO_EXTRA = 1.0          # 1.5 = mas facil, 0.8 = mas dificil
CAPSULAS = 3

MINAS = True                 # False = cueva sin minas
ENEMIGOS = True              # False = cueva sin submarinos enemigos
PROB_ENEMIGO_NIVEL_1 = 0.5   # en el nivel 1 aparece solo a veces
TORPEDOS_INICIO = 4
TORPEDOS_MAX = 6             # cada capsula entrega 2 mas

# =====================================================================
ANCHO, ALTO, FPS = 1024, 600, 60
PANEL = 300
VISTA_W, VISTA_H = ANCHO - PANEL, ALTO
CELDA = 28
RADIO_SUB = 11

AGUA = (30, 96, 116)
ROCA = (104, 92, 78)
ROCA_BORDE = (176, 156, 124)
FONDO_PANEL = (19, 23, 26)
PLACA = (32, 38, 42)
LINEA = (62, 71, 75)
TEXTO = (214, 219, 208)
TENUE = (128, 140, 141)
AMBAR = (255, 178, 62)
VERDE = (104, 240, 150)
CIAN = (110, 224, 240)
ROJO = (255, 84, 66)

# nombre, factor de oxigeno, factor de dano
DIFICULTADES = [("FÁCIL", 1.5, 0.6), ("NORMAL", 1.0, 1.0), ("DIFÍCIL", 0.75, 1.3)]
MISIONES = True              # False = sin general ni misiones
MISIONES_POR_NIVEL = 3
GENERAL = "GENERAL QUIROGA"
FAUNA = True                 # False = cueva sin criaturas
VIOLETA = (196, 128, 255)

# Cada nivel cambia de bioma
BIOMAS = [
    {"nombre": "CUEVA AZUL", "agua": (30, 96, 116), "roca": (104, 92, 78),
     "borde": (176, 156, 124), "brillo": (110, 224, 240), "sonar": (104, 190, 214)},
    {"nombre": "JARDÍN ESMERALDA", "agua": (24, 108, 88), "roca": (74, 92, 68),
     "borde": (150, 204, 128), "brillo": (130, 255, 170), "sonar": (110, 214, 176)},
    {"nombre": "FOSA VOLCÁNICA", "agua": (110, 54, 44), "roca": (70, 50, 50),
     "borde": (250, 128, 64), "brillo": (255, 168, 86), "sonar": (226, 160, 124)},
    {"nombre": "ABISMO VIOLETA", "agua": (72, 56, 136), "roca": (78, 64, 104),
     "borde": (196, 148, 246), "brillo": (214, 156, 255), "sonar": (172, 156, 240)},
]
COLORES_MEDUSA = [(255, 110, 200), (110, 220, 255), (190, 130, 255), (120, 255, 190)]
PUNTOS_PERLA, PUNTOS_MEDUSA, PUNTOS_RAPE, PUNTOS_LEVIATAN = 20, 50, 120, 500

PUNTOS_CAPSULA, PUNTOS_ENEMIGO, PUNTOS_NIVEL = 100, 150, 300
MAX_RECORDS = 8
LETRAS = "ABCDEFGHIJKLMNÑOPQRSTUVWXYZ0123456789"

FUNCIONES = ["RUMBO", "MOTOR", "FOCO", "RADAR"]
ALCANCES_RADAR = [150, 220, 300, 400, 520]


def vec(grados):
    """0 = norte (arriba), 90 = este. Devuelve (x, y) de pantalla."""
    r = math.radians(grados)
    return math.sin(r), -math.cos(r)


def dif_angulo(a, b):
    """Diferencia mas corta para ir de b hasta a, entre -180 y 180."""
    return (a - b + 180) % 360 - 180


def mezcla(color, k):
    k = max(0.0, min(1.0, k))
    return int(color[0] * k), int(color[1] * k), int(color[2] * k)


# =====================================================================
# GUARDADO DE INFORMACION
# =====================================================================
class Datos:
    """Ajustes, partida en curso, records y estadisticas en un archivo JSON."""

    def __init__(self, ruta=None):
        self.ruta = ruta                 # None = no escribe en disco
        self.ajustes = {"volumen": 10, "dificultad": 1,
                        "completa": bool(PANTALLA_COMPLETA), "iniciales": "AAA",
                        "parlante": True, "voz": True}
        self.partida = None
        self.records = []
        self.total = {"partidas": 0, "niveles": 0, "hundidos": 0,
                      "nivel_max": 1, "segundos": 0.0, "misiones": 0}
        self.error = ""
        self.candado = threading.Lock()
        self.numero = self.escrito = 0
        self.hilo = None
        if ruta:
            self._cargar()

    @staticmethod
    def ruta_normal():
        carpeta = os.path.dirname(os.path.abspath(__file__))
        if not os.access(carpeta, os.W_OK):
            carpeta = os.path.expanduser("~")
        return os.path.join(carpeta, ARCHIVO_DATOS)

    def _cargar(self):
        if not os.path.exists(self.ruta):
            return
        try:
            with open(self.ruta, encoding="utf-8") as f:
                d = json.load(f)
            a = d["ajustes"]
            ini = "".join(c for c in str(a["iniciales"]) if c in LETRAS)[:3]
            ajustes = {
                "volumen": max(0, min(10, int(a["volumen"]))),
                "dificultad": max(0, min(len(DIFICULTADES) - 1, int(a["dificultad"]))),
                "completa": bool(a["completa"]), "iniciales": ini.ljust(3, "A"),
                "parlante": bool(a.get("parlante", True)),
                "voz": bool(a.get("voz", True))}
            records = [{"nombre": str(x["nombre"])[:3], "puntos": int(x["puntos"]),
                        "nivel": int(x["nivel"]), "dificultad": str(x["dificultad"]),
                        "fecha": str(x["fecha"])} for x in d["records"]]
            total = {k: type(v)(d["total"].get(k, v)) for k, v in self.total.items()}
            partida = d["partida"] if isinstance(d["partida"], dict) else None
        except Exception as e:
            # Archivo danado: se conserva una copia y se parte de cero
            print("[Datos] archivo dañado: %s: %s" % (type(e).__name__, e))
            self.error = "El archivo de guardado estaba dañado: se creó uno nuevo"
            try:
                os.replace(self.ruta, self.ruta + ".danado")
            except OSError:
                pass
            return
        self.ajustes, self.total, self.partida = ajustes, total, partida
        self.records = sorted(records, key=lambda x: -x["puntos"])[:MAX_RECORDS]

    def guardar(self):
        """Escribe en otro hilo, para que la tarjeta SD no frene el juego."""
        if not self.ruta:
            return
        texto = json.dumps({"version": 1, "ajustes": self.ajustes,
                            "partida": self.partida, "records": self.records,
                            "total": self.total}, ensure_ascii=False, indent=1)
        self.numero += 1
        self.hilo = threading.Thread(target=self._escribir,
                                     args=(texto, self.numero))
        self.hilo.start()

    def _escribir(self, texto, numero):
        with self.candado:
            if numero < self.escrito:
                return                   # ya se guardo algo mas nuevo
            temporal = self.ruta + ".tmp"
            try:
                # Escribe aparte y reemplaza: un corte de luz no lo rompe
                with open(temporal, "w", encoding="utf-8") as f:
                    f.write(texto)
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(temporal, self.ruta)
                self.escrito = numero
                self.error = ""
            except OSError as e:
                self.error = "No se pudo guardar: %s" % (e.strerror or e)
                print("[Datos]", self.error)

    def es_record(self, puntos):
        return puntos > 0 and (len(self.records) < MAX_RECORDS
                               or puntos > self.records[-1]["puntos"])

    def agregar_record(self, nombre, puntos, nivel, dificultad):
        nuevo = {"nombre": nombre, "puntos": int(puntos), "nivel": nivel,
                 "dificultad": DIFICULTADES[dificultad][0],
                 "fecha": time.strftime("%d-%m-%Y")}
        self.records.append(nuevo)
        self.records.sort(key=lambda x: -x["puntos"])
        del self.records[MAX_RECORDS:]
        self.ajustes["iniciales"] = nombre
        return self.records.index(nuevo)

    def cerrar(self):
        self.guardar()
        if self.hilo:
            self.hilo.join(timeout=3)


# =====================================================================
# SONIDO: un hilo aparte para que el juego nunca se trabe
# =====================================================================
class Parlante:
    """Convierte las mismas notas del buzzer en audio para parlantes o HDMI."""
    MUESTRAS = 22050

    def __init__(self, sonidos):
        pygame.mixer.init(self.MUESTRAS, -16, 1, 512)
        pygame.mixer.set_num_channels(14)
        self.son = sonidos
        # Onda suave: una senoide con algunos armonicos
        self.onda = [int(9500 * (math.sin(i * math.tau / 256)
                                 + 0.32 * math.sin(3 * i * math.tau / 256)
                                 + 0.14 * math.sin(5 * i * math.tau / 256)))
                     for i in range(256)]
        self.cola = queue.Queue(10)
        self.hilo = threading.Thread(target=self._bucle, daemon=True)
        self.hilo.start()

    def tocar(self, notas):
        try:
            self.cola.put_nowait(list(notas))
        except queue.Full:
            pass                         # hay demasiados sonidos a la vez

    def sintetizar(self, notas):
        datos, fase, previo, onda = array("h"), 0.0, 0.0, self.onda
        for frec, vol, seg in notas:
            n = int(seg * self.MUESTRAS)
            if n <= 0:
                continue
            paso = max(0, frec) * 256 / self.MUESTRAS
            vol = vol if frec > 0 else 0.0
            sube = min(n, 60)            # transicion corta: evita chasquidos
            datos.extend([int(onda[int(fase + paso * i) & 255]
                              * (previo + (vol - previo) * i / sube)) for i in range(sube)])
            datos.extend([int(onda[int(fase + paso * i) & 255] * vol)
                          for i in range(sube, n)])
            fase, previo = (fase + paso * n) % 256, vol
        if previo:
            datos.extend([int(onda[int(fase + i) & 255] * previo * (1 - i / 120))
                          for i in range(120)])
        return datos.tobytes()

    def _sonar(self, notas, fuerza=1.0):
        volumen = VOLUMEN * self.son.volumen * fuerza
        if volumen > 0.01 and self.son.usar_parlante:
            sonido = pygame.mixer.Sound(buffer=self.sintetizar(notas))
            sonido.set_volume(min(1.0, volumen))
            sonido.play()

    def _bucle(self):
        motor = crujido = burbuja = time.monotonic() + 3
        while self.son.vivo:
            try:
                try:
                    self._sonar(self.cola.get(timeout=0.03))
                    continue
                except queue.Empty:
                    pass
                ahora = time.monotonic()
                if not self.son.ambiente:
                    continue
                if self.son.velocidad > 4 and ahora > motor:
                    motor = ahora + max(0.13, 0.5 - self.son.velocidad / 250)
                    self._sonar([(62, 0.9, 0.03), (48, 0.6, 0.04)], 0.5)
                if ahora > burbuja:
                    burbuja = ahora + random.uniform(2.5, 7)
                    base = random.randint(380, 760)
                    self._sonar([(base + 70 * i, 0.5 - 0.05 * i, 0.016)
                                 for i in range(8)], 0.3)
                if ahora > crujido:
                    crujido = ahora + random.uniform(12, 28)
                    self._sonar(Sonidos.crujido(), 0.6)
            except Exception as e:
                print("[Parlante] %s: %s" % (type(e).__name__, e))
                return


class Voz:
    """Hace hablar al general con la voz del sistema, si hay una en espanol."""
    WINDOWS = (
        "Add-Type -AssemblyName System.Speech;"
        "$s=New-Object System.Speech.Synthesis.SpeechSynthesizer;"
        "$v=$s.GetInstalledVoices()|?{$_.Enabled -and "
        "$_.VoiceInfo.Culture.TwoLetterISOLanguageName -eq 'es'};"
        "if(-not $v){exit 3};"
        "$h=$v|?{$_.VoiceInfo.Gender -eq 'Male'}|select -First 1;"
        "if(-not $h){$h=$v|select -First 1};"
        "$s.SelectVoice($h.VoiceInfo.Name);$s.Volume=[int]$env:ABISMO_VOLUMEN;"
        "if($env:ABISMO_TEXTO){$s.Speak($env:ABISMO_TEXTO)}")

    def __init__(self):
        self.disponible, self.activa, self.volumen = False, True, 1.0
        self.proceso = self.orden = None
        try:
            if sys.platform.startswith("win"):
                self.orden = ["powershell", "-NoProfile", "-Command", self.WINDOWS]
                threading.Thread(target=self._revisar, daemon=True).start()
            elif sys.platform == "darwin":
                self.orden, self.disponible = ["say", "-v", "Juan"], True
            else:
                programa = shutil.which("espeak-ng") or shutil.which("espeak")
                if programa:
                    self.orden = [programa, "-v", "es", "-s", "150", "-p", "22"]
                    self.disponible = True
        except Exception as e:
            print("[Voz]", e)

    def _lanzar(self, texto):
        entorno = dict(os.environ, ABISMO_TEXTO=texto,
                       ABISMO_VOLUMEN=str(int(100 * min(1.0, self.volumen))))
        orden = list(self.orden)
        extra = {}
        if sys.platform.startswith("win"):
            extra["creationflags"] = 0x08000000      # sin ventana negra
        else:
            if "espeak" in orden[0]:
                orden += ["-a", entorno["ABISMO_VOLUMEN"]]
            orden.append(texto)
        return subprocess.Popen(orden, env=entorno, stdin=subprocess.DEVNULL,
                                stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL, **extra)

    def _revisar(self):
        """En Windows comprueba si hay una voz en espanol instalada."""
        try:
            self.disponible = self._lanzar("").wait(timeout=20) == 0
        except Exception as e:
            print("[Voz]", e)

    def hablar(self, texto):
        """Devuelve True si el sistema va a decir el texto."""
        self.callar()
        if not (self.disponible and self.activa and self.volumen > 0.01):
            return False
        try:
            self.proceso = self._lanzar(texto)
            return True
        except Exception as e:
            print("[Voz]", e)
            self.disponible = False
            return False

    def callar(self):
        if self.proceso and self.proceso.poll() is None:
            try:
                self.proceso.terminate()
            except OSError:
                pass
        self.proceso = None


class Sonidos:
    """El buzzer toca una nota a la vez; la de mayor prioridad gana.
    Cada nota es (frecuencia_hz, volumen 0-1, segundos)."""

    def __init__(self):
        self.salida = None
        self.cola = []
        self.prioridad = -1
        self.volumen = 1.0       # se cambia en Ajustes
        self.velocidad = 0.0     # la actualiza el juego
        self.ambiente = False
        self.vivo = True
        self.candado = threading.Lock()
        self.hilo = None
        self.parlante = None
        self.usar_parlante = True

    def abrir_parlante(self):
        try:
            self.parlante = Parlante(self)
        except Exception as e:           # sin tarjeta de sonido se juega igual
            print("[Parlante] no disponible: %s" % e)

    def conectar(self, salida):
        self.salida = salida
        self.hilo = threading.Thread(target=self._bucle, daemon=True)
        self.hilo.start()

    def tocar(self, notas, prioridad):
        notas = list(notas)
        if self.parlante:
            self.parlante.tocar(notas)
        if self.salida is None:
            return
        with self.candado:
            if prioridad >= self.prioridad:
                self.cola = list(notas)
                self.prioridad = prioridad

    def _nota(self, frec, vol, seg):
        vol *= VOLUMEN * self.volumen
        if frec <= 0 or vol <= 0.01:
            self.salida.value = 0
        elif BUZZER_PASIVO:
            self.salida.frequency = int(max(30, min(8000, frec)))
            self.salida.value = 0.5 * vol * vol   # menos ciclo = mas suave
        else:
            self.salida.value = 1 if vol > 0.35 else 0
        time.sleep(seg)

    def _bucle(self):
        prox_motor = prox_crujido = time.monotonic() + 4
        while self.vivo:
            with self.candado:
                nota = self.cola.pop(0) if self.cola else None
                if nota is None:
                    self.prioridad = -1
            try:
                if nota:
                    self._nota(*nota)
                    continue
                ahora = time.monotonic()
                if self.ambiente and ahora > prox_crujido:
                    prox_crujido = ahora + random.uniform(12, 28)
                    self.tocar(self.crujido(), 0)
                elif self.ambiente and self.velocidad > 4 and ahora > prox_motor:
                    # Golpe de helice: mas rapido cuanto mas rapido vas
                    prox_motor = ahora + max(0.11, 0.5 - self.velocidad / 250)
                    self._nota(58, 0.45, 0.022)
                    self._nota(44, 0.35, 0.022)
                    self._nota(0, 0, 0)
                else:
                    self._nota(0, 0, 0.01)
            except Exception:
                return            # el buzzer se cerro

    # ---- efectos ----
    def ping(self, eco_seg=None):
        """Ping clasico de submarino. El eco tarda mas si la pared esta lejos."""
        notas = []
        n = 34
        for i in range(n):
            caida = (1 - i / n) ** 1.6
            notas.append((1480 - 50 * i / n, caida, 0.024))
        if eco_seg is not None:
            notas.append((0, 0, eco_seg))
            for i in range(16):
                notas.append((1440, 0.5 * (1 - i / 16), 0.022))
        self.tocar(notas, 4)

    @staticmethod
    def crujido():
        """El casco se queja por la presion."""
        f = random.uniform(95, 170)
        notas = []
        for _ in range(random.randint(16, 34)):
            f = max(60, min(260, f + random.uniform(-16, 13)))
            notas.append((f, random.uniform(0.2, 0.6), 0.018))
        return notas

    def choque(self):
        self.tocar([(random.randint(45, 260), 1 - i / 16, 0.014)
                    for i in range(15)], 6)

    # ---- botones y menus ----
    def clic(self, agudo=False):
        self.tocar([(1500 if agudo else 1100, 0.5, 0.012), (0, 0, 0.004)], 1)

    def seleccion(self):
        """Aceptar una opcion."""
        self.tocar([(700, 0.6, 0.03), (1050, 0.7, 0.035), (1400, 0.6, 0.05)], 3)

    def volver(self):
        self.tocar([(1050, 0.6, 0.03), (700, 0.6, 0.06)], 3)

    def valor(self, parte):
        """Cambiar un ajuste: mas agudo cuanto mas alto el valor."""
        self.tocar([(500 + 900 * parte, 0.7, 0.05)], 3)

    def error(self):
        self.tocar([(200, 0.7, 0.07), (0, 0, 0.03), (160, 0.7, 0.1)], 3)

    def letra(self):
        self.tocar([(1250, 0.6, 0.02), (1900, 0.5, 0.03)], 3)

    def pausa(self, entra):
        notas = [(880, 0.6, 0.05), (660, 0.6, 0.05), (440, 0.6, 0.09)]
        self.tocar(notas if entra else notas[::-1], 4)

    def inmersion(self):
        """Tanques llenandose al empezar un nivel."""
        self.tocar([(620 - 9 * i + random.randint(-50, 50), 0.75 - i / 80, 0.02)
                    for i in range(48)], 4)

    # ---- instrumentos del submarino ----
    def funcion(self, cual):
        """Cada funcion del encoder tiene su propia nota."""
        nota = (523, 659, 784, 988)[cual]
        self.tocar([(nota, 0.6, 0.035), (nota * 2, 0.5, 0.05)], 3)

    def timon(self, derecha):
        self.tocar([(330, 0.5, 0.014), (440 if derecha else 250, 0.5, 0.018)], 1)

    def motor(self, potencia):
        base = 90 + 34 * abs(potencia)
        notas = [(base + 5 * i, 0.8, 0.012) for i in range(10)]
        self.tocar(notas if potencia else [(140 - 9 * i, 0.8, 0.02) for i in range(10)], 2)

    def foco_gira(self, derecha):
        self.tocar([(900 + (30 if derecha else -30) * i, 0.35, 0.008) for i in range(6)], 1)

    def foco_centro(self):
        self.tocar([(1300, 0.5, 0.03), (900, 0.5, 0.03), (1300, 0.6, 0.05)], 3)

    def alcance(self, cual):
        self.tocar([(600 + 180 * cual, 0.5, 0.03), (0, 0, 0.02),
                    (600 + 180 * cual, 0.4, 0.03)], 2)

    def sonar_listo(self):
        self.tocar([(1200, 0.4, 0.04), (1800, 0.5, 0.07)], 1)

    def torpedo_listo(self):
        """El tubo se vuelve a cargar."""
        self.tocar([(260, 0.7, 0.018), (0, 0, 0.05), (380, 0.7, 0.022)], 1)

    def torpedo_enemigo(self):
        self.tocar([(1500, 0.9, 0.05), (0, 0, 0.03)] * 4, 5)

    def reparar(self):
        self.tocar([(392, 0.6, 0.06), (494, 0.6, 0.06), (587, 0.7, 0.1)], 4)

    def camara(self):
        self.tocar([(2400, 0.8, 0.012), (0, 0, 0.03), (1500, 0.8, 0.02),
                    (3000, 0.5, 0.05)], 5)

    # ---- radio y misiones ----
    def radio(self):
        """Estatica y dos tonos: llama el general."""
        ruido = [(random.randint(500, 3200), 0.4, 0.007) for _ in range(20)]
        self.tocar(ruido + [(1320, 0.7, 0.07), (0, 0, 0.04), (1320, 0.7, 0.1)], 5)

    def habla(self):
        """Silaba de radio, cuando no hay voz del sistema."""
        tono = random.choice((132, 148, 165, 176, 196))
        self.tocar([(tono, 0.7, 0.022), (tono * 1.12, 0.6, 0.024)], 1)

    def avance(self):
        self.tocar([(988, 0.6, 0.05), (1319, 0.7, 0.09)], 4)

    def mision_cumplida(self):
        self.tocar([(523, .8, .09), (523, .8, .05), (659, .8, .09), (784, .8, .09),
                    (0, 0, .03), (1047, .9, .12), (784, .7, .08), (1047, .9, .28)], 7)

    def mision_fallida(self):
        self.tocar([(392, .8, .14), (349, .8, .14), (294, .8, .3)], 6)

    def record(self):
        self.tocar([(784, .8, .08), (988, .8, .08), (1175, .8, .08), (1568, .9, .3)], 7)

    def sonar_no_listo(self):
        self.tocar([(180, 0.6, 0.06), (0, 0, 0.03), (150, 0.6, 0.08)], 3)

    def proximidad(self):
        self.tocar([(2300, 0.55, 0.035)], 2)

    def alarma(self):
        """Claxon de inmersion."""
        una = [(330 + 14 * i, 0.9, 0.018) for i in range(16)]
        self.tocar(una + [(0, 0, 0.08)] + una, 5)

    def capsula(self):
        self.tocar([(660, 0.8, 0.08), (880, 0.8, 0.08), (1320, 0.8, 0.16)], 5)

    def torpedo(self):
        """Compuerta, aire comprimido y helice que se aleja."""
        notas = [(180, 1, 0.02), (90, 1, 0.03)]
        notas += [(random.randint(500, 1500), 1 - i / 14, 0.01) for i in range(10)]
        notas += [(260 - 5 * i, 0.8 - i / 34, 0.018) for i in range(24)]
        self.tocar(notas, 4)

    def explosion(self, fuerza=1.0):
        self.tocar([(random.randint(35, 60 + 190 * (30 - i) // 30),
                     fuerza * (1 - i / 34), 0.02) for i in range(30)], 6)

    def contacto(self):
        """Un enemigo te detecto."""
        self.tocar([(950, 0.9, 0.09), (620, 0.9, 0.09)] * 3, 5)

    def rugido(self):
        """El leviatan: un gemido grave que ondula."""
        self.tocar([(88 + 34 * math.sin(i / 3.2) + random.uniform(-5, 5),
                     0.95 - i / 70, 0.022) for i in range(52)], 5)

    def descarga(self):
        self.tocar([(random.choice((1700, 2600, 900)), 0.8, 0.012)
                    for _ in range(22)], 5)

    def mordida(self):
        self.tocar([(520 - 34 * i, 1, 0.014) for i in range(12)], 6)

    def perla(self, combo):
        base = 880 * 1.122 ** (2 * combo)
        self.tocar([(base, 0.6, 0.04), (base * 1.5, 0.6, 0.07)], 3)

    def sin_torpedos(self):
        self.tocar([(240, 0.6, 0.05), (0, 0, 0.04), (240, 0.6, 0.05)], 3)

    def victoria(self):
        self.tocar([(523, .8, .12), (659, .8, .12), (784, .8, .12),
                    (0, 0, .04), (1047, .9, .35)], 8)

    def derrota(self):
        self.tocar([(420 - 9 * i, 1 - i / 50, 0.035) for i in range(40)], 8)

    def cerrar(self):
        self.vivo = False
        if self.hilo:
            self.hilo.join(timeout=0.5)
        if self.parlante:
            self.parlante.hilo.join(timeout=0.5)
            pygame.mixer.quit()


# =====================================================================
# JOYSTICK KY-023 a traves de un conversor analogico-digital
# =====================================================================
class LectorMCP3008:
    def __init__(self):
        import gpiozero
        self.canales = [gpiozero.MCP3008(channel=CANAL_X),
                        gpiozero.MCP3008(channel=CANAL_Y)]

    def leer(self):
        return self.canales[0].value, self.canales[1].value

    def cerrar(self):
        for c in self.canales:
            c.close()


class LectorADS1115:
    DIRECCION = 0x48

    def __init__(self):
        from smbus2 import SMBus
        self.bus = SMBus(1)
        try:
            self.leer()           # falla si no hay nada conectado
        except Exception:
            self.bus.close()
            raise

    def _canal(self, n):
        # Una lectura, rango +-4.096 V, 860 muestras por segundo
        self.bus.write_i2c_block_data(self.DIRECCION, 1,
                                      [0xC3 | (n << 4), 0xE3])
        time.sleep(0.002)
        a, b = self.bus.read_i2c_block_data(self.DIRECCION, 0, 2)
        v = (a << 8) | b
        if v > 32767:
            v = 0
        return min(1.0, v / 32767 * 4.096 / 3.3)

    def leer(self):
        return self._canal(CANAL_X), self._canal(CANAL_Y)

    def cerrar(self):
        self.bus.close()


class Palanca:
    """Lee la palanca en un hilo aparte. x: -1 izq, +1 der. y: +1 avanzar."""

    def __init__(self):
        self.x = self.y = 0.0
        self.vivo = True
        self.lector = None
        tipos = {"MCP3008": LectorMCP3008, "ADS1115": LectorADS1115}
        nombres = ["ADS1115", "MCP3008"] if CONVERSOR == "AUTO" else [CONVERSOR]
        for nombre in nombres:
            lector = None
            try:
                lector = tipos[nombre]()
                self.centro = self._calibrar(lector)
                self.lector = lector
                print("[Joystick] listo con %s" % nombre)
                break
            except Exception as e:
                print("[Joystick] %s: %s" % (nombre, e))
                if lector:
                    lector.cerrar()
        if self.lector is None:
            raise RuntimeError("no se encontro la palanca")
        self.hilo = threading.Thread(target=self._bucle, daemon=True)
        self.hilo.start()

    @staticmethod
    def _calibrar(lector):
        """La posicion de reposo al arrancar es el centro."""
        muestras = []
        for _ in range(15):
            muestras.append(lector.leer())
            time.sleep(0.01)
        centro = [sorted(m[i] for m in muestras)[7] for i in (0, 1)]
        if not all(0.25 < c < 0.75 for c in centro):
            # Cables sueltos dan valores pegados en 0 o 1
            raise RuntimeError("lectura fuera del centro %.2f, %.2f "
                               "(revisa cables y no toques la palanca al iniciar)"
                               % tuple(centro))
        return centro

    @staticmethod
    def _eje(valor, centro):
        v = (valor - centro) / ((1 - centro) if valor > centro else centro)
        if abs(v) < ZONA_MUERTA:
            return 0.0
        # 0.95: muchas palancas no llegan justo al extremo
        v = math.copysign((abs(v) - ZONA_MUERTA) / (0.95 - ZONA_MUERTA), v)
        return max(-1.0, min(1.0, v))

    def _bucle(self):
        fallas = 0
        while self.vivo:
            try:
                vx, vy = self.lector.leer()
                fallas = 0
            except Exception:
                fallas += 1
                if fallas > 5:          # se desconecto: soltar los mandos
                    self.x = self.y = 0.0
                time.sleep(0.1)
                continue
            x = self._eje(vx, self.centro[0])
            y = -self._eje(vy, self.centro[1])   # arriba suele dar valor bajo
            self.x = -x if INVERTIR_JOY_X else x
            self.y = -y if INVERTIR_JOY_Y else y
            time.sleep(0.012)

    def cerrar(self):
        self.vivo = False
        self.hilo.join(timeout=0.5)
        self.lector.cerrar()


# =====================================================================
# HARDWARE: si algo falta, el juego sigue con teclado
# =====================================================================
class Controles:
    def __init__(self, sonidos):
        self.encoder = self.boton = self.sensor = self.buzzer = None
        self.palanca = self.boton_joy = None
        self.joy_t = None            # cuando se pulso la palanca
        self.joy_largo = False
        self.avisos = []
        self.pasos_previos = 0
        self.t_pulsado = None
        self.largo_enviado = self.pausa_enviada = self.pausa = False
        self.mano_lista = True
        self.inicio = time.monotonic()
        self.distancia = None

        try:
            import gpiozero
        except ImportError:
            self.avisos.append("gpiozero no instalado: modo teclado")
            return
        warnings.filterwarnings("ignore", module="gpiozero")

        def probar(nombre, crear):
            try:
                return crear()
            except Exception as e:
                self.avisos.append("%s no disponible" % nombre)
                print("[%s] %s: %s" % (nombre, type(e).__name__, e))
                return None

        self.encoder = probar("Encoder", lambda: gpiozero.RotaryEncoder(
            PIN_CLK, PIN_DT, max_steps=0))
        self.boton = probar("Botón", lambda: gpiozero.Button(
            PIN_SW, pull_up=True, bounce_time=0.02))
        self.sensor = probar("Ultrasónico", lambda: gpiozero.DistanceSensor(
            echo=PIN_ECHO, trigger=PIN_TRIG, max_distance=1,
            queue_len=3, partial=True))
        if BUZZER_PASIVO:
            self.buzzer = probar("Buzzer", lambda: gpiozero.PWMOutputDevice(
                PIN_BUZZER, frequency=440, initial_value=0))
        else:
            self.buzzer = probar("Buzzer", lambda: gpiozero.DigitalOutputDevice(
                PIN_BUZZER, initial_value=False))
        if self.buzzer:
            sonidos.conectar(self.buzzer)
        if CONVERSOR != "NINGUNO":
            self.palanca = probar("Joystick", Palanca)
            self.boton_joy = probar("Botón joystick", lambda: gpiozero.Button(
                PIN_JOY_SW, pull_up=True, bounce_time=0.02))

    def leer_palanca(self):
        """Devuelve (x, y, pulsacion_corta, pulsacion_larga)."""
        corto = largo = False
        if self.boton_joy:
            ahora = time.monotonic()
            if self.boton_joy.is_pressed:
                if self.joy_t is None:
                    self.joy_t, self.joy_largo = ahora, False
                elif not self.joy_largo and ahora - self.joy_t > 0.5:
                    self.joy_largo = largo = True
            elif self.joy_t is not None:
                corto = not self.joy_largo
                self.joy_t = None
        if self.palanca:
            return self.palanca.x, self.palanca.y, corto, largo
        return 0.0, 0.0, corto, largo

    def leer(self):
        """Devuelve (giro, pulsacion_corta, pulsacion_larga, sonar)."""
        giro, corto, largo, sonar = 0, False, False, False
        ahora = time.monotonic()
        self.pausa = False               # True al mantener 2 segundos

        if self.encoder:
            pasos = self.encoder.steps
            giro = pasos - self.pasos_previos
            self.pasos_previos = pasos
            if INVERTIR_ENCODER:
                giro = -giro

        if self.boton:
            if self.boton.is_pressed:
                if self.t_pulsado is None:
                    self.t_pulsado, self.largo_enviado = ahora, False
                    self.pausa_enviada = False
                elif not self.largo_enviado and ahora - self.t_pulsado > 0.7:
                    self.largo_enviado = largo = True
                elif not self.pausa_enviada and ahora - self.t_pulsado > 2.0:
                    self.pausa_enviada = self.pausa = True
            elif self.t_pulsado is not None:
                corto = not self.largo_enviado
                self.t_pulsado = None

        if self.sensor and ahora - self.inicio > 1.5:
            d = self.sensor.distance
            self.distancia = d
            if 0.015 < d < DISTANCIA_MANO and self.mano_lista:
                sonar, self.mano_lista = True, False
            elif d > DISTANCIA_MANO + 0.08:
                self.mano_lista = True     # hay que retirar la mano
        return giro, corto, largo, sonar

    def cerrar(self):
        if self.palanca:
            self.palanca.cerrar()
        for d in (self.encoder, self.boton, self.boton_joy, self.sensor, self.buzzer):
            if d:
                try:
                    d.close()
                except Exception:
                    pass


# =====================================================================
# CUEVA PROCEDURAL
# =====================================================================
class Cueva:
    def __init__(self, nivel=1, semilla=None):
        self.azar = random.Random(semilla)
        self.bioma = BIOMAS[(nivel - 1) % len(BIOMAS)]
        self.cols = min(96, 60 + 6 * nivel)
        self.filas = min(76, 44 + 5 * nivel)
        while not self._generar():
            pass
        self.ancho = (self.cols - 1) * CELDA
        self.alto = (self.filas - 1) * CELDA
        self._construir_paredes()

    def _generar(self):
        C, F, az = self.cols, self.filas, self.azar
        g = [[x < 3 or y < 3 or x >= C - 3 or y >= F - 3 or az.random() < 0.455
              for x in range(C)] for y in range(F)]

        def vecinos(m, x, y, r=1):
            return sum(m[j][i]
                       for j in range(max(0, y - r), min(F, y + r + 1))
                       for i in range(max(0, x - r), min(C, x + r + 1)))

        # Automata celular: el ruido se transforma en tuneles y camaras
        for paso in range(6):
            n = [[True] * C for _ in range(F)]
            for y in range(3, F - 3):
                for x in range(3, C - 3):
                    v = vecinos(g, x, y)
                    n[y][x] = v >= 5 or (paso < 3 and vecinos(g, x, y, 2) <= 3)
            g = n

        # Campo suavizado 0..1 (0 = agua, 1 = roca). La pared esta en 0.5
        self.campo = [[1.0] * C for _ in range(F)]
        for y in range(1, F - 1):
            for x in range(1, C - 1):
                self.campo[y][x] = vecinos(g, x, y) / 9.0

        # Nos quedamos con la zona navegable mas grande
        libres = {(x, y) for y in range(F) for x in range(C)
                  if self.campo[y][x] == 0}
        mejor = set()
        while libres:
            comp = set(self._bfs(next(iter(libres)), libres))
            libres -= comp
            if len(comp) > len(mejor):
                mejor = comp
        if len(mejor) < C * F * 0.13:
            return False
        self.navegable = mejor

        # Inicio y salida en extremos opuestos, capsulas repartidas
        a = az.choice(sorted(mejor))
        d = self._bfs(a, mejor)
        inicio = max(d, key=d.get)
        d = self._bfs(inicio, mejor)
        salida = max(d, key=d.get)
        if d[salida] < (C + F) * 0.6:
            return False
        puntos = [inicio, salida]
        for _ in range(CAPSULAS):
            candidatos = az.sample(sorted(mejor), min(120, len(mejor)))
            puntos.append(max(candidatos, key=lambda p: min(
                math.hypot(p[0] - q[0], p[1] - q[1]) for q in puntos)))

        # Largo del recorrido, para dar un oxigeno justo en cada mapa
        largo, actual, faltan = 0, inicio, puntos[2:]
        while faltan:
            d = self._bfs(actual, mejor)
            actual = min(faltan, key=d.get)
            largo += d[actual]
            faltan.remove(actual)
        largo += self._bfs(actual, mejor)[salida]
        self.recorrido = largo * CELDA

        def mundo(p):
            return p[0] * CELDA, p[1] * CELDA
        self.inicio, self.salida = mundo(inicio), mundo(salida)
        self.capsulas = [mundo(p) for p in puntos[2:]]
        return True

    @staticmethod
    def _bfs(origen, zona):
        dist = {origen: 0}
        cola = deque([origen])
        while cola:
            x, y = p = cola.popleft()
            for q in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                if q in zona and q not in dist:
                    dist[q] = dist[p] + 1
                    cola.append(q)
        return dist

    def densidad(self, x, y):
        """Mas de 0.5 = roca. Interpola para que las paredes sean curvas."""
        x /= CELDA
        y /= CELDA
        i, j = int(x), int(y)
        if x < 0 or y < 0 or i >= self.cols - 1 or j >= self.filas - 1:
            return 1.0
        fx, fy = x - i, y - j
        a, b = self.campo[j], self.campo[j + 1]
        return ((a[i] * (1 - fx) + a[i + 1] * fx) * (1 - fy)
                + (b[i] * (1 - fx) + b[i + 1] * fx) * fy)

    def rayo(self, x, y, grados, maximo, paso=7):
        """Distancia hasta la primera pared en esa direccion."""
        dx, dy = vec(grados)
        r = paso
        while r < maximo:
            if self.densidad(x + dx * r, y + dy * r) > 0.5:
                return r
            r += paso
        return maximo

    def _construir_paredes(self):
        """Marching squares: dibuja la roca y guarda los bordes."""
        self.imagen = pygame.Surface((self.ancho, self.alto))
        agua, roca = self.bioma["agua"], self.bioma["roca"]
        self.imagen.fill(agua)
        az = self.azar
        for _ in range(self.cols * self.filas // 2):
            p = az.randrange(self.ancho), az.randrange(self.alto)
            pygame.draw.circle(self.imagen, tuple(c + 34 for c in agua), p, az.choice((1, 1, 2)))

        self.bordes = []      # (x1, y1, x2, y2, xm, ym)
        for j in range(self.filas - 1):
            for i in range(self.cols - 1):
                esq = [(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)]
                val = [self.campo[b][a] for a, b in esq]
                if max(val) <= 0.5:
                    continue
                poli, cortes = [], []
                for k in range(4):
                    (xa, ya), (xb, yb) = esq[k], esq[(k + 1) % 4]
                    va, vb = val[k], val[(k + 1) % 4]
                    if va > 0.5:
                        poli.append((xa * CELDA, ya * CELDA))
                    if (va > 0.5) != (vb > 0.5):
                        t = (0.5 - va) / (vb - va)
                        p = ((xa + (xb - xa) * t) * CELDA,
                             (ya + (yb - ya) * t) * CELDA)
                        poli.append(p)
                        cortes.append(p)
                if len(poli) >= 3:
                    pygame.draw.polygon(self.imagen, roca, poli)
                for k in range(0, len(cortes) - 1, 2):
                    (x1, y1), (x2, y2) = cortes[k], cortes[k + 1]
                    self.bordes.append((x1, y1, x2, y2,
                                        (x1 + x2) / 2, (y1 + y2) / 2))

        # Textura de la roca
        for _ in range(self.cols * self.filas * 3):
            x, y = az.randrange(self.ancho), az.randrange(self.alto)
            al_borde = min(x, y, self.ancho - x, self.alto - y)
            if al_borde > az.uniform(5, 80) and self.densidad(x, y) > 0.56:
                t = az.choice((-20, -12, 12, 18))
                pygame.draw.circle(self.imagen, tuple(c + t for c in roca),
                                   (x, y), az.randint(1, 4))
        for x1, y1, x2, y2, _, _ in self.bordes:
            pygame.draw.line(self.imagen, self.bioma["borde"], (x1, y1), (x2, y2), 3)


# =====================================================================
# AMENAZAS
# =====================================================================
class Mina:
    def __init__(self, x, y):
        self.x, self.y = x, y


class Torpedo:
    def __init__(self, x, y, rumbo, propio):
        self.x, self.y, self.rumbo, self.propio = x, y, rumbo, propio
        self.vel = 230 if propio else 125
        self.vida = 3.0 if propio else 4.5


class Enemigo:
    """Patrulla, investiga el ruido del sonar y caza si te ve."""

    def __init__(self, x, y):
        self.x, self.y = x, y
        self.rumbo = random.uniform(0, 360)
        self.modo = "patrulla"       # patrulla, alerta, caza
        self.mapa = None             # distancias hasta el destino
        self.t_ruta = -99.0
        self.t_visto = -99.0
        self.t_disparo = 0.0

    def nodo(self, zona, x, y):
        i, j = round(x / CELDA), round(y / CELDA)
        return min(((a, b) for r in (1, 4) for a in range(i - r, i + r + 1)
                    for b in range(j - r, j + r + 1) if (a, b) in zona),
                   key=lambda p: (p[0] * CELDA - x) ** 2 + (p[1] * CELDA - y) ** 2,
                   default=None)

    def ir_a(self, cueva, x, y, t):
        destino = self.nodo(cueva.navegable, x, y)
        if destino:
            self.mapa = cueva._bfs(destino, cueva.navegable)
            self.t_ruta = t

    def mover(self, cueva, dt, vel, mirar=None):
        """Sigue la ruta nodo a nodo. Devuelve True si ya llego."""
        aqui = self.nodo(cueva.navegable, self.x, self.y)
        if not self.mapa or aqui not in self.mapa:
            return True
        i, j = aqui
        sig = min([aqui, (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)],
                  key=lambda p: self.mapa.get(p, 1e9))
        dx, dy = sig[0] * CELDA - self.x, sig[1] * CELDA - self.y
        d = math.hypot(dx, dy)
        if vel and d > 1:
            self.x += dx / d * min(d, vel * dt)
            self.y += dy / d * min(d, vel * dt)
        if mirar is None and d > 1:
            mirar = math.degrees(math.atan2(dx, -dy))
        if mirar is not None:
            tope = 130 * dt
            self.rumbo += max(-tope, min(tope, dif_angulo(mirar, self.rumbo)))
        return self.mapa[aqui] == 0


# =====================================================================
# FAUNA DEL ABISMO
# =====================================================================
class Medusa:
    def __init__(self, x, y, color, fase):
        self.cx, self.cy, self.color, self.fase = x, y, color, fase
        self.x, self.y = x, y

    def mover(self, t):
        self.x = self.cx + 13 * math.sin(t * 0.5 + self.fase)
        self.y = self.cy + 13 * math.sin(t * 0.8 + self.fase * 2)


class Rape:
    """Pez abisal: espera quieto con una luz que parece una capsula."""

    def __init__(self, x, y):
        self.cx, self.cy = self.x, self.y = x, y
        self.rumbo = 90.0
        self.t_ataque = -99.0
        self.mordio = False


class Leviatan(Enemigo):
    LARGO = 17

    def __init__(self, x, y, vida=3):
        super().__init__(x, y)
        self.vida = vida
        self.cuerpo = [(x, y)] * self.LARGO
        self.t_huida = -99.0             # hasta cuando se aleja
        self.t_caza = -99.0

    def arrastrar(self):
        """Cada vertebra sigue a la anterior."""
        px, py = self.x, self.y
        for i, (x, y) in enumerate(self.cuerpo):
            dx, dy = x - px, y - py
            d = math.hypot(dx, dy)
            if d > 12:
                x, y = px + dx / d * 12, py + dy / d * 12
            self.cuerpo[i] = (x, y)
            px, py = x, y


# =====================================================================
# MISIONES DEL GENERAL
# =====================================================================
# tipo: (titulo, frases que puede decir el general)
MISIONES_TEXTO = {
    "perlas": ("Recoge {n} perlas", (
        "Capitán, el laboratorio necesita perlas abisales. Tráigame {n}.",
        "Hay perlas brillando ahí abajo. Quiero {n} en mi escritorio.")),
    "minas": ("Destruye {n} minas", (
        "Esas minas cierran el paso a la flota. Destruya {n}, y desde lejos.",
        "Campo minado adelante, capitán. Limpie {n} minas con torpedos.")),
    "enemigo": ("Hunde un submarino enemigo", (
        "Detectamos un submarino hostil en la cueva. Mándelo al fondo.",
        "No estamos solos. Encuentre al enemigo antes de que él lo encuentre a usted.")),
    "medusas": ("Despeja {n} medusas", (
        "Las medusas están cegando nuestros radares. Despeje {n}.",
        "Cuidado con la descarga, capitán. Elimine {n} medusas a distancia.")),
    "foto": ("Fotografía un rape con el foco", (
        "Los biólogos quieren una foto del rape abisal. Alúmbrelo con el foco y no se acerque.",
        "Hay un pez que finge ser una cápsula. Ilumínelo y consiga la foto.")),
    "leviatan": ("Hiere al leviatán", (
        "Algo enorme se mueve ahí abajo. Dispárele, aunque sea una vez.",
        "Dicen que el leviatán es un mito. Demuéstreme que sangra.")),
    "rescate": ("Rescata la sonda perdida", (
        "Perdimos contacto con una sonda. Está marcada en celeste en su radar. Recupérela.",
        "Una sonda quedó atrapada en la cueva con datos secretos. Vaya por ella.")),
    "sonar": ("Sal usando el sonar {n} veces o menos", (
        "Silencio total, capitán. Use el sonar {n} veces como máximo y salga de ahí.",)),
    "casco": ("Sal con el casco sobre {n}%", (
        "Ese submarino es caro. Devuélvamelo con más de {n} por ciento del casco.",)),
    "tiempo": ("Sal antes de {reloj}", (
        "La marea está cambiando. Tiene {reloj} para salir. Muévase.",)),
}
MISIONES_AL_SALIR = ("sonar", "casco", "tiempo")
PREMIOS = {"torpedos": "2 torpedos", "oxigeno": "oxígeno", "casco": "reparación"}
SALUDOS = ("Aquí el general Quiroga.", "Atención, capitán.", "Capitán, escuche bien.",
           "Habla el general.", "Despierte, capitán.")
FELICITACIONES = ("Excelente trabajo, capitán.", "Así se hace. La flota lo aplaude.",
                  "Impecable. Sabía que no me equivocaba con usted.",
                  "Bien hecho. Le debo un café.")
REGANOS = ("Me decepciona, capitán.", "Eso no fue lo que ordené.",
           "Anotaré esto en su hoja de vida.")
PUNTOS_MISION = 200


# =====================================================================
# JUEGO
# =====================================================================
class Juego:
    def __init__(self, pantalla, sonidos, datos=None):
        self.datos = datos or Datos()
        self.pantalla = pantalla
        self.son = sonidos
        mono = "dejavusansmono,liberationmono,couriernew"
        self.f_chica = pygame.font.SysFont(mono, 12)
        self.f_media = pygame.font.SysFont(mono, 15, bold=True)
        self.f_dato = pygame.font.SysFont(mono, 21, bold=True)
        self.f_titulo = pygame.font.SysFont(mono, 60, bold=True)
        self.vista = pygame.Surface((VISTA_W, VISTA_H))
        # La luz se calcula en chico y se agranda: queda suave y es rapido
        self.luz = pygame.Surface((VISTA_W // 4, VISTA_H // 4))
        self.luz_foco = pygame.Surface((VISTA_W // 4, VISTA_H // 4))
        self.luz_grande = pygame.Surface((VISTA_W, VISTA_H))
        self.nivel = 1
        self.t = 0.0
        self.avisos = []
        self.hay_palanca = False
        self.f_enorme = pygame.font.SysFont(mono, 112, bold=True)
        self.voz = None                  # la crea main()
        self.son.usar_parlante = self.datos.ajustes["parlante"]
        self.f_bioma = pygame.font.SysFont(mono, 38, bold=True)
        self.muestra = False             # modo demostracion
        self.puntos = 0
        self.dif = self.datos.ajustes["dificultad"]
        self.salir = False
        self.destello = -99.0            # flash de la foto
        self.completa = self.datos.ajustes["completa"]
        self.sel = 0                     # opcion elegida del menu
        self.editando = False            # cambiando un valor en Ajustes
        self.confirma = None             # (pregunta, accion, estado al volver)
        self.letras = [0, 0, 0]
        self.pos_letra = 0
        self.nuevo_record = None
        self.t_joy = -99.0
        self.joy_suelto = True
        self.t_guardado = -99.0
        self.aviso_guardado = -99.0
        self.sonidos_listos = False
        self.son.volumen = self.datos.ajustes["volumen"] / 10
        self.estado = "inicio"
        self.t_estado = 0.0
        self.nueva_partida()
        self._iniciar_demo()

    def nueva_partida(self, semilla=None):
        # La semilla permite reconstruir la misma cueva al cargar
        self.semilla = random.randrange(2 ** 31) if semilla is None else semilla
        self.cueva = Cueva(self.nivel, self.semilla)
        self.x, self.y = self.cueva.inicio
        # Parte apuntando hacia el lado mas despejado
        self.rumbo = max(range(0, 360, 30), key=lambda a: self.cueva.rayo(
            self.x, self.y, a, 400))
        self.timon = self.rumbo          # rumbo pedido
        self.motor = 0                   # -2 .. 5
        self.vel = 0.0
        self.foco = 0                    # angulo relativo a la proa
        self.alcance = 2                 # indice de ALCANCES_RADAR
        self.empuje = 0.0                # motor real: palanca o encoder
        # Con palanca el encoder parte en FOCO; sin ella, en RUMBO
        self.funcion = 2 if self.hay_palanca else 0
        self.casco = 100.0
        self.ox_total = self.ox = (45 + self.cueva.recorrido / 30) * (
            OXIGENO_EXTRA * DIFICULTADES[self.dif][1])
        self.capsulas = list(self.cueva.capsulas)
        self.pulso = None                # (x, y, tiempo_inicio)
        self.t_sonar = -99.0
        self.barrido = 0.0
        self.ecos = deque()              # (x, y, tiempo, tipo)
        self.burbujas = []
        self.t_choque = self.t_prox = self.t_alarma = -99.0
        self.sacudida = 0.0
        self.motivo = ""
        self.municion = TORPEDOS_INICIO
        self.t_torpedo = -99.0
        self.hundidos = 0
        self.torpedos = []
        self.explosiones = []            # [x, y, tiempo, radio]
        self.t_descarga = -99.0          # radar ciego por una medusa
        self.t_toque = -99.0
        self.combo, self.t_combo = 0, -99.0
        self.flotantes = []              # [x, y, tiempo, texto, color]
        self.t_nivel = self.t
        self.mision, self.misiones_hechas = None, []
        self.sonda = None                # (x, y) de la sonda por rescatar
        self.usos_sonar = 0
        self.seg_nivel = 0.0
        self.t_foto = 0.0
        self.t_proxima = None            # cuando llama el general otra vez
        self.mensaje = None              # [texto, tiempo, letras dichas, con voz]
        self.sonar_avisado = self.torpedo_avisado = True
        self._poblar()
        self._poblar_fauna()

    def _poblar_fauna(self):
        cu = self.cueva
        az = random.Random(self.semilla + 7)     # no altera minas ni enemigos
        self.medusas, self.rapes, self.perlas = [], [], []
        self.leviatan = None
        self.plancton, self.encendido = [], {}
        nodos = sorted(cu.navegable)
        for _ in range(len(nodos) // 2):
            i, j = az.choice(nodos)
            self.plancton.append((i * CELDA + az.uniform(-26, 26),
                                  j * CELDA + az.uniform(-26, 26), az.choice((1, 1, 2, 3))))
        if not FAUNA:
            return
        claves = [cu.inicio, cu.salida] + list(cu.capsulas)

        def lugar(inicio, libre):
            for _ in range(60):
                i, j = az.choice(nodos)
                x, y = i * CELDA, j * CELDA
                otros = claves + [(m.x, m.y) for m in self.minas + self.medusas + self.rapes]
                if math.hypot(x - cu.inicio[0], y - cu.inicio[1]) > inicio and all(
                        math.hypot(x - a, y - b) > libre for a, b in otros):
                    return x, y
            return None
        for _ in range(min(14, 4 + 2 * self.nivel)):
            p = lugar(150, 62)
            if p:
                self.medusas.append(Medusa(*p, az.choice(COLORES_MEDUSA), az.uniform(0, 6)))
        for _ in range(min(4, self.nivel)):
            p = lugar(260, 110)
            if p:
                self.rapes.append(Rape(*p))
        for _ in range(min(22, 10 + 2 * self.nivel)):
            i, j = az.choice(nodos)
            self.perlas.append((i * CELDA, j * CELDA))
        if self.nivel >= 3 or (self.nivel == 2 and az.random() < 0.6):
            p = lugar(520, 40)
            if p:
                self.leviatan = Leviatan(*p)

    def _poblar(self):
        """Coloca minas y enemigos sin cerrar nunca el paso."""
        cu, az = self.cueva, self.cueva.azar
        self.minas, self.enemigos = [], []
        nodos = sorted(cu.navegable)
        claves = [cu.inicio, cu.salida] + list(cu.capsulas)

        def a_nodo(p):
            return round(p[0] / CELDA), round(p[1] / CELDA)
        if MINAS:
            paso = set(cu.navegable)
            meta = min(16, 4 + 2 * self.nivel)
            for _ in range(meta * 8):
                if len(self.minas) >= meta:
                    break
                i, j = az.choice(nodos)
                x, y = i * CELDA, j * CELDA
                if (math.hypot(x - self.x, y - self.y) < 200
                        or any(math.hypot(x - p[0], y - p[1]) < 85 for p in claves)
                        or any(math.hypot(x - m.x, y - m.y) < 100 for m in self.minas)):
                    continue
                # Debe quedar una ruta que esquive la mina
                libre = {p for p in paso if math.hypot(
                    p[0] * CELDA - x, p[1] * CELDA - y) > 50}
                alcanza = cu._bfs(a_nodo(cu.inicio), libre)
                if all(a_nodo(p) in alcanza for p in claves):
                    paso = libre
                    self.minas.append(Mina(x, y))
        if ENEMIGOS:
            if self.nivel == 1:
                n = 1 if az.random() < PROB_ENEMIGO_NIVEL_1 else 0
            else:
                n = az.randint(1, min(3, 1 + self.nivel // 2))
            lejos = [p for p in nodos if math.hypot(
                p[0] * CELDA - self.x, p[1] * CELDA - self.y) > 480]
            for p in az.sample(lejos, min(n, len(lejos))):
                self.enemigos.append(Enemigo(p[0] * CELDA, p[1] * CELDA))

    # ---------------- logica ----------------
    def actualizar(self, dt, giro, corto, largo, sonar,
                   palanca=(0.0, 0.0), centrar=False, fuego=False,
                   pausa=False, flechas=(0, 0)):
        self.t += dt
        self.son.ambiente = self.estado == "jugando"
        if self.estado != "jugando":
            self._menus(dt, giro, corto or fuego, largo, sonar, palanca, flechas)
            return
        self.datos.total["segundos"] += dt
        if pausa:
            self.guardar_partida()
            self.son.pausa(True)
            self._callar()
            self._ir("pausa")
            return
        if self.t - self.t_guardado > AUTOGUARDADO:
            self.guardar_partida()

        if corto:
            self.funcion = (self.funcion + 1) % len(FUNCIONES)
            self.son.funcion(self.funcion)
        if largo:
            self.motor = 0
            self.son.motor(0)
        if giro:
            self._girar(giro)
        if sonar:
            self._disparar_sonar()
        if centrar:
            self.foco = 0
            self.son.foco_centro()
        self._pilotar(dt, *palanca)
        self._mover(dt)
        self._radar(dt)
        if fuego:
            self._lanzar_torpedo()
        self._mover_torpedos(dt)
        self._mover_enemigos(dt)
        self._mover_fauna(dt)
        self._mover_mision(dt)
        self._avisos_de_carga()
        for m in list(self.minas):
            if m in self.minas and math.hypot(m.x - self.x, m.y - self.y) < 25:
                self.minas.remove(m)
                self._explotar(m.x, m.y, 80, "Chocaste con una mina")
        self._objetivos()

        self.ox -= dt
        if self.ox < self.ox_total * 0.2 and self.t - self.t_alarma > 8:
            self.t_alarma = self.t
            self.son.alarma()
        if self.ox <= 0:
            self._perder("Se acabó el oxígeno")
        elif self.casco <= 0:
            self._perder(self.motivo or "El casco cedió")

    # ---------------- misiones ----------------
    def _tipos_posibles(self, primera):
        tipos = []
        if len(self.perlas) >= 3:
            tipos.append("perlas")
        if len(self.minas) >= 3:
            tipos.append("minas")
        if self.enemigos:
            tipos.append("enemigo")
        if len(self.medusas) >= 3:
            tipos.append("medusas")
        if self.rapes:
            tipos.append("foto")
        if self.leviatan:
            tipos.append("leviatan")
        tipos.append("rescate")
        if self.casco >= 75:
            tipos.append("casco")
        if primera:
            tipos += ["sonar", "tiempo"]
        return [t for t in tipos if t not in self.misiones_hechas]

    def _asignar_mision(self, tipo=None, primera=False):
        """Elige una mision al azar entre las que se pueden cumplir."""
        tipos = self._tipos_posibles(primera)
        if not MISIONES or not (tipo or tipos):
            self.mision = None
            return False
        tipo = tipo or random.choice(tipos)
        n = {"perlas": min(len(self.perlas), random.randint(3, 5)), "minas": 2,
             "medusas": 2, "sonar": 4 + self.nivel // 2, "casco": 60}.get(tipo, 1)
        if tipo == "tiempo":
            n = int(40 + self.cueva.recorrido / 34) // 10 * 10
        if tipo == "rescate":
            dist = self.cueva._bfs(self._nodo_cerca(), self.cueva.navegable)
            lugares = [(i * CELDA, j * CELDA) for (i, j), d in dist.items() if d > 9]
            libres = [p for p in lugares if all(
                math.hypot(p[0] - m.x, p[1] - m.y) > 70 for m in self.minas)]
            self.sonda = random.choice(libres or lugares or [self.cueva.salida])
        reloj = "%d:%02d" % divmod(n, 60)
        titulo, frases = MISIONES_TEXTO[tipo]
        self.mision = {"tipo": tipo, "meta": n, "avance": 0,
                       "titulo": titulo.format(n=n, reloj=reloj),
                       "orden": random.choice(frases).format(n=n, reloj=reloj),
                       "premio": random.choice(list(PREMIOS))}
        self.t_foto = 0.0
        return True

    def _nodo_cerca(self):
        return min(self.cueva.navegable, key=lambda p: (p[0] * CELDA - self.x) ** 2
                   + (p[1] * CELDA - self.y) ** 2)

    def _decir(self, texto):
        """El general habla: voz del sistema o, si no hay, silabas de radio."""
        self.son.radio()
        con_voz = bool(self.voz and self.voz.hablar(texto))
        self.mensaje = [texto, self.t, 0, con_voz]

    def _letras_dichas(self):
        """Cuantas letras del mensaje ya aparecieron."""
        texto, t0, dichas, con_voz = self.mensaje
        n = max(0, min(len(texto), int((self.t - t0 - 0.35) * 32)))
        if not con_voz and n // 3 > dichas // 3 and texto[n - 1] != " ":
            self.son.habla()
        self.mensaje[2] = max(dichas, n)
        return n

    def _reunion(self, tipo=None):
        """El general da la primera mision antes de empezar el nivel."""
        if not self._asignar_mision(tipo, primera=True):
            self._ir("jugando")
            return
        self._ir("mision")
        self._decir(random.choice(SALUDOS) + " " + self.mision["orden"])

    def _contar(self, tipo, n=1):
        """Avisa que paso algo que puede servir para la mision."""
        m = self.mision
        if not m or m["tipo"] != tipo or self.estado != "jugando":
            return
        m["avance"] = min(m["meta"], m["avance"] + n)
        if m["avance"] >= m["meta"]:
            self._cumplir()
        else:
            self.son.avance()

    def _cumplir(self):
        m, self.mision = self.mision, None
        self.misiones_hechas.append(m["tipo"])
        self._premio(self.x, self.y - 30, PUNTOS_MISION, VERDE, "  MISIÓN")
        if m["premio"] == "torpedos":
            self.municion = min(TORPEDOS_MAX, self.municion + 2)
        elif m["premio"] == "oxigeno":
            self.ox = min(self.ox_total, self.ox + self.ox_total * 0.2)
        else:
            self.casco = min(100.0, self.casco + 30)
        self.son.mision_cumplida()
        self.datos.total["misiones"] = self.datos.total.get("misiones", 0) + 1
        if self.estado == "jugando":
            self._decir("%s Le envío %s." % (random.choice(FELICITACIONES), {
                "torpedos": "dos torpedos", "oxigeno": "oxígeno",
                "casco": "un equipo de reparación"}[m["premio"]]))
            self.mensaje[1] += 0.9       # deja sonar la fanfarria
            self.t_proxima = self.t + 9

    def _fallar(self):
        self.misiones_hechas.append(self.mision["tipo"])
        self.mision = None
        self.son.mision_fallida()
        self._decir(random.choice(REGANOS) + " Espere nuevas órdenes.")
        self.t_proxima = self.t + 9

    def _mover_mision(self, dt):
        self.seg_nivel += dt
        m = self.mision
        if self.mensaje and self.t - self.mensaje[1] > 3.2 + len(self.mensaje[0]) / 15:
            self.mensaje = None
        if self.sonda and math.hypot(self.sonda[0] - self.x, self.sonda[1] - self.y) < 28:
            self.sonda = None
            self._contar("rescate")
        if m and m["tipo"] == "foto":
            enfocado = False
            for z in self.rapes:
                dx, dy = z.x - self.x, z.y - self.y
                d = math.hypot(dx, dy)
                a = math.degrees(math.atan2(dx, -dy))
                if d < 270 and abs(dif_angulo(a, self.rumbo + self.foco)) < 20 and (
                        self.cueva.rayo(self.x, self.y, a, d, 8) >= d):
                    enfocado = True
            self.t_foto = self.t_foto + dt if enfocado else 0.0
            if self.t_foto > 1.2:
                self.son.camara()
                self.destello = self.t
                self._contar("foto")
        elif m and ((m["tipo"] == "sonar" and self.usos_sonar > m["meta"])
                    or (m["tipo"] == "tiempo" and self.seg_nivel > m["meta"])):
            self._fallar()
        if self.t_proxima and self.t > self.t_proxima:
            self.t_proxima = None
            siguiente = None
            if self.muestra:             # orden fijo para la demostracion
                orden = [t for t in ("leviatan", "foto", "rescate")
                         if t in self._tipos_posibles(False)]
                siguiente = orden[0] if orden else None
            if len(self.misiones_hechas) < MISIONES_POR_NIVEL and \
                    self._asignar_mision(siguiente):
                self._decir("Nueva orden. " + self.mision["orden"])
            elif MISIONES:
                self._decir("No tengo más órdenes. Termine y vuelva a casa, capitán.")

    def _avisos_de_carga(self):
        if not self.sonar_avisado and self.t - self.t_sonar >= RECARGA_SONAR:
            self.sonar_avisado = True
            self.son.sonar_listo()
        if not self.torpedo_avisado and self.t - self.t_torpedo >= 1.0:
            self.torpedo_avisado = True
            if self.municion:
                self.son.torpedo_listo()

    # ---------------- fauna ----------------
    def _danar(self, cuanto, motivo):
        self.casco -= cuanto * DIFICULTADES[self.dif][2]
        self.sacudida = 0.35
        if self.casco <= 0:
            self.motivo = motivo

    def _premio(self, x, y, puntos, color, extra=""):
        self.puntos += puntos
        self.flotantes.append([x, y, self.t, "+%d%s" % (puntos, extra), color])

    def _mover_fauna(self, dt):
        cu = self.cueva
        for m in self.medusas:
            m.mover(self.t)
            if self.t - self.t_toque > 2 and math.hypot(m.x - self.x, m.y - self.y) < 22:
                self.t_toque = self.t_descarga = self.t
                self.vel *= 0.3
                self._danar(3, "Te paralizó una medusa")
                self.son.descarga()

        for z in self.rapes:
            dx, dy = self.x - z.x, self.y - z.y
            d = math.hypot(dx, dy)
            hace = self.t - z.t_ataque
            if hace < 1.1:                       # embestida
                vx, vy = vec(z.rumbo)
                nx, ny = z.x + vx * 135 * dt, z.y + vy * 135 * dt
                if cu.densidad(nx + vx * 10, ny + vy * 10) < 0.4:
                    z.x, z.y = nx, ny
                if not z.mordio and d < 25:
                    z.mordio = True
                    self._danar(8, "Te mordió un rape abisal")
                    self.son.mordida()
            else:
                z.x += (z.cx - z.x) * min(1, 0.8 * dt)
                z.y += (z.cy - z.y) * min(1, 0.8 * dt)
                hacia = math.degrees(math.atan2(dx, -dy))
                if d < 150:
                    z.rumbo = hacia
                if d < 88 and hace > 5 and cu.rayo(z.x, z.y, hacia, d, 8) >= d:
                    z.t_ataque, z.mordio = self.t, False

        for p in list(self.perlas):
            if math.hypot(p[0] - self.x, p[1] - self.y) < 24:
                self.perlas.remove(p)
                self.combo = min(5, self.combo + 1) if self.t - self.t_combo < 7 else 1
                self.t_combo = self.t
                self._premio(*p, PUNTOS_PERLA * self.combo, (240, 246, 255),
                             "  x%d" % self.combo if self.combo > 1 else "")
                self.son.perla(self.combo)
                self._contar("perlas")
        if self.leviatan:
            self._mover_leviatan(dt)

    def _mover_leviatan(self, dt):
        lv, cu = self.leviatan, self.cueva
        dx, dy = self.x - lv.x, self.y - lv.y
        d = math.hypot(dx, dy)
        huye = self.t < lv.t_huida
        if not huye and lv.modo != "caza" and d < 230 and cu.rayo(
                lv.x, lv.y, math.degrees(math.atan2(dx, -dy)), d, 8) >= d:
            lv.modo, lv.t_caza, lv.t_ruta = "caza", self.t, -99.0
            self.son.rugido()
        if lv.modo == "caza":
            if huye or self.t - lv.t_caza > 11:
                self._espantar_leviatan(6)
            elif self.t - lv.t_ruta > 0.6:
                lv.ir_a(cu, self.x, self.y, self.t)
        vel = {"caza": 58, "alerta": 46}.get(lv.modo, 70 if huye else 32)
        # Muy cerca ataca en linea recta; si no, sigue los tuneles
        if lv.modo == "caza" and d < 60:
            lv.x += dx / max(d, 1) * vel * dt
            lv.y += dy / max(d, 1) * vel * dt
            lv.rumbo = math.degrees(math.atan2(dx, -dy))
        elif lv.mapa is None or lv.mover(cu, dt, vel):
            if lv.modo != "caza":
                lv.modo = "patrulla"
                i, j = random.choice(tuple(cu.navegable))
                lv.ir_a(cu, i * CELDA, j * CELDA, self.t)
        lv.arrastrar()
        if not huye and d < 27:
            self._danar(13, "Te atrapó el leviatán")
            self.son.mordida()
            self._espantar_leviatan(16)

    def _espantar_leviatan(self, segundos):
        """Se aleja hacia el punto mas distante de unos cuantos al azar."""
        lv, nodos = self.leviatan, tuple(self.cueva.navegable)
        lv.modo, lv.t_huida = "patrulla", self.t + segundos
        i, j = max((random.choice(nodos) for _ in range(12)), key=lambda p: math.hypot(
            p[0] * CELDA - self.x, p[1] * CELDA - self.y))
        lv.ir_a(self.cueva, i * CELDA, j * CELDA, self.t)

    def _explotar_fauna(self, x, y, radio):
        for m in list(self.medusas):
            if math.hypot(x - m.x, y - m.y) < radio:
                self.medusas.remove(m)
                self._premio(m.x, m.y, PUNTOS_MEDUSA, m.color)
                self._contar("medusas")
        for z in list(self.rapes):
            if math.hypot(x - z.x, y - z.y) < radio:
                self.rapes.remove(z)
                self._premio(z.x, z.y, PUNTOS_RAPE, AMBAR)
        lv = self.leviatan
        if lv and any(math.hypot(x - a, y - b) < radio * 0.8
                      for a, b in [(lv.x, lv.y)] + lv.cuerpo):
            lv.vida -= 1
            self._contar("leviatan")
            if lv.vida > 0:
                self._premio(lv.x, lv.y, 60, VIOLETA)
                self._espantar_leviatan(8)
                self.son.rugido()
            else:
                for k, (a, b) in enumerate(lv.cuerpo[::3]):
                    self.explosiones.append([a, b, self.t + 0.1 * k, 62])
                self._premio(lv.x, lv.y, PUNTOS_LEVIATAN, VIOLETA, "  LEVIATÁN")
                self.leviatan = None

    # ---------------- combate ----------------
    def _lanzar_torpedo(self):
        if self.municion <= 0 or self.t - self.t_torpedo < 1.0:
            self.son.sin_torpedos()
            return
        self.municion -= 1
        self.t_torpedo = self.t
        self.torpedo_avisado = False
        a = self.rumbo + self.foco
        dx, dy = vec(a)
        self.torpedos.append(Torpedo(self.x + dx * 14, self.y + dy * 14, a, True))
        self.son.torpedo()

    def _mover_torpedos(self, dt):
        for tp in list(self.torpedos):
            dx, dy = vec(tp.rumbo)
            golpe = False
            for _ in range(2):           # dos pasos: no atraviesa nada
                tp.x += dx * tp.vel * dt / 2
                tp.y += dy * tp.vel * dt / 2
                blancos = [(m, 17) for m in self.minas]
                if tp.propio:
                    blancos += [(e, 17) for e in self.enemigos]
                    blancos += [(z, 18) for z in self.medusas + self.rapes]
                else:
                    blancos.append((self, 15))
                lv = self.leviatan
                if lv and tp.propio and any(math.hypot(a - tp.x, b - tp.y) < 14
                                            for a, b in [(lv.x, lv.y)] + lv.cuerpo):
                    golpe = True
                    break
                if (self.cueva.densidad(tp.x, tp.y) > 0.5 or any(
                        math.hypot(b.x - tp.x, b.y - tp.y) < r for b, r in blancos)):
                    golpe = True
                    break
            tp.vida -= dt
            if golpe or tp.vida <= 0:
                self.torpedos.remove(tp)
                self._explotar(tp.x, tp.y, 52, "Te alcanzó tu propio torpedo"
                               if tp.propio else "Te alcanzó un torpedo enemigo",
                               0.4 if tp.propio else 1.0)
            elif random.random() < dt * 30:
                self.burbujas.append([tp.x - dx * 8, tp.y - dy * 8, self.t, 1])

    def _explotar(self, x, y, radio, motivo, fuerza=1.0):
        self.explosiones.append([x, y, self.t, radio])
        d = math.hypot(x - self.x, y - self.y)
        self.son.explosion(max(0.45, 1 - d / 700))
        if d < radio:
            self.casco -= 42 * DIFICULTADES[self.dif][2] * fuerza * (1 - 0.6 * d / radio)
            self.sacudida = 0.6
            self.motivo = motivo if self.casco <= 0 else ""
        for e in list(self.enemigos):
            if math.hypot(x - e.x, y - e.y) < radio * 0.8:
                self.enemigos.remove(e)
                self.hundidos += 1
                self.puntos += PUNTOS_ENEMIGO
                self.datos.total["hundidos"] += 1
                self._contar("enemigo")
                self.explosiones.append([e.x, e.y, self.t + 0.12, 75])
        self._explotar_fauna(x, y, radio)
        # Las minas cercanas estallan en cadena
        for m in list(self.minas):
            if m in self.minas and math.hypot(x - m.x, y - m.y) < radio:
                self.minas.remove(m)
                self._contar("minas")
                self._explotar(m.x, m.y, 80, "Te alcanzó la explosión de una mina")

    def _mover_enemigos(self, dt):
        cu = self.cueva
        for e in self.enemigos:
            dx, dy = self.x - e.x, self.y - e.y
            d = math.hypot(dx, dy)
            hacia = math.degrees(math.atan2(dx, -dy))
            vista = 240 if abs(self.vel) > 25 else 140     # lento = sigiloso
            if e.modo == "caza":
                vista = 290
            ve = d < vista and cu.rayo(e.x, e.y, hacia, d, 8) >= d
            if ve:
                if e.modo != "caza":
                    e.modo = "caza"
                    e.t_disparo = self.t + 1.8    # tiempo para reaccionar
                    self.son.contacto()
                e.t_visto = self.t
            elif e.modo == "caza" and self.t - e.t_visto > 7:
                e.modo, e.mapa = "patrulla", None

            if e.modo == "caza":
                if self.t - e.t_ruta > 0.8:
                    e.ir_a(cu, self.x, self.y, self.t)
                quieto = ve and d < 130
                e.mover(cu, dt, 0 if quieto else 48, hacia if ve else None)
                if ve and self.t > e.t_disparo and abs(dif_angulo(hacia, e.rumbo)) < 15:
                    e.t_disparo = self.t + 4.5
                    a = hacia + random.uniform(-7, 7)
                    vx, vy = vec(a)
                    self.torpedos.append(Torpedo(e.x + vx * 18, e.y + vy * 18, a, False))
                    self.son.torpedo_enemigo()
            elif e.mapa is None or e.mover(cu, dt, 42 if e.modo == "alerta" else 26):
                # Llego: elige otro punto de la cueva
                e.modo = "patrulla"
                i, j = random.choice(tuple(cu.navegable))
                e.ir_a(cu, i * CELDA, j * CELDA, self.t)

    def _girar(self, giro):
        f = FUNCIONES[self.funcion]
        if f == "RUMBO":
            self.timon = (self.timon + giro * 10) % 360
            self.son.timon(giro > 0)
        elif f == "MOTOR":
            self.motor = max(-2, min(5, self.motor + giro))
            self.son.motor(self.motor)
        elif f == "FOCO":
            self.foco = dif_angulo(self.foco + giro * 12, 0)
            self.son.foco_gira(giro > 0)
        else:
            self.alcance = max(0, min(len(ALCANCES_RADAR) - 1,
                                      self.alcance + giro))
            self.son.alcance(self.alcance)

    def _pilotar(self, dt, jx, jy):
        """La palanca manda mientras se mueve; suelta, queda el encoder."""
        if jx:
            # El timon nunca se adelanta mucho: al soltar deja de girar
            pedido = dif_angulo(self.timon, self.rumbo)
            if pedido * jx < 0:
                pedido = 0
            pedido = max(-14, min(14, pedido + jx * 150 * dt))
            self.timon = (self.rumbo + pedido) % 360
        self.giro_max = 80 * (abs(jx) if jx else 1)
        self.empuje = jy * (5 if jy > 0 else 2) if jy else self.motor

    def _disparar_sonar(self):
        if self.t - self.t_sonar < RECARGA_SONAR:
            self.son.sonar_no_listo()
            return
        self.t_sonar = self.t
        self.sonar_avisado = False
        self.usos_sonar += 1
        self.pulso = (self.x, self.y, self.t)
        lv = self.leviatan
        if lv and lv.modo != "caza" and self.t > lv.t_huida and math.hypot(
                lv.x - self.x, lv.y - self.y) < 700:
            lv.modo = "alerta"
            lv.ir_a(self.cueva, self.x, self.y, self.t)
            self.son.rugido()
        for e in self.enemigos:          # el sonar delata tu posicion
            if e.modo != "caza" and math.hypot(e.x - self.x, e.y - self.y) < 650:
                e.modo = "alerta"
                e.ir_a(self.cueva, self.x, self.y, self.t)
        d = self.cueva.rayo(self.x, self.y, self.rumbo, ALCANCE_SONAR)
        self.son.ping(0.05 + d / 700 if d < ALCANCE_SONAR else None)

    def _mover(self, dt):
        falta = dif_angulo(self.timon, self.rumbo)
        tope = self.giro_max * dt
        self.rumbo = (self.rumbo + max(-tope, min(tope, falta))) % 360
        self.vel += (self.empuje * 18 - self.vel) * min(1, 1.1 * dt)
        self.son.velocidad = abs(self.vel)
        dx, dy = vec(self.rumbo)
        self.x += dx * self.vel * dt
        self.y += dy * self.vel * dt

        # Choque: revisa el contorno y empuja hacia el agua
        ex = ey = 0.0
        for k in range(12):
            vx, vy = vec(k * 30)
            if self.cueva.densidad(self.x + vx * RADIO_SUB,
                                   self.y + vy * RADIO_SUB) > 0.5:
                ex -= vx
                ey -= vy
        n = math.hypot(ex, ey)
        if n > 0.01:
            ex, ey = ex / n, ey / n
            self.x += ex * 2.2
            self.y += ey * 2.2
            impacto = -(dx * ex + dy * ey) * self.vel
            if impacto > 8:
                self.vel *= -0.35
                if self.t - self.t_choque > 0.5:
                    self.t_choque = self.t
                    self.casco -= impacto * 0.28 * DIFICULTADES[self.dif][2]
                    self.sacudida = 0.35
                    self.son.choque()
        self.sacudida = max(0, self.sacudida - dt)

        # Aviso de proximidad, como sensor de estacionamiento
        if abs(self.vel) > 6:
            adelante = self.rumbo if self.vel > 0 else self.rumbo + 180
            d = self.cueva.rayo(self.x, self.y, adelante, 85, 6)
            if d < 85 and self.t - self.t_prox > 0.1 + d / 130:
                self.t_prox = self.t
                self.son.proximidad()

        if self.vel > 5 and random.random() < dt * self.vel / 7:
            self.burbujas.append([self.x - dx * 17 + random.uniform(-3, 3),
                                  self.y - dy * 17 + random.uniform(-3, 3),
                                  self.t, random.randint(1, 3)])
        self.burbujas = [b for b in self.burbujas if self.t - b[2] < 1.6]

    def _radar(self, dt):
        alcance = ALCANCES_RADAR[self.alcance]
        giro = 70000 / (alcance + 120) * dt    # mas alcance = barrido mas lento
        previo = self.barrido
        self.barrido = (self.barrido + giro) % 360
        a = previo - previo % 4 + 4
        while a <= previo + giro:
            d = self.cueva.rayo(self.x, self.y, a, alcance, 8)
            if d < alcance:
                dx, dy = vec(a)
                self.ecos.append((self.x + dx * d, self.y + dy * d, self.t, 0))
            a += 4
        amenazas = [(3, (e.x, e.y)) for e in self.enemigos]
        amenazas += [(4, (m.x, m.y)) for m in self.minas]
        if self.leviatan:
            amenazas += [(5, p) for p in self.leviatan.cuerpo[::5]]
        if self.sonda:
            amenazas.append((6, self.sonda))
        if self.t - self.t_descarga < 4:         # interferencia de la medusa
            amenazas = [(random.choice((0, 3, 4)), (
                self.x + random.uniform(-alcance, alcance),
                self.y + random.uniform(-alcance, alcance))) for _ in range(30)]
        for tipo, (ox, oy) in self._blancos() + amenazas:
            rx, ry = ox - self.x, oy - self.y
            ang = math.degrees(math.atan2(rx, -ry)) % 360
            if math.hypot(rx, ry) < alcance and (ang - previo) % 360 < giro:
                self.ecos.append((ox, oy, self.t, tipo))
        while self.ecos and self.t - self.ecos[0][2] > 5:
            self.ecos.popleft()

    def _blancos(self):
        lista = [(1, c) for c in self.capsulas]
        if not self.capsulas:
            lista.append((2, self.cueva.salida))
        return lista

    def _objetivos(self):
        for c in self.capsulas:
            if math.hypot(c[0] - self.x, c[1] - self.y) < 26:
                self.capsulas.remove(c)
                self.ox = min(self.ox_total, self.ox + self.ox_total * 0.12)
                self.municion = min(TORPEDOS_MAX, self.municion + 2)
                self.casco = min(100.0, self.casco + 15)
                self._premio(c[0], c[1], PUNTOS_CAPSULA, AMBAR)
                self.son.capsula()
                break
        sx, sy = self.cueva.salida
        if not self.capsulas and math.hypot(sx - self.x, sy - self.y) < 30:
            m = self.mision
            if m and m["tipo"] in MISIONES_AL_SALIR:
                if m["tipo"] != "casco" or self.casco >= m["meta"]:
                    self.estado = "saliendo"         # sin radio: ya termina
                    self._cumplir()
                    self.estado = "jugando"
            self._ganar()

    def _perder(self, motivo):
        if self.muestra:                 # en la demostracion no se pierde
            self.casco, self.ox = 100.0, self.ox_total
            return
        self.motivo = motivo
        self._callar()
        self._ir("perdiste")
        self.datos.partida = None        # la partida termino
        self.datos.guardar()
        self.casco = max(0, self.casco)
        self.ox = max(0, self.ox)
        self.son.derrota()

    def _ganar(self):
        if self.muestra:
            self.son.victoria()
            self._al_menu()
            return
        self.bono = int(PUNTOS_NIVEL * self.nivel + 200 * self.ox / self.ox_total
                        + 2 * self.casco)
        self.puntos += self.bono
        total = self.datos.total
        total["niveles"] += 1
        total["nivel_max"] = max(total["nivel_max"], self.nivel + 1)
        self._callar()
        self._ir("ganaste")
        # Queda guardado el comienzo del nivel siguiente
        self.datos.partida = {"nivel": self.nivel + 1, "puntos": self.puntos,
                              "dificultad": self.dif, "semilla": None}
        self.datos.guardar()
        self.son.victoria()

    # ---------------- guardar y cargar ----------------
    def guardar_partida(self):
        if self.muestra:
            return                       # la demostracion no toca lo guardado
        self.t_guardado = self.aviso_guardado = self.t
        self.datos.partida = {
            "nivel": self.nivel, "puntos": self.puntos, "dificultad": self.dif,
            "semilla": self.semilla, "x": self.x, "y": self.y,
            "rumbo": self.rumbo, "timon": self.timon, "motor": self.motor,
            "vel": self.vel, "foco": self.foco, "alcance": self.alcance,
            "funcion": self.funcion, "casco": self.casco, "ox": self.ox,
            "ox_total": self.ox_total, "municion": self.municion,
            "hundidos": self.hundidos, "capsulas": [list(c) for c in self.capsulas],
            "minas": [[m.x, m.y] for m in self.minas],
            "enemigos": [[e.x, e.y] for e in self.enemigos],
            "perlas": [list(p) for p in self.perlas],
            "medusas": [[m.cx, m.cy, list(m.color), m.fase] for m in self.medusas],
            "rapes": [[z.cx, z.cy] for z in self.rapes],
            "mision": self.mision, "misiones_hechas": self.misiones_hechas,
            "sonda": list(self.sonda) if self.sonda else None,
            "usos_sonar": self.usos_sonar, "seg_nivel": self.seg_nivel,
            "leviatan": [self.leviatan.x, self.leviatan.y, self.leviatan.vida]
                        if self.leviatan else None}
        self.datos.guardar()

    def demostracion(self):
        """Una cueva con todo cerca, para mostrar el juego en un minuto."""
        self.muestra = True
        self.nivel, self.puntos, self.dif = 4, 0, 0
        self.nueva_partida()
        cu = self.cueva
        self.municion = TORPEDOS_MAX
        a = (round(self.x / CELDA), round(self.y / CELDA))
        dist = cu._bfs(a, cu.navegable)
        self.minas = [m for m in self.minas if math.hypot(m.x - self.x, m.y - self.y) > 420]
        self.enemigos = self.enemigos[:1]
        usados = [(self.x, self.y)]

        def cerca(desde, hasta):
            opciones = sorted(p for p, d in dist.items() if desde <= d <= hasta)
            p = max(random.sample(opciones, min(40, len(opciones))), key=lambda q: min(
                math.hypot(q[0] * CELDA - u, q[1] * CELDA - w) for u, w in usados))
            usados.append((p[0] * CELDA, p[1] * CELDA))
            return usados[-1]
        for k, m in enumerate(self.medusas[:5]):
            m.cx, m.cy = cerca(3, 10)
        for k in range(8):
            self.perlas.append(cerca(2, 9))
        self.capsulas[0] = cerca(7, 10)
        self.rapes = [Rape(*cerca(7, 12))]
        self.leviatan = Leviatan(*cerca(16, 22))
        self.son.inmersion()
        self._reunion("perlas")
        if self.mision:
            self.mision["meta"] = 3
            self.mision["titulo"] = "Recoge 3 perlas"
            self.mision["orden"] = "Es su primera inmersión. Traiga 3 perlas y vuelva con vida."
            self._decir("Bienvenido a bordo, capitán. " + self.mision["orden"])

    def cargar_partida(self):
        self.muestra = False
        p = self.datos.partida
        try:
            self.nivel = max(1, int(p["nivel"]))
            self.puntos = int(p["puntos"])
            self.dif = max(0, min(len(DIFICULTADES) - 1, int(p["dificultad"])))
            self.nueva_partida(p["semilla"])
            if p["semilla"] is not None:
                x, y = float(p["x"]), float(p["y"])
                if self.cueva.densidad(x, y) > 0.5:
                    raise ValueError("posicion dentro de la roca")
                self.x, self.y = x, y
                for k in ("rumbo", "timon", "vel", "casco", "ox", "ox_total"):
                    setattr(self, k, float(p[k]))
                self.motor = max(-2, min(5, int(p["motor"])))
                self.foco = int(p["foco"])
                self.alcance = max(0, min(len(ALCANCES_RADAR) - 1, int(p["alcance"])))
                self.funcion = int(p["funcion"]) % len(FUNCIONES)
                self.municion = max(0, min(TORPEDOS_MAX, int(p["municion"])))
                self.hundidos = int(p["hundidos"])
                self.capsulas = [(float(a), float(b)) for a, b in p["capsulas"]]
                self.minas = [Mina(float(a), float(b)) for a, b in p["minas"]]
                self.enemigos = [Enemigo(float(a), float(b)) for a, b in p["enemigos"]]
                if "medusas" in p:       # las partidas antiguas no tienen fauna
                    self.perlas = [(float(a), float(b)) for a, b in p["perlas"]]
                    self.medusas = [Medusa(float(a), float(b), tuple(c), float(f))
                                    for a, b, c, f in p["medusas"]]
                    self.rapes = [Rape(float(a), float(b)) for a, b in p["rapes"]]
                    lv = p["leviatan"]
                    self.leviatan = Leviatan(float(lv[0]), float(lv[1]),
                                             int(lv[2])) if lv else None
                m = p.get("mision")
                if m:
                    self.mision = {"tipo": str(m["tipo"]), "meta": int(m["meta"]),
                                   "avance": int(m["avance"]), "titulo": str(m["titulo"]),
                                   "orden": str(m["orden"]), "premio": str(m["premio"])}
                    if m["tipo"] not in MISIONES_TEXTO or m["premio"] not in PREMIOS:
                        raise ValueError("mision desconocida")
                self.misiones_hechas = [str(q) for q in p.get("misiones_hechas", [])]
                sonda = p.get("sonda")
                self.sonda = (float(sonda[0]), float(sonda[1])) if sonda else None
                self.usos_sonar = int(p.get("usos_sonar", 0))
                self.seg_nivel = float(p.get("seg_nivel", 0))
                if not self.mision:
                    self.t_proxima = self.t + 6
        except Exception as e:
            print("[Datos] no se pudo cargar la partida: %s: %s" % (type(e).__name__, e))
            self.datos.partida = None
            self.datos.error = "La partida guardada no se pudo cargar"
            self.datos.guardar()
            self._al_menu()
            return
        self.t_guardado = self.t
        self.son.inmersion()
        if self.datos.partida.get("semilla") is None:
            self._reunion()              # empieza un nivel nuevo
            return
        self._ir("jugando")
        if self.mision:
            self._decir("Bienvenido de vuelta, capitán. " + self.mision["orden"])

    def partida_nueva(self):
        self.muestra = False
        self.nivel, self.puntos = 1, 0
        self.dif = self.datos.ajustes["dificultad"]
        self.datos.total["partidas"] += 1
        self.nueva_partida()
        self.son.inmersion()
        self._reunion()
        self.guardar_partida()

    # ---------------- menus ----------------
    def _callar(self):
        self.mensaje = None
        if self.voz:
            self.voz.callar()

    def _ir(self, estado):
        self.estado = estado
        self.t_estado = self.t
        self.sel = 0
        self.editando = False

    def _al_menu(self):
        self._callar()
        self.muestra = False
        self._iniciar_demo()
        self._ir("menu")

    def _iniciar_demo(self):
        """Detras del menu, un submarino recorre la cueva solo."""
        self.piloto = Enemigo(self.x, self.y)
        self.piloto.rumbo = self.rumbo
        self.enemigos, self.torpedos, self.explosiones = [], [], []
        self.foco, self.vel, self.pulso, self.sacudida = 0, 26.0, None, 0
        self.leviatan, self.flotantes, self.t_descarga = None, [], -99.0
        self.mision = self.sonda = None
        self.ecos.clear()
        self.t_sonar = self.t

    def _mover_demo(self, dt):
        p = self.piloto
        if p.mapa is None or p.mover(self.cueva, dt, 26):
            i, j = random.choice(tuple(self.cueva.navegable))
            p.ir_a(self.cueva, i * CELDA, j * CELDA, self.t)
        self.x, self.y, self.rumbo = p.x, p.y, p.rumbo % 360
        self.timon = self.rumbo
        if self.t - self.t_sonar > 6:
            self.t_sonar = self.t
            self.pulso = (self.x, self.y, self.t)
        for m in self.medusas:
            m.mover(self.t)
        self._radar(dt)
        self.burbujas = [b for b in self.burbujas if self.t - b[2] < 1.6]

    def _opciones(self):
        """Lista de (texto, valor, accion) de la pantalla actual."""
        d, a = self.datos, self.datos.ajustes
        if self.estado == "menu":
            lista = []
            if d.partida:
                lista.append(("Continuar", "Nivel %s" % d.partida.get("nivel", "?"),
                              self.cargar_partida))
            lista += [("Partida nueva", "", self._pedir_nueva),
                      ("Demostración", "", self.demostracion),
                      ("Récords", "", lambda: self._ir("records")),
                      ("Ajustes", "", lambda: self._ir("ajustes")),
                      ("Cómo jugar", "", lambda: self._ir("ayuda")),
                      ("Salir", "", self._salir)]
            return lista
        if self.estado == "pausa" and self.muestra:
            return [("Seguir jugando", "", self._seguir),
                    ("Salir al menú", "", self._al_menu)]
        if self.estado == "pausa":
            return [("Seguir jugando", "", self._seguir),
                    ("Guardar y salir al menú", "", self._guardar_y_menu),
                    ("Abandonar partida", "", lambda: self._preguntar(
                        "Perderás el avance de esta partida", self._abandonar))]
        if self.estado == "ajustes":
            return [("Volumen", "%d / 10" % a["volumen"], "volumen"),
                    ("Dificultad", DIFICULTADES[a["dificultad"]][0], "dificultad"),
                    ("Pantalla completa", "SÍ" if self.completa else "NO", "completa"),
                    ("Sonido por parlante", "SÍ" if a["parlante"] else "NO", "parlante"),
                    ("Voz del general", ("SÍ" if a["voz"] else "NO") if (
                        self.voz and self.voz.disponible) else "SIN VOZ", "voz"),
                    ("Borrar todos los datos", "", lambda: self._preguntar(
                        "Se borrarán récords, partida y ajustes", self._borrar)),
                    ("Volver", "", lambda: self._volver())]
        if self.estado == "confirmar":
            return [("No, volver", "", lambda: self._volver()),
                    ("Sí, continuar", "", self.confirma[1])]
        return []

    def _preguntar(self, texto, accion):
        self.confirma = (texto, accion, self.estado)
        self._ir("confirmar")

    def _seguir(self):
        self.son.pausa(False)
        self._ir("jugando")

    def _pedir_nueva(self):
        if self.datos.partida:
            self._preguntar("Se reemplazará la partida guardada", self.partida_nueva)
        else:
            self.partida_nueva()

    def _guardar_y_menu(self):
        self.guardar_partida()
        self._al_menu()

    def _abandonar(self):
        self.datos.partida = None
        self._fin_partida()

    def _borrar(self):
        d = self.datos
        limpio = Datos()
        d.ajustes, d.partida = limpio.ajustes, None
        d.records, d.total = [], limpio.total
        self.completa = d.ajustes["completa"]
        self.son.volumen, self.son.usar_parlante = 1.0, True
        if self.voz:
            self.voz.activa, self.voz.volumen = True, 1.0
        d.guardar()
        self._ir("menu")

    def _salir(self):
        self.salir = True

    def _volver(self):
        if self.estado == "confirmar":
            self._ir(self.confirma[2])
        elif self.estado == "pausa":
            self._seguir()
        elif self.estado in ("records", "ajustes", "ayuda"):
            self._ir("menu")
        elif self.estado == "menu":
            self.sel = len(self._opciones()) - 1      # marca Salir

    def _fin_partida(self):
        """Despues de perder: pide iniciales si el puntaje entra a la tabla."""
        self.datos.guardar()
        if self.datos.es_record(self.puntos):
            self.letras = [LETRAS.index(c) for c in self.datos.ajustes["iniciales"]]
            self.pos_letra = 0
            self._ir("iniciales")
        else:
            self._al_menu()

    def _menus(self, dt, giro, aceptar, volver, sonar, palanca, flechas):
        # La palanca avanza de a un paso, y repite si se mantiene
        jx, jy = palanca
        px = py = 0
        if max(abs(jx), abs(jy)) < 0.3:
            self.joy_suelto = True
        elif max(abs(jx), abs(jy)) > 0.55 and (
                self.joy_suelto or self.t - self.t_joy > 0.28):
            self.joy_suelto, self.t_joy = False, self.t
            if abs(jx) > abs(jy):
                px = 1 if jx > 0 else -1
            else:
                py = -1 if jy > 0 else 1
        lado = px + flechas[0]
        abajo = giro + py + flechas[1]

        if self.estado == "inicio":
            if self.t - self.t_estado < 0.1 and not self.sonidos_listos:
                self.sonidos_listos = True
                self.son.ping(0.5)
            if aceptar or sonar:
                self.son.seleccion()
                self._ir("menu")
            elif volver:
                self.salir = True
            return
        if self.estado in ("menu", "records", "ajustes", "ayuda", "confirmar") and not (
                self.estado == "confirmar" and self.confirma[2] == "pausa"):
            self._mover_demo(dt)

        if self.estado == "mision":
            if not self.mensaje:
                self._ir("jugando")
            elif aceptar or volver:
                if self._letras_dichas() < len(self.mensaje[0]):
                    self.mensaje[1] = -999.0     # muestra el texto completo
                    self.mensaje[2] = len(self.mensaje[0])
                else:
                    self.son.seleccion()
                    self._callar()
                    self.t_nivel = self.t
                    self._ir("jugando")
            return
        if self.estado == "ganaste":
            if aceptar and self.t - self.t_estado > 0.8:
                self.nivel += 1
                self.nueva_partida()
                self.son.inmersion()
                self._reunion()
                self.guardar_partida()
            elif volver:
                self._al_menu()
            return
        if self.estado == "perdiste":
            if aceptar and self.t - self.t_estado > 0.8:
                self.son.seleccion()
                self._fin_partida()
            return
        if self.estado == "iniciales":
            self._escribir_iniciales(abajo, lado, aceptar, volver)
            return
        if self.estado in ("records", "ayuda"):
            if aceptar or volver:
                self.nuevo_record = None
                self.son.seleccion()
                self._ir("menu")
            return

        opciones = self._opciones()
        self.sel = min(self.sel, len(opciones) - 1)
        accion = opciones[self.sel][2]
        if self.editando:
            if abajo or lado:
                self._cambiar_ajuste(accion, abajo + lado)
            if aceptar or volver:
                self.editando = False
                self.son.seleccion()
            return
        if abajo:
            self.sel = (self.sel + abajo) % len(opciones)
            self.son.clic(abajo > 0)
        elif lado and isinstance(accion, str):
            self._cambiar_ajuste(accion, lado)
        elif volver:
            self.son.volver()
            self._volver()
        elif aceptar:
            self.son.seleccion()
            if accion in ("completa", "parlante", "voz"):
                self._cambiar_ajuste(accion, 1)
            elif isinstance(accion, str):
                self.editando = True
            else:
                accion()

    def _cambiar_ajuste(self, clave, paso):
        a = self.datos.ajustes
        if clave == "volumen":
            a["volumen"] = max(0, min(10, a["volumen"] + paso))
            self.son.volumen = a["volumen"] / 10
            if self.voz:
                self.voz.volumen = self.son.volumen
        elif clave == "dificultad":
            a["dificultad"] = max(0, min(len(DIFICULTADES) - 1, a["dificultad"] + paso))
        elif clave in ("parlante", "voz"):
            a[clave] = not a[clave]
            if clave == "parlante":
                self.son.usar_parlante = a[clave]
            elif self.voz:
                self.voz.activa = a[clave]
                if a[clave] and not self.voz.hablar("Aquí el general Quiroga."):
                    self.son.habla()
            self.son.valor(1 if a[clave] else 0)
        else:
            self.completa = a["completa"] = not self.completa
            self.son.valor(1 if self.completa else 0)
        if clave in ("volumen", "dificultad"):
            self.son.valor(a[clave] / (10 if clave == "volumen" else 2))
        self.datos.guardar()

    def _escribir_iniciales(self, abajo, lado, aceptar, volver):
        if abajo:
            i = self.pos_letra
            self.letras[i] = (self.letras[i] + abajo) % len(LETRAS)
            self.son.clic(abajo > 0)
        if lado or volver:
            self.pos_letra = max(0, min(2, self.pos_letra + (lado or -1)))
            self.son.clic()
        if aceptar:
            self.son.letra()
            if self.pos_letra < 2:
                self.pos_letra += 1
                return
            nombre = "".join(LETRAS[i] for i in self.letras)
            self.nuevo_record = self.datos.agregar_record(
                nombre, self.puntos, self.nivel, self.dif)
            self.datos.guardar()
            self._iniciar_demo()
            self.son.record()
            self._ir("records")

    # ---------------- dibujo ----------------
    def dibujar(self, distancia=None):
        if self.estado == "inicio":
            self._dibujar_inicio()
            return
        self._dibujar_vista()
        self.pantalla.blit(self.vista, (0, 0))
        en_partida = self.estado in ("jugando", "mision", "pausa", "ganaste", "perdiste",
                                     "iniciales") or (
            self.estado == "confirmar" and self.confirma[2] == "pausa")
        if en_partida:
            self._dibujar_panel(distancia)
        else:
            self._dibujar_panel_menu()
        if self.estado == "jugando":
            self._texto(self.f_media, "%d PTS" % self.puntos, TENUE, 14, 12)
            if self.t - self.aviso_guardado < 1.6:
                self._texto(self.f_chica, "GUARDADO", TENUE, 14, 34)
            if self.t - self.destello < 0.25:
                flash = pygame.Surface((VISTA_W, ALTO))
                flash.fill((255, 255, 255))
                flash.set_alpha(int(220 * (1 - (self.t - self.destello) / 0.25)))
                self.pantalla.blit(flash, (0, 0))
            self._dibujar_mision()
        elif self.estado == "mision":
            self._dibujar_reunion()
        else:
            self._dibujar_mensaje()

    def _parrafo(self, fuente, texto, ancho):
        """Corta el texto en lineas que caben en el ancho."""
        lineas, linea = [], ""
        for palabra in texto.split():
            prueba = (linea + " " + palabra).strip()
            if fuente.size(prueba)[0] > ancho and linea:
                lineas.append(linea)
                linea = palabra
            else:
                linea = prueba
        return lineas + [linea]

    def _dibujar_mision(self):
        """Objetivo abajo y, encima, la radio del general cuando habla."""
        s, y = self.pantalla, ALTO - 40
        m = self.mision
        if m:
            detalle = ""
            if m["tipo"] in ("perlas", "minas", "medusas"):
                detalle = "%d / %d" % (m["avance"], m["meta"])
            elif m["tipo"] == "sonar":
                detalle = "%d / %d" % (self.usos_sonar, m["meta"])
            elif m["tipo"] == "tiempo":
                detalle = "%d:%02d" % divmod(max(0, int(m["meta"] - self.seg_nivel)), 60)
            elif m["tipo"] == "foto" and self.t_foto:
                detalle = "enfocando..."
            elif m["tipo"] == "casco":
                detalle = "%d%%" % math.ceil(self.casco)
            fondo = pygame.Surface((VISTA_W, 40), pygame.SRCALPHA)
            fondo.fill((4, 10, 14, 190))
            s.blit(fondo, (0, y))
            self._texto(self.f_chica, "MISIÓN", AMBAR, 14, y + 13)
            self._texto(self.f_media, m["titulo"], TEXTO, 74, y + 11)
            self._texto(self.f_media, detalle, AMBAR, VISTA_W - 16, y + 11, "der")
        if self.mensaje:
            n = self._letras_dichas()
            lineas = self._parrafo(self.f_media, self.mensaje[0], VISTA_W - 170)
            alto = 46 + 21 * len(lineas)
            y -= max(92, alto) + 8
            caja = pygame.Surface((VISTA_W - 24, max(92, alto)), pygame.SRCALPHA)
            caja.fill((10, 20, 26, 225))
            s.blit(caja, (12, y))
            pygame.draw.rect(s, VERDE, (12, y, VISTA_W - 24, max(92, alto)), 1)
            self._dibujar_general(62, y + 50, 0.62, n < len(self.mensaje[0]))
            self._texto(self.f_chica, GENERAL, VERDE, 116, y + 12)
            for linea in lineas:
                self._texto(self.f_media, linea[:max(0, n)], TEXTO, 116, y + 34)
                n -= len(linea) + 1
                y += 21

    def _dibujar_reunion(self):
        """Pantalla completa del general con la orden del nivel."""
        s, m, b = self.pantalla, self.mision, self.cueva.bioma
        velo = pygame.Surface((VISTA_W, ALTO), pygame.SRCALPHA)
        velo.fill((2, 8, 11, 225))
        s.blit(velo, (0, 0))
        titulo = "DEMOSTRACIÓN" if self.muestra else "NIVEL %d" % self.nivel
        self._texto(self.f_chica, "%s  |  %s" % (titulo, b["nombre"]), b["brillo"], 40, 34)
        self._texto(self.f_bioma, "ORDEN DEL GENERAL", TEXTO, 40, 54)
        pygame.draw.rect(s, (12, 26, 30), (40, 122, 216, 236))
        for k in range(0, 236, 6):               # lineas de pantalla antigua
            pygame.draw.line(s, (16, 36, 40), (40, 122 + k), (256, 122 + k))
        n = self._letras_dichas() if self.mensaje else 0
        texto = self.mensaje[0] if self.mensaje else ""
        self._dibujar_general(148, 254, 1.5, n < len(texto))
        pygame.draw.rect(s, VERDE, (40, 122, 216, 236), 2)
        self._texto(self.f_chica, GENERAL, VERDE, 148, 368, "centro")
        y = 130
        for linea in self._parrafo(self.f_dato, texto, VISTA_W - 330):
            self._texto(self.f_dato, linea[:max(0, n)], TEXTO, 286, y)
            n -= len(linea) + 1
            y += 31
        if m:
            pygame.draw.rect(s, (66, 47, 16), (40, 412, VISTA_W - 80, 84), border_radius=6)
            pygame.draw.rect(s, AMBAR, (40, 412, VISTA_W - 80, 84), 2, border_radius=6)
            self._texto(self.f_chica, "MISIÓN", AMBAR, 60, 424)
            self._texto(self.f_dato, m["titulo"], TEXTO, 60, 442)
            self._texto(self.f_chica, "Premio: %d puntos y %s" % (
                PUNTOS_MISION, PREMIOS[m["premio"]]), TENUE, 60, 474)
        listo = self.mensaje and self.mensaje[2] >= len(texto)
        self._texto(self.f_media, "Pulsa para zarpar" if listo else "Pulsa para adelantar",
                    AMBAR if listo else TENUE, VISTA_W // 2, 530, "centro")

    def _dibujar_general(self, x, y, e, habla):
        """Retrato del general; mueve la boca y parpadea."""
        s = self.pantalla

        def p(a, b):
            return x + a * e, y + b * e

        def poli(color, *puntos):
            pygame.draw.polygon(s, color, [p(a, b) for a, b in puntos])
        piel, sombra, uniforme = (214, 160, 124), (184, 130, 98), (38, 62, 84)
        poli(uniforme, (-66, 68), (-52, 44), (-18, 34), (18, 34), (52, 44), (66, 68))
        poli((226, 228, 222), (-13, 34), (13, 34), (0, 56))
        poli((28, 34, 40), (-4, 40), (4, 40), (6, 62), (0, 68), (-6, 62))
        for lado in (-1, 1):                     # charreteras y medallas
            poli(AMBAR, (34 * lado, 40), (58 * lado, 47), (60 * lado, 54), (32 * lado, 46))
        for k, color in enumerate((ROJO, AMBAR, CIAN)):
            pygame.draw.rect(s, color, (*p(22 + 9 * k, 56), 7 * e, 6 * e))
        poli(sombra, (-14, 20), (14, 20), (16, 38), (-16, 38))
        poli(piel, (-30, -22), (30, -22), (30, 6), (20, 28), (8, 34), (-8, 34), (-20, 28), (-30, 6))
        for lado in (-1, 1):
            poli(sombra, (30 * lado, -8), (37 * lado, -10), (36 * lado, 6), (29 * lado, 8))
            poli((232, 232, 226), (30 * lado, -20), (24 * lado, -20), (26 * lado, 2), (31 * lado, 0))
            poli((226, 226, 220), (5 * lado, -13), (22 * lado, -16), (23 * lado, -11), (6 * lado, -8))
        cerrado = self.t % 3.7 < 0.13
        for lado in (-1, 1):
            if cerrado:
                pygame.draw.line(s, sombra, p(8 * lado, -3), p(19 * lado, -3), max(1, int(2 * e)))
            else:
                pygame.draw.circle(s, (250, 250, 246), p(13.5 * lado, -3), 5.2 * e)
                pygame.draw.circle(s, (40, 70, 96), p(13 * lado, -3), 2.8 * e)
        poli(sombra, (-4, 0), (4, 0), (7, 11), (-7, 11))
        abre = 7 * abs(math.sin(self.t * 13)) if habla else 1
        poli((88, 34, 34), (-10, 20), (10, 20), (7, 21 + abre), (-7, 21 + abre))
        poli((236, 236, 230), (-22, 19), (-15, 11), (0, 14), (15, 11), (22, 19), (10, 20), (0, 18), (-10, 20))
        poli((24, 42, 60), (-42, -38), (-34, -62), (34, -62), (42, -38), (34, -27), (-34, -27))
        poli((232, 234, 230), (-40, -60), (-26, -74), (26, -74), (40, -60), (36, -50), (-36, -50))
        poli((14, 20, 28), (-34, -29), (34, -29), (28, -19), (-28, -19))
        poli(AMBAR, (-34, -33), (34, -33), (34, -30), (-34, -30))
        poli(AMBAR, (0, -55), (4, -46), (12, -46), (6, -41), (8, -35), (0, -39), (-8, -35),
             (-6, -41), (-12, -46), (-4, -46))

    def _dibujar_inicio(self):
        """Una onda de sonar recorre la pantalla y enciende el titulo."""
        s = self.pantalla
        s.fill((3, 10, 18))
        t = self.t - self.t_estado
        ox, oy = 512, 372 + math.sin(self.t * 1.3) * 6
        ciclo = t % 4.5
        for k in range(3):
            radio = (ciclo - k * 0.22) * 330
            if 30 < radio < 900:
                pygame.draw.circle(s, mezcla(CIAN, (1 - radio / 900) * (0.8 - k * 0.25)),
                                   (ox, int(oy)), int(radio), 3 - k)
        for i in range(34):              # burbujas
            x = (i * 197 + math.sin(self.t + i) * 8) % ANCHO
            y = ALTO - (self.t * (14 + i % 5 * 7) + i * 83) % (ALTO + 20)
            pygame.draw.circle(s, (20, 58, 76), (int(x), int(y)), 1 + i % 4, 1)
        for lado in (0, 1):              # siluetas de la cueva
            base = [(0, 0), (0, 70), (130, 96), (260, 52), (430, 74), (610, 34),
                    (790, 66), (930, 40), (1024, 84), (1024, 0)]
            if lado:
                base = [(x, ALTO - y * 0.8) for x, y in base]
            pygame.draw.polygon(s, (14, 24, 33), base)
            pygame.draw.lines(s, (44, 66, 80), False, base[1:-1], 2)

        # Cada letra se enciende cuando la onda la alcanza
        ancho = self.f_enorme.size("ABISMO")[0] + 5 * 14
        x = 512 - ancho / 2
        for letra in "ABISMO":
            w = self.f_enorme.size(letra)[0]
            d = math.hypot(x + w / 2 - ox, 190 - oy)
            llega = d / 330
            fondo = 0.0 if t < llega else 0.55
            brillo = max(fondo, 1 - (ciclo - llega) / 2.6 if ciclo > llega else 0)
            self._texto(self.f_enorme, letra, mezcla(TEXTO, max(0.07, brillo)), x, 126)
            x += w + 14
        # Submarino grande
        def p(a, b):
            return ox + a * 3.4, oy + b * 3.4
        pygame.draw.polygon(s, (146, 112, 36), [p(-14, -2), p(-21, -9), p(-24, -9),
                                                p(-20, 0), p(-24, 9), p(-21, 9), p(-14, 2)])
        giro = 8 * math.sin(self.t * 9)
        pygame.draw.line(s, TEXTO, p(-23, -giro), p(-23, giro), 4)
        pygame.draw.rect(s, (146, 112, 36), (*p(-4, -12), 34, 24), border_radius=5)
        pygame.draw.lines(s, (146, 112, 36), False, [p(2, -10), p(2, -17), p(6, -17)], 6)
        pygame.draw.ellipse(s, (206, 168, 58), (*p(-20, -7), 136, 48))
        pygame.draw.ellipse(s, (255, 220, 120), (*p(-20, -7), 136, 48), 2)
        for a in (-9, 0, 9):
            pygame.draw.circle(s, (20, 50, 70), p(a, 0), 8)
            pygame.draw.circle(s, CIAN, p(a, 0), 8, 2)
        self._texto(self.f_media, "EXPLORA A OSCURAS", TENUE, 512, 262, "centro")
        if t > 1 and (t * 1.4) % 1 < 0.7:
            self._texto(self.f_dato, "Pulsa un botón o acerca la mano", AMBAR,
                        512, 474, "centro")
        self._texto(self.f_chica, CREDITO, TENUE, 512, 516, "centro")
        for i in range(0, len(self.avisos), 4):
            self._texto(self.f_chica, "  |  ".join(self.avisos[i:i + 4]), TENUE,
                        512, 562 + i // 4 * 17, "centro")

    def _dibujar_panel_menu(self):
        """En los menus el panel muestra el radar y lo guardado."""
        s, x0, d = self.pantalla, VISTA_W, self.datos
        self._dibujar_panel(None, solo_radar=True)
        t = d.total
        horas, minutos = divmod(int(t["segundos"]) // 60, 60)
        mejor = d.records[0] if d.records else None
        self._texto(self.f_chica, "MEJOR PUNTAJE", TENUE, x0 + 20, 300)
        self._texto(self.f_dato, "%s  %d" % (mejor["nombre"], mejor["puntos"])
                    if mejor else "Sin récords aún", AMBAR if mejor else TENUE, x0 + 20, 318)
        pygame.draw.line(s, LINEA, (x0 + 20, 362), (ANCHO - 20, 362))
        filas = [("Partidas jugadas", t["partidas"]), ("Cuevas superadas", t["niveles"]),
                 ("Nivel más alto", t["nivel_max"]), ("Misiones cumplidas", t.get("misiones", 0)),
                 ("Tiempo jugado", "%d h %02d min" % (horas, minutos))]
        for i, (nombre, valor) in enumerate(filas):
            y = 380 + i * 34
            self._texto(self.f_chica, nombre, TENUE, x0 + 20, y)
            self._texto(self.f_media, str(valor), TEXTO, ANCHO - 20, y - 2, "der")

    def _dibujar_vista(self):
        v, luz = self.vista, self.luz
        s = self.sacudida * 18
        cx = int(self.x - VISTA_W / 2 + random.uniform(-s, s))
        cy = int(self.y - VISTA_H / 2 + random.uniform(-s, s))
        px, py = self.x - cx, self.y - cy

        v.fill(self.cueva.bioma["roca"])
        v.blit(self.cueva.imagen, (-cx, -cy))
        for bx, by, t0, r in self.burbujas:
            pygame.draw.circle(v, (150, 205, 214),
                               (int(bx - cx), int(by - cy)), r, 1)
        for c in self.capsulas:
            p = int(c[0] - cx), int(c[1] - cy)
            pygame.draw.circle(v, (90, 60, 20), p, 11)
            pygame.draw.circle(v, AMBAR, p, 9)
            pygame.draw.circle(v, (255, 236, 190), (p[0] - 3, p[1] - 3), 3)
        salida = int(self.cueva.salida[0] - cx), int(self.cueva.salida[1] - cy)
        activa = not self.capsulas
        pygame.draw.circle(v, VERDE if activa else (80, 96, 90), salida, 18, 4)
        pygame.draw.circle(v, VERDE if activa else (80, 96, 90), salida, 6)

        for m in self.minas:
            self._dibujar_mina(v, int(m.x - cx), int(m.y - cy))
        for e in self.enemigos:
            self._dibujar_enemigo(v, e.x - cx, e.y - cy, e.rumbo)

        if self.leviatan:
            self._dibujar_leviatan(v, cx, cy)
        for z in self.rapes:
            self._dibujar_rape(v, z.x - cx, z.y - cy, z.rumbo, self.t - z.t_ataque < 1.1)

        # --- mapa de luz: todo negro salvo foco, sonar y baliza ---
        luz.fill((0, 0, 0))
        edad = None
        if self.pulso:
            edad = self.t - self.pulso[2]
            radio = min(ALCANCE_SONAR, edad * 420)
            k = max(0, 1 - edad / DURACION_SONAR)
            p = (self.pulso[0] - cx) / 4, (self.pulso[1] - cy) / 4
            pygame.draw.circle(luz, mezcla(self.cueva.bioma["sonar"], k ** 0.7), p, radio / 4)
            if edad > DURACION_SONAR:
                self.pulso = None
        self.luz_foco.fill((0, 0, 0))
        self._dibujar_foco(self.luz_foco, px, py)
        luz.blit(self.luz_foco, (0, 0), special_flags=pygame.BLEND_RGB_ADD)
        if activa:
            latido = 0.6 + 0.4 * math.sin(self.t * 4)
            pygame.draw.circle(luz, mezcla((90, 210, 130), latido),
                               (salida[0] / 4, salida[1] / 4), 9)
        # La fauna brilla con luz propia
        self.luz_foco.fill((0, 0, 0))
        for m in self.medusas:
            x, y = m.x - cx, m.y - cy
            if -60 < x < VISTA_W + 60 and -60 < y < VISTA_H + 60:
                k = 0.26 + 0.1 * math.sin(self.t * 2 + m.fase)
                for f in (11, 7, 4):
                    pygame.draw.circle(self.luz_foco, mezcla(m.color, k * (14 - f) / 10),
                                       (x / 4, y / 4), f)
        for z in self.rapes:
            vx, vy = vec(z.rumbo)
            for f in (6, 3):
                pygame.draw.circle(self.luz_foco, mezcla(AMBAR, 0.18 if f == 6 else 0.5),
                                   ((z.x + vx * 24 - cx) / 4, (z.y + vy * 24 - cy) / 4), f)
        luz.blit(self.luz_foco, (0, 0), special_flags=pygame.BLEND_RGB_ADD)
        # Torpedos y explosiones se suman a las demas luces
        self.explosiones = [e for e in self.explosiones if self.t - e[2] < 0.9]
        if self.torpedos or self.explosiones:
            extra = self.luz_foco
            extra.fill((0, 0, 0))
            for ex, ey, t0, radio_ex in self.explosiones:
                k = 1 - max(0, self.t - t0) / 0.9
                for f in (1.0, 0.8, 0.6, 0.4):
                    pygame.draw.circle(extra, mezcla((255, 200, 140), k * (1.15 - f)),
                                       ((ex - cx) / 4, (ey - cy) / 4),
                                       radio_ex * 2.2 * f / 4)
            for tp in self.torpedos:
                pygame.draw.circle(extra, (120, 112, 90) if tp.propio else (130, 60, 50),
                                   ((tp.x - cx) / 4, (tp.y - cy) / 4), 6)
            luz.blit(extra, (0, 0), special_flags=pygame.BLEND_RGB_ADD)
        pygame.transform.smoothscale(luz, (VISTA_W, VISTA_H), self.luz_grande)
        v.blit(self.luz_grande, (0, 0), special_flags=pygame.BLEND_RGB_MULT)

        if self.pulso:
            self._dibujar_sonar(v, cx, cy, edad, radio)
        self._dibujar_vida(v, cx, cy)
        for tp in self.torpedos:
            x, y = tp.x - cx, tp.y - cy
            dx, dy = vec(tp.rumbo)
            pygame.draw.line(v, TEXTO if tp.propio else ROJO, (x - dx * 7, y - dy * 7),
                             (x + dx * 5, y + dy * 5), 4)
        for e in self.enemigos:          # su luz roja te avisa que te caza
            if e.modo == "caza" and int(self.t * 6) % 2:
                pygame.draw.circle(v, ROJO, (int(e.x - cx), int(e.y - cy)), 4)
        for ex, ey, t0, radio_ex in self.explosiones:
            k = (self.t - t0) / 0.9
            if k < 0:
                continue
            p = int(ex - cx), int(ey - cy)
            if k < 0.5:
                pygame.draw.circle(v, mezcla((255, 150, 60), 1 - k), p,
                                   int(radio_ex * (0.35 + k)))
                pygame.draw.circle(v, mezcla((255, 236, 180), 1 - k), p,
                                   int(radio_ex * 0.55 * (1 - 1.6 * k)) + 1)
            if k < 0.7:
                pygame.draw.circle(v, mezcla((255, 196, 130), 1 - k), p,
                                   int(radio_ex * (0.4 + 0.9 * k)), 2)
        self._dibujar_submarino(v, px, py)
        if self.estado == "jugando" and any(e.modo == "caza" for e in self.enemigos):
            img = self.f_media.render("ENEMIGO TE DETECTÓ", True, ROJO)
            v.blit(img, (VISTA_W // 2 - img.get_width() // 2, 16))
        if self.estado == "jugando":
            avisos = []
            if self.leviatan and self.leviatan.modo == "caza":
                avisos.append(("¡EL LEVIATÁN TE SIGUE!", VIOLETA))
            if self.t - self.t_descarga < 4:
                avisos.append(("DESCARGA: RADAR CON INTERFERENCIA", (255, 110, 200)))
            for i, (texto, color) in enumerate(avisos):
                img = self.f_media.render(texto, True, color)
                v.blit(img, (VISTA_W // 2 - img.get_width() // 2, 40 + 24 * i))
            hace = self.t - self.t_nivel
            if hace < 3.5:                       # presentacion del bioma
                k = min(1, hace * 2, (3.5 - hace) * 1.4)
                bioma = self.cueva.bioma
                titulo = "DEMOSTRACIÓN" if self.muestra else "NIVEL %d" % self.nivel
                for texto, fuente, color, y in (
                        (titulo, self.f_media, TEXTO, 118),
                        (bioma["nombre"], self.f_bioma, bioma["brillo"], 142)):
                    img = fuente.render(texto, True, color)
                    img.set_alpha(int(255 * max(0, k)))
                    v.blit(img, (VISTA_W // 2 - img.get_width() // 2, y))

    def _dibujar_vida(self, v, cx, cy):
        """Lo que brilla por si mismo: se ve aunque este todo oscuro."""
        brillo = self.cueva.bioma["brillo"]
        # Plancton: lo encienden el submarino y la onda del sonar
        radio = min(ALCANCE_SONAR, (self.t - self.pulso[2]) * 420) if self.pulso else 0
        mueve = abs(self.vel) > 6
        for i, (x, y, r) in enumerate(self.plancton):
            sx, sy = x - cx, y - cy
            if not (0 < sx < VISTA_W and 0 < sy < VISTA_H):
                continue
            if mueve and math.hypot(x - self.x, y - self.y) < 78:
                self.encendido[i] = self.t
            elif radio and abs(math.hypot(x - self.pulso[0], y - self.pulso[1]) - radio) < 14:
                self.encendido[i] = self.t
            t0 = self.encendido.get(i)
            if t0 is not None:
                k = 1 - (self.t - t0) / 3.2
                if k <= 0:
                    del self.encendido[i]
                else:
                    pygame.draw.circle(v, mezcla(brillo, k), (int(sx), int(sy)), r)
        for x, y in self.perlas:
            p = int(x - cx), int(y - cy)
            k = 0.8 + 0.2 * math.sin(self.t * 3 + x)
            pygame.draw.circle(v, mezcla((190, 220, 255), 0.6 * k), p, 8, 1)
            pygame.draw.circle(v, mezcla((240, 246, 255), k), p, 4)
        for m in self.medusas:
            x, y = m.x - cx, m.y - cy
            if not (-40 < x < VISTA_W + 40 and -50 < y < VISTA_H + 40):
                continue
            late = math.sin(self.t * 2.6 + m.fase)
            a, h = 13 + 2.5 * late, 11 - 2 * late
            for t in range(5):                   # tentaculos
                x0 = x + (t - 2) * a * 0.42
                puntos = [(x0 + 3.5 * math.sin(self.t * 3 + m.fase + q * 0.9 + t), y + q * 5)
                          for q in range(6)]
                pygame.draw.lines(v, mezcla(m.color, 0.55), False, puntos, 1)
            cupula = [(x - a * math.cos(math.pi * q / 8), y - h * math.sin(math.pi * q / 8))
                      for q in range(9)]
            pygame.draw.polygon(v, mezcla(m.color, 0.62), cupula)
            pygame.draw.lines(v, m.color, False, cupula, 2)
            pygame.draw.circle(v, (255, 255, 255), (int(x), int(y - h * 0.45)), 2)
        for z in self.rapes:                     # solo se ve el senuelo
            vx, vy = vec(z.rumbo)
            p = int(z.x + vx * 24 - cx), int(z.y + vy * 24 - cy)
            pygame.draw.circle(v, AMBAR, p, 5)
            pygame.draw.circle(v, (255, 236, 190), p, 2)
        if self.sonda:                           # sonda con luz intermitente
            x, y = int(self.sonda[0] - cx), int(self.sonda[1] - cy)
            pygame.draw.line(v, TENUE, (x, y - 10), (x, y - 21), 2)
            pygame.draw.ellipse(v, (70, 96, 112), (x - 14, y - 9, 28, 20))
            pygame.draw.ellipse(v, CIAN, (x - 14, y - 9, 28, 20), 2)
            pygame.draw.circle(v, (210, 244, 250), (x, y + 1), 4)
            if self.t % 0.9 < 0.45:
                pygame.draw.circle(v, ROJO, (x, y - 22), 4)
                pygame.draw.circle(v, CIAN, (x, y), 20, 1)
        lv = self.leviatan
        if lv:                                   # lunares luminosos
            for i, (x, y) in enumerate(lv.cuerpo[::2]):
                k = 0.45 + 0.4 * math.sin(self.t * 5 - i)
                pygame.draw.circle(v, mezcla(VIOLETA, k), (int(x - cx), int(y - cy)), 3)
            vx, vy = vec(lv.rumbo)
            color = ROJO if lv.modo == "caza" else (255, 226, 120)
            for lado in (-5, 5):
                pygame.draw.circle(v, color, (int(lv.x - cx + vx * 7 - vy * lado),
                                              int(lv.y - cy + vy * 7 + vx * lado)), 3)
        self.flotantes = [q for q in self.flotantes if self.t - q[2] < 1.5]
        for x, y, t0, texto, color in self.flotantes:
            k = 1 - (self.t - t0) / 1.5
            img = self.f_media.render(texto, True, color)
            img.set_alpha(int(255 * k))
            v.blit(img, (x - cx - img.get_width() // 2, y - cy - 26 - 34 * (1 - k)))

    def _dibujar_leviatan(self, v, cx, cy):
        lv = self.leviatan
        n = len(lv.cuerpo)
        for i in range(n - 1, -1, -1):
            x, y = lv.cuerpo[i][0] - cx, lv.cuerpo[i][1] - cy
            r = int(13 * (1 - i / n) ** 0.6) + 3
            px, py = (lv.cuerpo[i - 1] if i else (lv.x, lv.y))
            d = math.hypot(px - lv.cuerpo[i][0], py - lv.cuerpo[i][1]) or 1
            nx, ny = -(py - lv.cuerpo[i][1]) / d, (px - lv.cuerpo[i][0]) / d
            if i % 2 == 0:                       # aletas
                for lado in (-1, 1):
                    pygame.draw.line(v, (150, 84, 190), (x, y),
                                     (x + nx * lado * (r + 8), y + ny * lado * (r + 8)), 4)
            pygame.draw.circle(v, (96, 52, 132), (int(x), int(y)), r)
            pygame.draw.circle(v, (168, 104, 214), (int(x), int(y)), r, 2)
        dx, dy = vec(lv.rumbo)
        x, y = lv.x - cx, lv.y - cy

        def p(adelante, lado):
            return x + dx * adelante - dy * lado, y + dy * adelante + dx * lado
        abre = 5 + 4 * math.sin(self.t * 8) if lv.modo == "caza" else 3
        for q in (-1, 1):                        # mandibulas
            pygame.draw.polygon(v, (120, 66, 162), [p(-10, 13 * q), p(6, 14 * q),
                                                    p(25, abre * q), p(4, 1 * q)])
            for k in range(3):
                pygame.draw.polygon(v, (244, 240, 230), [
                    p(9 + k * 5, (9 - k * 2) * q), p(13 + k * 5, (8 - k * 2) * q),
                    p(11 + k * 5, (3 - k) * q)])

    @staticmethod
    def _dibujar_rape(v, x, y, rumbo, ataca):
        dx, dy = vec(rumbo)

        def p(adelante, lado):
            return x + dx * adelante - dy * lado, y + dy * adelante + dx * lado
        pygame.draw.polygon(v, (110, 72, 58), [p(-13, 0), p(-25, 10), p(-21, 0), p(-25, -10)])
        pygame.draw.circle(v, (134, 88, 68), (int(x), int(y)), 15)
        pygame.draw.circle(v, (196, 136, 98), (int(x), int(y)), 15, 2)
        boca = 11 if ataca else 6
        pygame.draw.polygon(v, (46, 18, 20), [p(3, 0), p(16, boca), p(16, -boca)])
        for k in (-1, 1):
            for q in (0.35, 0.75):
                pygame.draw.polygon(v, (246, 242, 226), [
                    p(6 + 9 * q, boca * q * k + k), p(11 + 7 * q, boca * q * k + k),
                    p(9 + 8 * q, boca * q * k - 4 * k)])
            pygame.draw.circle(v, (244, 240, 220), (int(p(4, 9 * k)[0]), int(p(4, 9 * k)[1])), 3)
        pygame.draw.lines(v, (196, 136, 98), False, [p(2, 0), p(15, 5), p(24, 0)], 2)

    @staticmethod
    def _dibujar_mina(v, x, y):
        for k in range(8):
            d = vec(k * 45 + 22)
            pygame.draw.line(v, (176, 82, 70), (x, y), (x + d[0] * 15, y + d[1] * 15), 3)
        pygame.draw.circle(v, (96, 50, 48), (x, y), 11)
        pygame.draw.circle(v, (206, 104, 86), (x, y), 11, 2)
        pygame.draw.circle(v, (255, 120, 96), (x, y), 3)

    @staticmethod
    def _dibujar_enemigo(v, x, y, rumbo):
        dx, dy = vec(rumbo)

        def p(adelante, lado):
            return x + dx * adelante - dy * lado, y + dy * adelante + dx * lado
        pygame.draw.polygon(v, (122, 40, 40), [p(-12, 9), p(-12, -9), p(-19, -11), p(-19, 11)])
        forma = [p(22, 0), p(16, 5), p(-10, 7), p(-20, 2), p(-20, -2), p(-10, -7), p(16, -5)]
        pygame.draw.polygon(v, (190, 66, 60), forma)
        pygame.draw.polygon(v, (255, 140, 120), forma, 1)
        pygame.draw.circle(v, (90, 26, 28), (int(x), int(y)), 4)

    def _dibujar_foco(self, luz, px, py):
        centro = self.rumbo + self.foco
        largo, medio = 310, 25
        rayos = []
        for k in range(41):
            a = centro - medio + k * medio / 20
            # +16 para que la luz alcance a tocar la cara de la pared
            rayos.append((vec(a), self.cueva.rayo(self.x, self.y, a, largo) + 16))
        # Resplandor minimo alrededor del submarino
        qx, qy = px / 4, py / 4
        for r, b in ((13, 16), (9, 34), (6, 56)):
            pygame.draw.circle(luz, (b, b, b), (qx, qy), r)
        capas = 26
        for c in range(capas):
            r = largo * (1 - c / capas) + 16
            b = 14 + 241 * ((c + 1) / capas) ** 1.25
            puntos = [(qx, qy)] + [(qx + d[0] * min(q, r) / 4,
                                    qy + d[1] * min(q, r) / 4) for d, q in rayos]
            pygame.draw.polygon(luz, (int(b), int(b * .96), int(b * .80)), puntos)

    def _dibujar_sonar(self, v, cx, cy, edad, radio):
        ox, oy = self.pulso[0], self.pulso[1]
        for x1, y1, x2, y2, xm, ym in self.cueva.bordes:
            sx, sy = xm - cx, ym - cy
            if not (-20 < sx < VISTA_W + 20 and -20 < sy < VISTA_H + 20):
                continue
            d = math.hypot(xm - ox, ym - oy)
            if d > radio:
                continue
            # Cada pared brilla cuando la onda la toca y luego se apaga
            k = 1 - (edad - d / 420) / (DURACION_SONAR - ALCANCE_SONAR / 420)
            k *= 1 - 0.5 * d / ALCANCE_SONAR
            if k > 0.12:
                pygame.draw.line(v, mezcla(self.cueva.bioma["brillo"], k), (x1 - cx, y1 - cy),
                                 (x2 - cx, y2 - cy), 3)
        if radio < ALCANCE_SONAR:
            p = int(ox - cx), int(oy - cy)
            k = 1 - radio / ALCANCE_SONAR
            pygame.draw.circle(v, mezcla(self.cueva.bioma["brillo"], 0.35 + 0.6 * k), p, int(radio), 2)
            if radio > 22:
                pygame.draw.circle(v, mezcla(self.cueva.bioma["brillo"], 0.45 + 0.3 * k), p, int(radio) - 14, 1)

    def _dibujar_submarino(self, v, px, py):
        dx, dy = vec(self.rumbo)
        lx, ly = -dy, dx

        def p(adelante, lado):
            return (px + dx * adelante + lx * lado, py + dy * adelante + ly * lado)
        casco = [p(17, 0), p(14, 4), p(8, 6), p(-8, 6), p(-15, 2),
                 p(-15, -2), p(-8, -6), p(8, -6), p(14, -4)]
        pygame.draw.polygon(v, (92, 84, 44), [p(-9, 5), p(-15, 10), p(-17, 10), p(-15, 2)])
        pygame.draw.polygon(v, (92, 84, 44), [p(-9, -5), p(-15, -10), p(-17, -10), p(-15, -2)])
        pygame.draw.polygon(v, (206, 168, 58), casco)
        pygame.draw.polygon(v, (255, 220, 120), casco, 1)
        pygame.draw.circle(v, (74, 64, 34), p(2, 0), 4)
        # La torreta del foco muestra hacia donde apunta la luz
        fx, fy = vec(self.rumbo + self.foco)
        a = p(2, 0)
        pygame.draw.line(v, (255, 250, 225), a, (a[0] + fx * 9, a[1] + fy * 9), 3)
        ancho = 5 * math.sin(self.t * (4 + abs(self.vel) / 2))
        if abs(self.vel) > 2:
            pygame.draw.line(v, TEXTO, p(-18, -ancho), p(-18, ancho), 2)

    def _texto(self, fuente, texto, color, x, y, ancla="izq"):
        img = fuente.render(texto, True, color)
        if ancla == "der":
            x -= img.get_width()
        elif ancla == "centro":
            x -= img.get_width() // 2
        self.pantalla.blit(img, (x, y))

    def _dibujar_panel(self, distancia, solo_radar=False):
        s = self.pantalla
        x0 = VISTA_W
        pygame.draw.rect(s, FONDO_PANEL, (x0, 0, PANEL, ALTO))
        pygame.draw.line(s, LINEA, (x0, 0), (x0, ALTO), 2)

        # ---- radar ----
        cx, cy, R = x0 + PANEL // 2, 144, 122
        alcance = ALCANCES_RADAR[self.alcance]
        pygame.draw.circle(s, PLACA, (cx, cy), R + 12)
        pygame.draw.circle(s, LINEA, (cx, cy), R + 12, 2)
        pygame.draw.circle(s, (5, 22, 15), (cx, cy), R)
        for i in range(26):      # estela del barrido
            a0, a1 = self.barrido - i * 2, self.barrido - i * 2 - 2.6
            v0, v1 = vec(a0), vec(a1)
            pygame.draw.polygon(s, (5, 22 + int(52 * (1 - i / 26)), 15 + int(22 * (1 - i / 26))),
                                [(cx, cy), (cx + v0[0] * R, cy + v0[1] * R),
                                 (cx + v1[0] * R, cy + v1[1] * R)])
        for f in (1 / 3, 2 / 3, 1):
            pygame.draw.circle(s, (26, 82, 54), (cx, cy), int(R * f), 1)
        pygame.draw.line(s, (20, 62, 42), (cx - R, cy), (cx + R, cy))
        pygame.draw.line(s, (20, 62, 42), (cx, cy - R), (cx, cy + R))
        for ex, ey, t0, tipo in self.ecos:
            rx, ry = (ex - self.x) / alcance * R, (ey - self.y) / alcance * R
            if rx * rx + ry * ry > (R - 2) ** 2:
                continue
            k = 1 - (self.t - t0) / 5
            color = (VERDE, AMBAR, CIAN, ROJO, ROJO, VIOLETA, CIAN)[tipo]
            pygame.draw.circle(s, mezcla(color, 0.2 + 0.8 * k),
                               (int(cx + rx), int(cy + ry)), (2, 5, 5, 6, 3, 6, 6)[tipo])
        for i in range(0, 360, 30):
            d = vec(i)
            pygame.draw.line(s, TENUE, (cx + d[0] * (R + 3), cy + d[1] * (R + 3)),
                             (cx + d[0] * (R + 8), cy + d[1] * (R + 8)), 1)
        # Marca en el aro: direccion al objetivo mas cercano
        if solo_radar:
            self._triangulo(cx, cy, self.rumbo, -6, 9, 5, TEXTO)
            return
        blancos = self._blancos()
        tipo, (ox, oy) = min(blancos, key=lambda b: math.hypot(
            b[1][0] - self.x, b[1][1] - self.y))
        ang = math.degrees(math.atan2(ox - self.x, -(oy - self.y)))
        self._triangulo(cx, cy, ang, R + 1, R + 13, 7, AMBAR if tipo == 1 else VERDE)
        d = vec(self.timon)          # rumbo pedido
        pygame.draw.line(s, (170, 120, 46), (cx, cy), (cx + d[0] * 30, cy + d[1] * 30), 1)
        self._triangulo(cx, cy, self.rumbo, -6, 9, 5, TEXTO)
        self._texto(self.f_chica, "N", TENUE, x0 + 12, 12)
        pygame.draw.polygon(s, TENUE, [(x0 + 16, 4), (x0 + 12, 11), (x0 + 20, 11)])
        self._texto(self.f_chica, "NIVEL %d" % self.nivel, TENUE, ANCHO - 10, 8, "der")

        # ---- funciones del encoder ----
        lado = "PROA" if self.foco == 0 else "%d° %s" % (
            abs(self.foco), "EST" if self.foco > 0 else "BAB")
        valores = ["%03d°" % (round(self.timon) % 360),
                   "ALTO" if abs(self.empuje) < 0.05 else
                   ("%+d" if self.empuje == int(self.empuje) else "%+.1f") % self.empuje,
                   lado, "%d m" % alcance]
        for i, (nombre, valor) in enumerate(zip(FUNCIONES, valores)):
            bx, by = x0 + 12 + (i % 2) * 140, 292 + (i // 2) * 62
            sel = i == self.funcion
            pygame.draw.rect(s, (66, 47, 16) if sel else PLACA, (bx, by, 134, 56),
                             border_radius=4)
            pygame.draw.rect(s, AMBAR if sel else LINEA, (bx, by, 134, 56),
                             2 if sel else 1, border_radius=4)
            self._texto(self.f_chica, nombre, AMBAR if sel else TENUE, bx + 10, by + 7)
            self._texto(self.f_dato, valor, TEXTO, bx + 10, by + 24)

        # ---- barras ----
        ox = self.ox / self.ox_total
        parpadeo = int(self.t * 4) % 2 == 0
        self._barra(426, "OXÍGENO", "%d:%02d" % divmod(int(math.ceil(self.ox)), 60), ox,
                    CIAN if ox > 0.2 else (ROJO if parpadeo else (120, 40, 32)))
        c = self.casco / 100
        self._barra(466, "CASCO", "%d%%" % math.ceil(self.casco), c,
                    VERDE if c > 0.5 else AMBAR if c > 0.25 else ROJO)
        carga = min(1, (self.t - self.t_sonar) / RECARGA_SONAR)
        self._barra(506, "SONAR" if distancia is None else
                    "SONAR   mano %d cm" % (distancia * 100), "LISTO" if carga >= 1 else "CARGANDO", carga,
                    AMBAR if carga >= 1 else (130, 94, 40))

        # ---- capsulas ----
        if self.capsulas:
            self._texto(self.f_chica, "CÁPSULAS", TENUE, x0 + 14, 548)
        else:
            self._texto(self.f_media, "IR A LA SALIDA", VERDE, x0 + 14, 546)
        tomadas = CAPSULAS - len(self.capsulas)
        for i in range(CAPSULAS):
            p = (x0 + 22 + i * 22, 576)
            pygame.draw.circle(s, AMBAR if i < tomadas else LINEA, p, 8,
                               0 if i < tomadas else 2)

        # ---- torpedos ----
        self._texto(self.f_chica, "TORPEDOS", TENUE, ANCHO - 14, 548, "der")
        for i in range(TORPEDOS_MAX):
            caja = (ANCHO - 14 - (TORPEDOS_MAX - i) * 15 + 5, 567, 9, 18)
            pygame.draw.rect(s, TEXTO if i < self.municion else LINEA, caja,
                             0 if i < self.municion else 1,
                             border_top_left_radius=5, border_top_right_radius=5)

    def _triangulo(self, cx, cy, ang, r0, r1, medio, color):
        d = vec(ang)
        q = (-d[1], d[0])
        pygame.draw.polygon(self.pantalla, color, [
            (cx + d[0] * r1, cy + d[1] * r1),
            (cx + d[0] * r0 + q[0] * medio, cy + d[1] * r0 + q[1] * medio),
            (cx + d[0] * r0 - q[0] * medio, cy + d[1] * r0 - q[1] * medio)])

    def _barra(self, y, nombre, valor, k, color):
        x = VISTA_W + 14
        w = PANEL - 28
        self._texto(self.f_chica, nombre, TENUE, x, y)
        self._texto(self.f_chica, valor, TEXTO, x + w, y, "der")
        pygame.draw.rect(self.pantalla, PLACA, (x, y + 18, w, 10))
        pygame.draw.rect(self.pantalla, color, (x, y + 18, int(w * max(0, min(1, k))), 10))

    def _dibujar_mensaje(self):
        velo = pygame.Surface((VISTA_W, ALTO), pygame.SRCALPHA)
        velo.fill((2, 8, 11, 165 if self.estado == "menu" else 222))
        self.pantalla.blit(velo, (0, 0))
        m, e = VISTA_W // 2, self.estado
        ayuda = "Gira para elegir, pulsa para aceptar, mantén para volver"
        if e == "menu":
            self._texto(self.f_titulo, "ABISMO", TEXTO, m, 44, "centro")
            self._lista_opciones(142)
        elif e == "pausa":
            self._texto(self.f_titulo, "PAUSA", TEXTO, m, 96, "centro")
            self._texto(self.f_media, "Nivel %d  |  %d puntos  |  %s" % (
                self.nivel, self.puntos, DIFICULTADES[self.dif][0]), TENUE, m, 176, "centro")
            self._lista_opciones(240)
        elif e == "ajustes":
            self._texto(self.f_titulo, "AJUSTES", TEXTO, m, 44, "centro")
            self._lista_opciones(142)
            if self.editando:
                ayuda = "Gira para cambiar el valor y pulsa para confirmar"
            elif self.sel == 4 and not (self.voz and self.voz.disponible):
                ayuda = "No hay una voz en español instalada: el general hablará por radio"
            elif self.sel == 1:
                ayuda = "La dificultad se aplica desde la próxima partida nueva"
        elif e == "confirmar":
            self._texto(self.f_dato, "¿CONTINUAR?", AMBAR, m, 150, "centro")
            self._texto(self.f_media, self.confirma[0], TEXTO, m, 192, "centro")
            self._lista_opciones(260)
        elif e == "records":
            self._dibujar_records(m)
            ayuda = "Pulsa para volver"
        elif e == "ayuda":
            self._dibujar_ayuda(m)
            ayuda = "Pulsa para volver"
        elif e == "iniciales":
            self._texto(self.f_titulo, "RÉCORD", AMBAR, m, 84, "centro")
            self._texto(self.f_media, "%d puntos en el nivel %d. Escribe tus iniciales" % (
                self.puntos, self.nivel), TEXTO, m, 170, "centro")
            for i, n in enumerate(self.letras):
                x = m + (i - 1) * 112
                activa = i == self.pos_letra
                pygame.draw.rect(self.pantalla, (66, 47, 16) if activa else PLACA,
                                 (x - 46, 246, 92, 108), border_radius=8)
                pygame.draw.rect(self.pantalla, AMBAR if activa else LINEA,
                                 (x - 46, 246, 92, 108), 3 if activa else 1, border_radius=8)
                self._texto(self.f_titulo, LETRAS[n], TEXTO, x, 264, "centro")
                if activa:
                    self._triangulo(x, 226, 0, -4, 10, 9, AMBAR)
                    self._triangulo(x, 374, 180, -4, 10, 9, AMBAR)
            ayuda = "Gira para cambiar la letra y pulsa para pasar a la siguiente"
        else:
            gano = e == "ganaste"
            self._texto(self.f_titulo, "A SALVO" if gano else "HUNDIDO",
                        VERDE if gano else ROJO, m, 100, "centro")
            if gano:
                lineas = ["Oxígeno restante: %d%%" % (100 * self.ox / self.ox_total),
                          "Casco: %d%%" % math.ceil(self.casco),
                          "Enemigos hundidos: %d" % self.hundidos,
                          "Bono del nivel: +%d" % self.bono]
                final = "Pulsa para bajar al nivel %d" % (self.nivel + 1)
                ayuda = "Mantén pulsado para ir al menú. El avance ya está guardado"
            else:
                lineas = [self.motivo, "Llegaste al nivel %d" % self.nivel,
                          "Cápsulas: %d de %d" % (CAPSULAS - len(self.capsulas), CAPSULAS)]
                final, ayuda = "Pulsa para continuar", ""
            for i, linea in enumerate(lineas):
                self._texto(self.f_media, linea, TEXTO, m, 190 + i * 28, "centro")
            self._texto(self.f_titulo, "%d" % self.puntos, AMBAR, m, 318, "centro")
            self._texto(self.f_chica, "PUNTOS", TENUE, m, 388, "centro")
            self._texto(self.f_dato, final, AMBAR, m, 440, "centro")
        self._texto(self.f_chica, ayuda, TENUE, m, ALTO - 42, "centro")
        if self.datos.error:
            self._texto(self.f_chica, self.datos.error, ROJO, m, ALTO - 22, "centro")

    def _lista_opciones(self, y):
        ancho, x = 440, VISTA_W // 2 - 220
        for i, (texto, valor, accion) in enumerate(self._opciones()):
            sel = i == self.sel
            caja = (x, y, ancho, 48)
            if sel:
                pygame.draw.rect(self.pantalla, (66, 47, 16), caja, border_radius=5)
                pygame.draw.rect(self.pantalla, AMBAR, caja, 2, border_radius=5)
            self._texto(self.f_dato, texto, TEXTO if sel else TENUE, x + 18, y + 11)
            if valor:
                if sel and self.editando:
                    w = self.f_media.size(valor)[0]
                    self._triangulo(x + ancho - w - 38, y + 24, 270, -4, 8, 7, AMBAR)
                    self._triangulo(x + ancho - 14, y + 24, 90, -4, 8, 7, AMBAR)
                self._texto(self.f_media, valor, AMBAR if sel else TENUE,
                            x + ancho - 26, y + 15, "der")
            y += 56

    def _dibujar_records(self, m):
        self._texto(self.f_titulo, "RÉCORDS", TEXTO, m, 62, "centro")
        columnas = [(96, "izq"), (150, "izq"), (330, "der"), (410, "der"),
                    (436, "izq"), (VISTA_W - 70, "der")]
        for (x, ancla), titulo in zip(columnas, ("", "", "PUNTOS", "NIVEL",
                                                 "DIFICULTAD", "FECHA")):
            self._texto(self.f_chica, titulo, TENUE, x, 156, ancla)
        for i in range(MAX_RECORDS):
            y = 182 + i * 42
            r = self.datos.records[i] if i < len(self.datos.records) else None
            if r is None:
                if i == 0:
                    self._texto(self.f_media, "Aún no hay récords. Juega una partida.",
                                TENUE, m, 260, "centro")
                break
            if i == self.nuevo_record:
                pygame.draw.rect(self.pantalla, (66, 47, 16),
                                 (74, y - 8, VISTA_W - 126, 36), border_radius=5)
            color = AMBAR if i in (0, self.nuevo_record) else TEXTO
            datos = (str(i + 1), r["nombre"], str(r["puntos"]), str(r["nivel"]),
                     r["dificultad"], r["fecha"])
            for (x, ancla), texto in zip(columnas, datos):
                self._texto(self.f_media, texto, color, x, y, ancla)

    def _dibujar_ayuda(self, m):
        self._texto(self.f_titulo, "CÓMO JUGAR", TEXTO, m, 40, "centro")
        self._texto(self.f_media, "Junta %d cápsulas y llega a la baliza verde" % CAPSULAS,
                    AMBAR, m, 116, "centro")
        filas = [("", "CON LA PLACA", "TECLADO"),
                 ("Pilotar", "Palanca", "W A S D"),
                 ("Lanzar torpedo", "Pulsar palanca", "T"),
                 ("Foco al frente", "Mantener palanca", "F"),
                 ("Ajustar función", "Girar encoder", "Flechas"),
                 ("Cambiar función", "Pulsar encoder", "Enter"),
                 ("Detener motor", "Mantener encoder", "X"),
                 ("Pausa", "Mantener 2 segundos", "Esc"),
                 ("Sonar", "Acercar la mano", "Espacio")]
        for i, fila in enumerate(filas):
            y = 158 + i * 33
            for x, texto, color in zip((92, 300, 548), fila, (TENUE, TEXTO, TEXTO)):
                self._texto(self.f_media if i else self.f_chica, texto,
                            color if i else TENUE, x, y)
        self._texto(self.f_media, "El sonar ilumina, pero despierta al leviatán",
                    CIAN, m, 474, "centro")


# =====================================================================
def main():
    pygame.display.init()
    pygame.font.init()
    datos = Datos(Datos.ruta_normal())
    completa = datos.ajustes["completa"]
    modo = pygame.SCALED | (pygame.FULLSCREEN if completa else 0)
    pantalla = pygame.display.set_mode((ANCHO, ALTO), modo)
    pygame.display.set_caption("ABISMO")
    pantalla.fill((3, 10, 18))
    letra = pygame.font.Font(None, 30).render("Preparando el submarino...", True, TENUE)
    pantalla.blit(letra, (ANCHO // 2 - letra.get_width() // 2, ALTO // 2))
    pygame.display.flip()
    sonidos = Sonidos()
    sonidos.abrir_parlante()
    voz = Voz()
    voz.activa = datos.ajustes["voz"]
    voz.volumen = datos.ajustes["volumen"] / 10
    controles = Controles(sonidos)
    juego = None
    try:
        juego = Juego(pantalla, sonidos, datos)
        juego.avisos = controles.avisos
        juego.voz = voz
        if controles.palanca:
            juego.hay_palanca = True
        reloj = pygame.time.Clock()
        pygame.key.set_repeat(250, 60)
        apretadas = set()
        activo = True
        while activo and not juego.salir:
            dt = min(reloj.tick(FPS) / 1000, 0.05)
            giro, corto, largo, sonar = controles.leer()
            jx, jy, fuego, centrar = controles.leer_palanca()
            pausa, jugando = controles.pausa, juego.estado == "jugando"
            fx = fy = 0
            for e in pygame.event.get():
                if e.type == pygame.QUIT:
                    activo = False
                elif e.type == pygame.KEYUP:
                    apretadas.discard(e.key)
                elif e.type == pygame.KEYDOWN:
                    repetida = e.key in apretadas   # tecla mantenida
                    apretadas.add(e.key)
                    if e.key == pygame.K_ESCAPE:
                        if not repetida and jugando:
                            pausa = True
                        elif not repetida:
                            largo = True
                    elif e.key in (pygame.K_LEFT, pygame.K_RIGHT):
                        paso = 1 if e.key == pygame.K_RIGHT else -1
                        if jugando:
                            giro += paso
                        else:
                            fx += paso
                    elif e.key in (pygame.K_UP, pygame.K_DOWN):
                        fy += 1 if e.key == pygame.K_DOWN else -1
                    elif e.key in (pygame.K_RETURN, pygame.K_KP_ENTER) and not repetida:
                        corto = True
                    elif e.key == pygame.K_x:
                        largo = True
                    elif e.key == pygame.K_t and not repetida:
                        fuego = True
                    elif e.key == pygame.K_f and not repetida:
                        centrar = True
                    elif e.key == pygame.K_SPACE:
                        sonar = True
                    elif e.key == pygame.K_F11 and not repetida:
                        juego.completa = not juego.completa
                        datos.ajustes["completa"] = juego.completa
            t = pygame.key.get_pressed()
            jx = jx or float(t[pygame.K_d] - t[pygame.K_a])
            jy = jy or float(t[pygame.K_w] - t[pygame.K_s])
            juego.actualizar(dt, giro, corto, largo, sonar,
                             (jx, jy), centrar, fuego, pausa, (fx, fy))
            if juego.completa != completa:
                try:
                    pygame.display.toggle_fullscreen()
                    completa = juego.completa
                except pygame.error as e:
                    print("[Pantalla] no se pudo cambiar:", e)
                    juego.completa = datos.ajustes["completa"] = completa
            juego.dibujar(controles.distancia)
            pygame.display.flip()
    finally:
        voz.callar()
        if juego and juego.estado in ("jugando", "pausa", "mision"):
            juego.guardar_partida()
        elif juego and juego.estado in ("perdiste", "iniciales") and \
                datos.es_record(juego.puntos):
            # Cerraron antes de escribir las iniciales: usa las ultimas
            datos.agregar_record(datos.ajustes["iniciales"], juego.puntos,
                                 juego.nivel, juego.dif)
        datos.cerrar()
        sonidos.cerrar()
        controles.cerrar()
        pygame.quit()


if __name__ == "__main__":
    main()

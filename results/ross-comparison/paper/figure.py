"""按原定义逐个枚举 P=30 的完整偶数周期。"""
from fractions import Fraction
from math import gcd
from pathlib import Path
import sys

import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

fontdir = Path(reportlab.__file__).parent / "fonts"
pdfmetrics.registerFont(TTFont("Vera", str(fontdir / "Vera.ttf")))
pdfmetrics.registerFont(TTFont("VeraBold", str(fontdir / "VeraBd.ttf")))
ink, muted = "#132E3B", "#485F69"
rule, teal, copper = "#D6E1E3", "#00736B", "#A54A1C"


def line(x, y, u, v, color=rule, width=0.65, dash=()):
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(color))
    c.setDash(list(dash))
    c.line(x, y, u, v)
    c.setDash([])


def text(x, y, label, color=muted, size=9, align="left", bold=False):
    c.setFont("VeraBold" if bold else "Vera", size)
    c.setFillColor(HexColor(color))
    {"left": c.drawString, "right": c.drawRightString,
     "center": c.drawCentredString}[align](x, y, label)


def value(m):
    primes = [11, 13, 17, 19]
    total = Fraction()
    for d in range(2, 31):
        if 30 % d:
            continue
        frequency = Fraction(sum((p-m) % d == 0 for p in primes), len(primes))
        phi = sum(gcd(a, d) == 1 for a in range(d))
        total += (frequency - Fraction(1, phi))**2
    return total


rows = [(m, value(m)) for m in range(32, 61, 2)]
mean = sum(v for m, v in rows) / len(rows)
assert value(30) == Fraction(53, 32) and mean == Fraction(691, 480)
assert all(v == Fraction(43, 32) + Fraction(m % 3 == 0, 4) +
           Fraction(m % 5 == 0, 16) for m, v in rows)
c = Canvas(sys.argv[1], pagesize=(432, 172), invariant=1)
c.setTitle("Squared discrepancies over a complete even period")
c.setAuthor("Neutron")
def y(t):
    return 28 + 330 * (float(t) - 1.3)


for t in [1.3, 1.4, 1.5, 1.6]:
    line(34, y(t), 420, y(t))
    text(29, y(t)-3, f"{t:.1f}", align="right")
text(2, 157, "V(M)", ink, bold=True)
line(34, y(mean), 420, y(mean), teal, 1)
line(34, y(value(30)), 420, y(value(30)), copper, 1, (4, 3))
text(35, y(mean)+4, "Mean", teal, 8)
text(35, y(value(30))+4, "V(30)", copper, 8)
for j, (m, t) in enumerate(rows):
    x = 44 + 26*j
    text(x, 13, str(m), align="center")
    c.setFillColor(HexColor(copper if m == 60 else ink))
    c.circle(x, y(t), 3.45, fill=1, stroke=0)
text(420, 1, "M", ink, align="right", bold=True)
c.save()

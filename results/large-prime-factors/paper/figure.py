"""双枚标记的多边形及其四个有效边界。"""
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


def polygon(vertices, fill="#D9EEEB", stroke=teal):
    path = c.beginPath()
    path.moveTo(*vertices[0])
    for point in vertices[1:]:
        path.lineTo(*point)
    path.close()
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(stroke))
    c.setLineWidth(0.85)
    c.drawPath(path, stroke=1, fill=1)


c = Canvas(sys.argv[1], pagesize=(432, 184), invariant=1)
c.setTitle("Domain of the two prime exponents")
c.setAuthor("Neutron")


def xy(t, u):
    return 43 + (t-0.5)*3220, 24+u*467


def lo(t):
    return max(t-0.49, 2*t-0.9999)


def hi(t):
    return min(t/2, (1.7811-2*t)/3)


for u in (0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30):
    X,Y=xy(0.5,u)
    line(X,Y,372,Y)
    text(X-6,Y-3,f"{u:.2f}",align="right")
for t in (0.5,0.52,0.54,0.56,0.58,0.597):
    X,Y=xy(t,0)
    line(X,Y,X,164)
    text(X,9,f"{t:g}",align="center")
a,b=0.5,0.597
s=(0.9999-0.49)
r=1.7811/3.5
assert a<r<s<b and hi(b)>lo(b)
polygon([xy(a,lo(a)),xy(s,lo(s)),xy(b,lo(b)),xy(b,hi(b)),xy(r,hi(r)),xy(a,hi(a))])
text(43,172,"u",ink,bold=True)
text(390,10,"t = u + v",ink,8,bold=True)
text(48,151,"u = v",teal,8)
text(185,146,"2t + 3u = 1.7811",teal,9)
text(234,60,"2t - u = 0.9999",teal,9)
text(147,102,"D",teal,14,bold=True)
line(*xy(0.504,lo(0.504)),75,59,copper)
text(78,58,"v = 0.49",copper,8)
c.save()

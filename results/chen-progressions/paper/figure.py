"""两类有序三因子的极限积分域。"""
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


c = Canvas(sys.argv[1], pagesize=(432, 175), invariant=1)
c.setTitle("Two ordered triple-product regions")
c.setAuthor("Neutron")
a, b = 0.094, 0.302


def xy(x, t):
    return 38 + (x-a) * 950, 26 + (t-b) * 820


for h in (0.302, 0.35, 0.4, 0.45):
    X, Y = xy(a, h)
    line(X, Y, 275, Y)
    text(X-6, Y-3, f"{h:g}", align="right")
for x, tag in [(a,"0.094"), (0.15,"0.15"), (0.22,"0.22"), (b,"0.302"), (1/3,"1/3")]:
    X, Y = xy(x, b)
    line(X, Y, X, 156)
    text(X, 11, tag, align="center")
polygon([xy(a,b),xy(b,b),xy(b,(1-b)/2),xy(a,(1-a)/2)])
polygon([xy(b,b),xy(1/3,1/3),xy(b,(1-b)/2)],"#FBE7D3",copper)
text(37, 162, "t", ink, bold=True)
text(277, 12, "x", ink, bold=True)
text(127, 124, "x + 2t = 1", teal, 9)
text(110, 60, "1/2", teal, 13, bold=True)
line(*xy(0.31,0.326), 293, 60, copper)
text(301,116,"Half weight",teal,10,bold=True)
text(301,99,"0.094 < x ≤ 0.302",ink)
text(301,84,"0.302 < t",ink)
text(301,56,"Full weight",copper,10,bold=True)
text(301,39,"0.302 < x < t",ink)
text(301,24,"x < 1/3",ink)
c.save()

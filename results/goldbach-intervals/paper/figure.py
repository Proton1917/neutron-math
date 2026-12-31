"""对数尺度上，从总方差扣除的低侧与高侧积分。"""
from math import cos, pi, sin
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


c = Canvas(sys.argv[1], pagesize=(432, 178), invariant=1)
c.setTitle("The two lower bounds outside the target interval")
c.setAuthor("Neutron")
b, scale = 191/198, 7/9


def w(u):
    t=abs(u-b)/scale
    return (1-t)*cos(pi*t)+sin(pi*t)/pi if t<1 else 0


def xy(u, value):
    return 27 + u*207, 25+value*128


def region(left,right,f,fill,color):
    pts=[left+(right-left)*i/240 for i in range(241)]
    polygon([xy(left,0),*(xy(u,f(u)) for u in pts),xy(right,0)],fill,color)


for v in (0,0.25,0.5,0.75,1):
    X,Y=xy(0,v)
    line(X,Y,400,Y)
    text(22,Y-3,f"{v:g}",align="right")
for u in (0,0.25,0.5,0.75,1,1.25,1.5,1.75):
    X,Y=xy(u,0)
    text(X,10,f"{u:g}",align="center")
region(b-scale,1,lambda u:u*w(u),"#C6E9E2",teal)
region(1,1.5,lambda u:(1.5-u)*w(u),"#F9DEC4",copper)
for j in range(180):
    u=j/100
    line(*xy(u,w(u)),*xy(u+0.01,w(u+0.01)),ink,1.25)
line(*xy(1,0),*xy(1,1.04),ink,0.8,(2,3))
text(162,47,"A−",teal,11,bold=True)
text(249,39,"A+",copper,10,bold=True)
text(249,151,"w((u - b)/c)",ink)
line(246,148,*xy(1.02,w(1.02)),ink)
text(231,166,"u = 1",ink,8,align="center")
text(425,10,"u",ink,9,bold=True)
c.save()

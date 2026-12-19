"""Vector illustration for the rank-difference paper. Regeneration is optional."""
from reportlab.pdfgen import canvas
from reportlab.lib import colors
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
for name,p in [('Text','LiberationSerif-Regular'),('Sym','LiberationSerif-Italic'),
               ('Sans','LiberationSans-Regular'),('Bold','LiberationSans-Bold')]:
    pdfmetrics.registerFont(TTFont(name, '/usr/share/fonts/liberation/'+p+'.ttf'))
W,H=426,103
c=canvas.Canvas('crown.pdf',pagesize=(W,H),invariant=1)
c.setTitle('A crown replacement on three vertices')
ink,gray,teal,brick,rule=map(colors.HexColor,['#14253A','#48596C','#026A6A','#A2452D','#BECAD4'])
def label(x,y,s,color=ink,font='Text',size=9):
    c.setFont(font,size); c.setFillColor(color); c.drawCentredString(x,y,s)
def disk(x,y,color=teal):
    c.setStrokeColor(colors.white); c.setLineWidth(.65); c.setFillColor(color)
    c.circle(x,y,3.5,fill=1,stroke=1)
for idx in range(2):
    x0=97+232*idx
    label(x0,91,'Triple and three singletons' if not idx else 'Three pairs',ink,'Bold',10)
    lower=[x0-60,x0,x0+60]
    upper=([x0-78,x0-24,x0+24,x0+78] if not idx else [x0-60,x0,x0+60])
    blocks=([(0,),(1,),(0,1,2),(2,)] if not idx else [(0,1),(0,2),(1,2)])
    for u,b in zip(upper,blocks):
        c.setStrokeColor(teal if len(b)>1 else gray)
        c.setLineWidth(.9)
        for j in b: c.line(u,72,lower[j],23)
    for u,b in zip(upper,blocks):
        disk(u,72,teal if len(b)>1 else gray)
    for u,a in zip(lower,'abc'):
        disk(u,23,ink); label(u,7,a,ink,'Sym',11)
c.setStrokeColor(brick); c.setLineWidth(1.2)
c.line(194,47,228,47); c.line(222,51,228,47); c.line(222,43,228,47)
c.showPage(); c.save()

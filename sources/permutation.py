"""Vector illustration of a one-center change, printed at text width."""
from reportlab.pdfgen import canvas
from reportlab.lib import colors
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
for name,p in [('Text','LiberationSerif-Regular'),('Sym','LiberationSerif-Italic'),('Sans','LiberationSans-Regular'),('Bold','LiberationSans-Bold')]:
    pdfmetrics.registerFont(TTFont(name, '/usr/share/fonts/liberation/'+p+'.ttf'))
W,H=447,100
c=canvas.Canvas('switch.pdf',pagesize=(W,H),invariant=1)
c.setTitle('Changing two local labels in one star')
ink,gray,teal,brick,rule=map(colors.HexColor, ['#14253A','#48596C','#026A6A','#A2452D','#BECAD4'])
def label(x,y,s,color=ink,font='Text',size=9):
    c.setFont(font,size)
    c.setFillColor(color)
    c.drawCentredString(x,y,s)
def disk(x,y):
    c.setStrokeColor(ink)
    c.setLineWidth(1)
    c.setFillColor(colors.white)
    c.circle(x,y,3.2,fill=1)
for flip in (0,1):
    offset=222*flip
    left=offset+30
    right=offset+185
    label(offset+109,87,'After the swap' if flip else 'Before the swap',ink,'Bold',9)
    y0=43
    for i,yy in enumerate((66,20)):
        c.setLineWidth(0.95)
        c.setStrokeColor(gray)
        c.line(left,y0,right,yy)
        disk(right,yy)
        label(right+13,yy-3.2,'v' if i==0 else 'w',ink,'Sym',11)
        for fraction, idx in [(.22,i^flip),(.81,i)]:
            a=left+(right-left)*fraction
            b=y0+(yy-y0)*fraction+ (9 if i==0 else -15)
            label(a,b,['a','b'][idx],[teal,brick][idx],'Sym',12)
    disk(left,y0)
    label(left-11,y0-3.4,'u',ink,'Sym',11)
c.setStrokeColor(rule)
c.setLineWidth(.5)
c.line(222,10,222,92)
c.showPage()
c.save()

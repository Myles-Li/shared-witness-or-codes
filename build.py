"""Build the mathematical body with Typst and the running furniture with ReportLab."""
import os
os.environ["RAYON_NUM_THREADS"]="1"
from pathlib import Path
from io import BytesIO
from reportlab.pdfgen import canvas
from pypdf import PdfReader, PdfWriter
import typst
base=Path(__file__).resolve().parent
try:
    raw=typst.compile(str(base/'paper.typ'))
except typst.TypstError as exc:
    print(exc.diagnostic)
    raise
body=PdfReader(BytesIO(raw))
out=PdfWriter()
out.metadata=None
out.add_metadata({'/Title':'Pairing information in shared-witness queries'})
for i,page in enumerate(body.pages,1):
    w,h=map(float,(page.mediabox.width,page.mediabox.height))
    f=BytesIO()
    c=canvas.Canvas(f,pagesize=(w,h),invariant=1)
    c.setLineWidth(.6)
    c.setStrokeColorRGB(.69,.79,.80)
    c.line(65,h-46,w-65,h-46)
    c.line(65,47,w-65,47)
    c.setFillColorRGB(.00,.40,.38)
    c.setFont('Helvetica-Bold',8.2)
    c.drawString(65,h-37,'SHARED WITNESSES')
    c.setFont('Helvetica',8.2)
    c.setFillColorRGB(.22,.32,.39)
    c.drawRightString(w-65,h-37,'GROUP TESTING    /    SET RETRIEVAL')
    c.drawString(65,32,'Pairing information in shared-witness queries')
    c.drawRightString(w-65,32,'%02d     /     %02d'%(i,len(body.pages)))
    c.showPage()
    c.save()
    page.merge_page(PdfReader(BytesIO(f.getvalue())).pages[0])
    out.add_page(page)
with (base/'paper.pdf').open('wb') as f:out.write(f)
reader=PdfReader(base/'paper.pdf')
print('author',reader.metadata.author,'pages',len(reader.pages))
assert reader.metadata.author is None
for i,p in enumerate(reader.pages):
    s=p.extract_text()
    print(i+1,len(s),s[:35],len(p.get('/Annots',[])))
    assert not any('\u4e00'<=x<='\u9fff' for x in s) and 'Anonymous' not in s

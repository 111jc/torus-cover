"""Typeset the explicit row diagrams and the four short certificate listings."""
import json
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import Color


def main():
    folder = Path(__file__).resolve().parent
    data = json.loads((folder.parent/"arrays.json").read_text(encoding="utf-8"))
    rows = next(a["rows"] for a in data if a["n"] == 7)
    fig = canvas.Canvas(str(folder/"rows.pdf"), pagesize=(426,130), invariant=1)
    fig.setTitle("The forty rows of the Hamming torus")
    fig.setAuthor("Jiacong Liang")
    cell = 9
    for group in range(4):
        left = 18 + group*108
        fig.setFillColorRGB(0.12,0.12,0.12)
        fig.setFont("Helvetica",8)
        for col in (0,1,2,3,4,5,6):
            fig.drawCentredString(left+(col+0.5)*cell,119,str(col))
        for offset in range(10):
            row = 10*group+offset
            y = 104-offset*10
            fig.setFillColorRGB(0.12,0.12,0.12)
            fig.setFont("Helvetica",7.6)
            fig.drawRightString(left-4,y+1.8,str(row))
            for col in range(7):
                shade = 0.14 if (rows[row] >> col) & 1 else 1.0
                fig.setFillColorRGB(shade,shade,shade)
                fig.setStrokeColor(Color(.6,.6,.6)) 
                fig.setLineWidth(.32)
                fig.rect(left+col*cell,y,cell,cell,fill=1,stroke=1)
            fig.setFillColorRGB(0.2,0.2,0.2)
            fig.drawString(left+7*cell+4,y+1.8,str(rows[row]))
    fig.showPage()
    fig.save()
    lines = [r"\begin{tabular}{@{}ll@{}}\toprule",r"$(n,R)$ & \rowlab\\\midrule"]
    for item in data:
        if item["n"] == 7:
            continue
        vals = [f"{v:02X}" for v in item["rows"]]
        for start in range(0,len(vals),17):
            label = f"$({item['n']},{item['radius']})$" if start==0 else ""
            lines.append(label+r" & \texttt{"+" ".join(vals[start:start+17])+r"}\\")
        if item is not data[-2]:
            lines.append(r"\addlinespace[4pt]")
    lines.append(r"\bottomrule\end{tabular}")
    (folder/"rowlists.tex").write_text("\n".join(lines)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()

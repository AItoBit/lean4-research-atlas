from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
from textwrap import wrap
pm.registerFont(TTFont("Mono","/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"))
items=[
("Formalization","Formal verification","Can we replace recursive evaluation with a flat list of checks? Each conjunction concatenates its two lists of variables. Induction proves that checking every entry yields the original truth value, even when variables repeat.","Add disjunction. A single list loses the grouping, so design a new representation."),
("Discovery","Search and discovery","A search procedure supplies natural-number scores. The first induction shows that every score is bounded by the reported maximum. The second proves the maximum occurs in a nonempty input. Together these exclude an invented winning score.","Return a candidate with its score and verify feasibility independently of the search model."),
("Packing","Discrete geometry","Four unit disks fit inside a square of side four. Nearest centers are two units apart. Squaring avoids rounding and permits tangency. Moving a center to (2,2) makes the squared distance to (1,1) equal to two, below the required four.","Prove pairwise separation for every accepted list. The general theorem below covers containment only."),
("Fluids","Discrete conservation laws","Each cell contributes the outgoing flux minus the incoming flux. Adjacent cells share a face, so every interior term cancels. Equal endpoint fluxes imply zero net change. The proof concerns integer samples in one dimension.","Extend the cancellation argument to rectangular grids. This lemma makes no claim about Euler singularities."),
("Primes","Prime gaps","The checker tests all potential divisors from two to one less than the input. It accepts 41 and 43 as consecutive primes and rejects 41 and 47 because 43 lies between them. The general lemma excludes every proper divisor above one.","Prove equivalence with a standard primality predicate. Finite tests cannot establish infinitely many bounded gaps."),
("Langlands","Intertwining operators","Choose a preimage of the target point. Pull both operators back through the map, commute them on the source, then push them forward again. Surjectivity ensures that this works everywhere on the target.","This is elementary operator algebra. A geometric Langlands application would require specific categories, functors and comparison maps."),
("Approximation","Rational approximation","The fractions 355/113 and 22/7 differ by exactly 1/791. Their distance is strictly below 1/790 and fails the strict test at 1/791. Positive denominators allow cross multiplication. Exchanging the fractions reverses the signed error.","Connect the integer checker to rational absolute value and restrict the second denominator to primes."),
("Extremal","Extremal graph theory","A complete bipartite graph has no triangle because three vertices cannot alternate between two parts around a cycle. Moving one vertex from a larger part to a smaller one increases the edge count by b minus a minus one when the sizes differ by at least two.","Iterate balancing to prove the optimal product at fixed total size. Extending the bound to all triangle-free graphs requires another argument.")]
c=Canvas("Atlas.pdf",pagesize=(595,842));c.setTitle("Lean 4 Research Atlas")
def line(x,y,t,size=11,font="Helvetica",color="#15304A"):
 c.setFillColor(color);c.setFont(font,size);c.drawString(x,y,t)
def page(i,title):
 line(42,795,"AItoBit    /    LEAN 4 RESEARCH ATLAS                                      PILOT    /    01",10,"Helvetica-Bold","#00766C")
 line(42,738,title,26,"Helvetica-Bold")
 line(42,32,"Lean 4.19.0     /     Core library",9);line(520,32,f"{i:02} / 09",9)
def para(y,t):
 for s in wrap(t,94):
  line(42,y,s);y-=16
 return y
page(1,"Eight experiments in Lean 4")
para(690,"This pilot pairs eight small mathematical arguments with executable source. Each chapter states what the code establishes and identifies a next problem. The research topics motivate the exercises. The code does not reproduce the frontier papers.")
readme="# Lean 4 Research Atlas\n\n[English guide](Atlas.pdf) · Pilot with eight elementary modules. The 8,000,000-line goal remains open.\n\nRun `lake build` with Lean 4.19.0. Rebuild the PDF with `python guide.py` using ReportLab and DejaVu Sans Mono on Linux.\n\n"
for i,(name,title,body,goal) in enumerate(items,1):
 line(42,590-i*43,f"0{i}    {title}",14,"Helvetica-Bold");line(400,590-i*43,name+".lean",10,"Mono")
 readme+=f"- [{title}](Atlas/{name}.lean) · `research/{name.lower()}`\n"
para(156,"Run lake build at the repository root. Read each theorem from its hypotheses to its conclusion before inspecting the tactics. Change a numerical witness and rebuild to see which checks fail.")
c.showPage()
for i,(name,title,body,goal) in enumerate(items,2):
 page(i,title);y=para(700,body);line(42,y-12,"Atlas/"+name+".lean",10,"Helvetica-Bold","#00766C")
 y-=34
 for s in Path("Atlas/"+name+".lean").read_text().splitlines():
  line(42,y,s,9,"Mono");y-=12
 assert y>125
 line(42,109,"NEXT QUESTION",9,"Helvetica-Bold","#00766C");para(90,goal);c.showPage()
c.save();Path("README.md").write_text(readme)

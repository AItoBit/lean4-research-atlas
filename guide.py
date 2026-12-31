from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
from textwrap import wrap
pm.registerFont(TTFont("Mono","/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"))
items=[
("Formalization","Formal verification","Can we replace recursive evaluation with a flat list of checks? Each conjunction concatenates its two lists of variables. Induction proves that checking every entry yields the original truth value, even when variables repeat.","Add disjunction. A single list loses the grouping, so design a new representation."),
("Discovery","Search and discovery","Filter the candidates first. On a nonempty list, compare the first score with the winner of the tail. Induction proves that the winner belongs to the input and dominates every feasible score. An empty result means every candidate failed.","Can a streaming search preserve the same tie rule?"),
("Packing","Discrete geometry","Choose any inner corner. On each axis separate its coordinate from the other two. Each of the four boxes has squared diameter at most two, below the required four. Four centers fill every box, including the singleton corner. Repeat for all corners. This proves uniqueness up to order for integer centers.","Can a geometric argument remove the integer restriction?"),
("Fluids","Discrete conservation laws","Each cell contributes the outgoing flux minus the incoming flux. Adjacent cells share a face, so every interior term cancels. Equal endpoint fluxes imply zero net change. The proof concerns integer samples in one dimension.","Extend the cancellation argument to rectangular grids. This lemma makes no claim about Euler singularities."),
("Primes","Prime gaps","A certificate supplies a proper divisor for every interior integer and checks both endpoints. For 89 to 97 use 2 on even numbers, 7 on 91, 3 on 93 and 5 on 95. The equivalence theorem proves that such a certificate exists exactly for consecutive primes.","Can trial division stop at the square root?"),
("Langlands","Intertwining operators","Choose a preimage of the target point. Pull both operators back through the map, commute them on the source, then push them forward again. Surjectivity ensures that this works everywhere on the target.","This is elementary operator algebra. A geometric Langlands application would require specific categories, functors and comparison maps."),
("Approximation","Rational approximation","The fractions 355/113 and 22/7 differ by exactly 1/791. Their distance is strictly below 1/790 and fails the strict test at 1/791. Positive denominators allow cross multiplication. Exchanging the fractions reverses the signed error.","Connect the integer checker to rational absolute value and restrict the second denominator to primes."),
("Extremal","Extremal graph theory","For a fixed sum n, move one unit from the larger part to the smaller whenever they differ by at least two. The absolute difference decreases and the product increases. The maximum is floor(n/2) times ceil(n/2), attained exactly when the sizes differ by at most one.","Extend the product bound to arbitrary triangle-free graphs.")]
c=Canvas("Atlas.pdf",pagesize=(595,842));c.setTitle("Lean 4 Research Atlas")
def line(x,y,t,size=11,font="Helvetica",color="#15304A"):
 c.setFillColor(color);c.setFont(font,size);c.drawString(x,y,t)
def page(i,title):
 line(42,795,"AItoBit    /    LEAN 4 RESEARCH ATLAS                                      PILOT    /    01",10,"Helvetica-Bold","#00766C")
 line(42,738,title,26,"Helvetica-Bold")
 line(42,32,"Lean 4.19.0     /     Core library",9);line(520,32,f"{i:02}",9)
def para(y,t):
 for s in wrap(t,94):
  line(42,y,s);y-=16
 return y
page(1,"Eight experiments in Lean 4")
para(690,"This pilot pairs eight small mathematical arguments with executable source. Each chapter states what the code establishes and identifies a next problem. The research topics motivate the exercises. The code does not reproduce the frontier papers.")
for i,(name,title,body,goal) in enumerate(items,1):
 line(42,590-i*43,f"0{i}    {title}",14,"Helvetica-Bold");line(400,590-i*43,name+".lean",10,"Mono")
para(156,"Run lake build at the repository root. Read each theorem from its hypotheses to its conclusion before inspecting the tactics. Change a numerical witness and rebuild to see which checks fail.")
c.showPage()
i=1
for name,title,body,goal in items:
 i+=1
 page(i,title);y=para(700,body);line(42,y-12,"Atlas/"+name+".lean",10,"Helvetica-Bold","#00766C")
 y-=34
 for s in Path("Atlas/"+name+".lean").read_text().splitlines():
  if y<152:
   c.showPage();i+=1;page(i,title+" (continued)");y=694
  line(42,y,s,8.4,"Mono");y-=12
 assert y>125
 line(42,109,"NEXT QUESTION",9,"Helvetica-Bold","#00766C");para(90,goal);c.showPage()
i+=1
page(i,"Search meets geometry")
y=para(700,"The selector returns four centers exactly when the candidate list contains a permutation of the four corners. This separates the search guarantee from the coverage of the input list.")
for s in Path("Atlas.lean").read_text().splitlines()[8:]:
 y-=13
 line(42,y,s,8.4,"Mono")
assert y>60
c.showPage()
c.save()


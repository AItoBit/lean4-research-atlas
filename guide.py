from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
from textwrap import wrap
pm.registerFont(TTFont("Mono","/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"))
items=[
("Formalization","Formal verification","A conjunction requires every atom in its list. Removing duplicates preserves truth and repeating the operation changes nothing. To test whether p entails q, set exactly the atoms of p to true. This assignment satisfies p and witnesses failure whenever q requires another atom.","Which parts of this test survive the addition of disjunction?"),
("Discovery","Search and discovery","Filter the candidates first. On a nonempty list, compare the first score with the winner of the tail. Induction proves that the winner belongs to the input and dominates every feasible score. An empty result means every candidate failed.","Can a streaming search preserve the same tie rule?"),
("Packing","Canonical runs of equal records","Read blocks from right to left. Skip a zero count and combine equal neighbors by adding their counts. Equality includes the reward and the literal coordinates. The result is independent of the original cuts exactly when the expanded lists agree in order. The proof uses expansion as a specification. The algorithm works directly on counts.","Can a weaker equivalence preserve just the winner count?"),
("Packing","Counting repeated disks in blocks","A block records a disk, its reward and its number of copies. An admissible selection can use at most one copy. Multiply the inclusion branch by the count and visit the exclusion branch once. Two compatible locations with a million copies each have a trillion optimal pairs at positive weights.","Does reordering the input preserve multiplicities for arbitrary blocks?"),
("Fluids","Discrete conservation laws","Sum the outgoing minus incoming flux on a rectangle. Horizontal differences telescope along each row. Vertical differences telescope after summing each row. Only the four faces remain. Over time, mass plus accumulated outward flux equals initial mass. Matched opposite faces conserve mass at every step.","How can source terms be included in the balance?"),
("Primes","Rolling back verified repairs","A position counts inputs, including rejected candidates. Measure the log, discard complete pieces from the newest end and trim the boundary piece. The flattened checkpoint equals the certified prefix. Two cuts keep the smaller position. Replaying the original suffix recovers the original output, even for a cut beyond the end.","Can a cursor split the log while preserving both halves?"),
("Langlands","Intertwining operators","An intertwining map transports every finite word of operators. Word identities descend on the image and reflect along injections. Outside the image a constant Boolean operator can violate the identity law even when the source satisfies it. This chapter treats elementary operator algebra.","Can the argument handle linear combinations of words?"),
("Approximation","Rational approximation","With positive denominators b and q, the strict test at precision bq forces the integer cross difference strictly between minus one and one. It must vanish. For 355/113 and 22/7 the passing integer precisions are exactly 1 through 790.","Find an exact cutoff formula for arbitrary unequal fractions."),
("Extremal","Variance of the edit cost","Let m count vertex pairs and C be the edit cost of a uniform Boolean assignment. The signed deviation 2C - m has mean zero. Switching the first vertex replaces a row contribution by its negative, cancelling cross terms in the paired squares. The row contributes one unit per remaining vertex on average. Thus Var(C) = m/4. The five-cycle gives 10/4, matching its histogram.","Can the third moment distinguish graphs on the same vertex set?")]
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
for s in Path("Atlas.lean").read_text().splitlines()[9:]:
 y-=13
 line(42,y,s,8.4,"Mono")
assert y>60
c.showPage()
i+=1
page(i,"Appendix: 31 subject entries")
y=para(700,"Atlas/Areas.lean adds short examples in 31 namespaces. Each statement should be read with its explicit hypotheses. These examples introduce the subjects and complement the eight main chapters.")
for s in Path("Atlas/Areas.lean").read_text().splitlines():
 if y<80:
  c.showPage();i+=1;page(i,"Subject entries (continued)");y=694
 line(42,y-20,s,min(8.4,820/max(1,len(s))),"Mono");y-=12
c.showPage()
c.save()


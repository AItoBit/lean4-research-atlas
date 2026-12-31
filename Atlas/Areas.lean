/- Elementary entry points for the 31 subject directories. Lean 4.19, core only. -/
namespace Atlas
namespace Algebra
theorem cancelLeft {α : Type} (op : α → α → α) (e a b c : α)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (unit : ∀ x, op e x = x) (inv : α) (hi : op inv a = e)
    (h : op a b = op a c) : b = c := by
  have t := congrArg (op inv) h
  rwa [← assoc, ← assoc, hi, unit, unit] at t
end Algebra
namespace AlgebraicGeometry
theorem vanishingIntersection {X : Type} (f g : X → Int) (x : X)
    (h : f x = 0) (k : g x = 0) : (f x + g x) = 0 := by omega
end AlgebraicGeometry
namespace AlgebraicTopology
theorem boundaryCycle {X Y Z : Type} (d : X → Y) (e : Y → Z) (zero : Z)
    (h : ∀ x, e (d x) = zero) (y : Y) (hy : ∃ x, d x = y) : e y = zero := by
  obtain ⟨x, rfl⟩ := hy
  exact h x
end AlgebraicTopology
namespace Analysis
theorem tailSum (a b : Nat → Int) (m n : Nat)
    (ha : ∀ i ≥ m, a i ≤ 2) (hb : ∀ i ≥ n, b i ≤ 3) :
    ∀ i ≥ max m n, a i + b i ≤ 5 := by
  intro i hi
  have := ha i (by omega)
  have := hb i (by omega)
  omega
end Analysis
namespace CategoryTheory
theorem sectionEpic {X Y Z : Type} (f : X → Y) (s : Y → X)
    (h : ∀ y, f (s y) = y) (a b : Y → Z) (k : a ∘ f = b ∘ f) : a = b := by
  funext y
  have t := congrFun k (s y)
  simpa [Function.comp, h] using t
end CategoryTheory
namespace Combinatorics
theorem threeIntoTwo (a b c : Bool) : a = b ∨ b = c ∨ a = c := by
  cases a <;> cases b <;> cases c <;> decide
end Combinatorics
namespace Complexity
theorem linearComposition (f g : Nat → Nat) (hf : ∀ n, f n ≤ 2*n+1)
    (hg : ∀ n, g n ≤ 3*n+1) (n : Nat) : f (g n) ≤ 6*n+3 := by
  have := hf (g n)
  have := hg n
  omega
end Complexity
namespace Computability
theorem diagonal (table : Nat → Nat → Bool) :
    ¬ ∃ i, ∀ n, table i n = !(table n n) := by
  rintro ⟨i,h⟩
  have t := h i
  cases e : table i i <;> simp [e] at t
end Computability
namespace Data
theorem reverseInjective {α : Type} {a b : List α} (h : a.reverse = b.reverse) : a = b := by
  simpa using congrArg List.reverse h
end Data
namespace Dynamics
theorem periodTwo {X : Type} (f : X → X) (x : X) (h : f (f x) = x) :
    f (f (f (f x))) = x := by rw [h,h]
end Dynamics
namespace FieldTheory
theorem reciprocalUnique (x a b : Int) (ha : a*x = 1) (hb : x*b = 1) : a = b := by
  calc
    a = a*(x*b) := by rw [hb, Int.mul_one]
    _ = b := by rw [← Int.mul_assoc, ha, Int.one_mul]
end FieldTheory
namespace FunctionalAnalysis
theorem boundedComposition (f g : Int → Int) (hf : ∀ x, f x ≤ 2*x)
    (hg : ∀ x, g x ≤ 3*x) (x : Int) : f (g x) ≤ 6*x := by
  have := hf (g x)
  have := hg x
  omega
end FunctionalAnalysis
namespace Geometry
theorem midpointUnique (a b x y : Int) (hx : 2*x = a+b) (hy : 2*y = a+b) : x = y := by omega
end Geometry
namespace GroupTheory
theorem involutionInjective {X : Type} (f : X → X) (h : ∀ x, f (f x) = x)
    {x y : X} (k : f x = f y) : x = y := by rw [← h x,k,h]
end GroupTheory
namespace InformationTheory
theorem lossless {X Y : Type} (encode : X → Y) (decode : Y → X)
    (roundTrip : ∀ x, decode (encode x) = x) {a b : X} (h : encode a = encode b) : a = b := by
  simpa [roundTrip] using congrArg decode h
end InformationTheory
namespace Lean
theorem transport {X : Type} (P : X → Prop) {x y : X} (e : x = y) (h : P x) : P y := e ▸ h
end Lean
namespace LinearAlgebra
theorem kernelClosed (f : Int → Int) (add : ∀ x y, f (x+y) = f x + f y)
    (a b : Int) (ha : f a = 0) (hb : f b = 0) : f (a+b) = 0 := by rw [add,ha,hb]; rfl
end LinearAlgebra
namespace Logic
theorem curry (p q r : Prop) : (p ∧ q → r) ↔ (p → q → r) :=
  ⟨fun f a b => f ⟨a,b⟩, fun g h => g h.1 h.2⟩
end Logic
namespace MeasureTheory
theorem unionBound (a b both union : Nat) (h : union + both = a + b) : union ≤ a+b := by omega
end MeasureTheory
namespace ModelTheory
theorem existentialTransfer {X Y : Type} (f : X → Y) (P : X → Prop) (Q : Y → Prop)
    (h : ∀ x, P x → Q (f x)) : (∃ x, P x) → ∃ y, Q y := by
  rintro ⟨x,hx⟩
  exact ⟨f x,h x hx⟩
end ModelTheory
namespace NumberTheory
theorem oddSquare (n : Nat) : (2*n+1)*(2*n+1) % 2 = 1 := by
  simp [Nat.mul_mod, Nat.add_mod]
end NumberTheory
namespace Optimization
theorem minimizer (f : Nat → Nat) (a b : Nat) (ha : ∀ x, f a ≤ f x)
    (hb : ∀ x, f b ≤ f x) : f a = f b := Nat.le_antisymm (ha b) (hb a)
end Optimization
namespace Order
theorem monotoneComposite (f g : Nat → Nat)
    (hf : ∀ x y, x ≤ y → f x ≤ f y) (hg : ∀ x y, x ≤ y → g x ≤ g y)
    (x y : Nat) (h : x ≤ y) : f (g x) ≤ f (g y) := hf _ _ (hg _ _ h)
end Order
namespace Probability
theorem complement (hits misses total : Nat) (h : hits + misses = total) :
    misses = total - hits := by omega
end Probability
namespace RepresentationTheory
theorem equivariantComposite {X Y Z : Type} (a : X → X) (b : Y → Y) (c : Z → Z)
    (f : X → Y) (g : Y → Z) (hf : ∀ x, f (a x) = b (f x))
    (hg : ∀ y, g (b y) = c (g y)) (x : X) : g (f (a x)) = c (g (f x)) := by rw [hf,hg]
end RepresentationTheory
namespace RingTheory
theorem squareDifference (x y : Int) : (x+y)*(x-y) = x*x-y*y := by
  rw [Int.add_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm y x]
  omega
end RingTheory
namespace Set
theorem preimageUnion {X Y : Type} (f : X → Y) (A B : Y → Prop) :
    (fun x => (fun y => A y ∨ B y) (f x)) = (fun x => A (f x) ∨ B (f x)) := rfl
end Set
namespace SetTheory
theorem cantor {X : Type} (f : X → X → Prop) : ¬ ∀ p : X → Prop, ∃ x, f x = p := by
  intro h
  obtain ⟨x,hx⟩ := h (fun y => ¬ f y y)
  have e : f x x ↔ ¬ f x x := Iff.of_eq (congrFun hx x)
  have k : ¬ f x x := fun a => e.mp a a
  exact k (e.mpr k)
end SetTheory
namespace StatisticalLearning
theorem excessRisk (emp realRisk : Nat → Int) (a b : Nat) (ε : Int)
    (ha : realRisk a ≤ emp a + ε) (hb : emp b ≤ realRisk b + ε)
    (h : emp a ≤ emp b) : realRisk a ≤ realRisk b + 2*ε := by omega
end StatisticalLearning
namespace Tactic
theorem paritySplit (n : Nat) : n%2 = 0 ∨ n%2 = 1 := by omega
end Tactic
namespace Topology
theorem continuousComposite {X Y Z : Type} (u : (X → Prop) → Prop)
    (v : (Y → Prop) → Prop) (w : (Z → Prop) → Prop) (f : X → Y) (g : Y → Z)
    (hf : ∀ p, v p → u (p ∘ f)) (hg : ∀ p, w p → v (p ∘ g)) :
    ∀ p, w p → u (p ∘ (g ∘ f)) := fun _ hp => hf _ (hg _ hp)
end Topology
end Atlas

namespace Packing

abbrev Point := Int × Int

def sqDist (p q : Point) : Int :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

def inside (s r : Int) (p : Point) : Bool :=
  decide (r ≤ p.1 ∧ p.1 + r ≤ s ∧ r ≤ p.2 ∧ p.2 + r ≤ s)

def check (s r : Int) : List Point → Bool
  | [] => decide (0 < r)
  | p :: ps => inside s r p &&
      ps.all (fun q => decide ((2*r)^2 ≤ sqDist p q)) &&
      check s r ps

theorem four : check 4 1 [(1,1),(3,1),(1,3),(3,3)] = true := by
  decide

theorem overlap : check 4 1 [(1,1),(2,2)] = false := by
  decide

theorem bounded {s r : Int} {ps : List Point} (h : check s r ps = true)
    (p : Point) (hp : p ∈ ps) : inside s r p = true := by
  induction ps with
  | nil => simp at hp
  | cons a t ih =>
    simp only [check, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with he | ht
    · exact he.symm ▸ h.1.1
    · exact ih h.2 ht

end Packing

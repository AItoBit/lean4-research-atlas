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



def separated (r : Int) (p q : Point) : Prop :=
  (2*r)^2 ≤ sqDist p q

def valid (s r : Int) (ps : List Point) : Prop :=
  0 < r ∧ (∀ p ∈ ps, inside s r p = true) ∧ ps.Pairwise (separated r)

theorem check_iff (s r : Int) (ps : List Point) :
    check s r ps = true ↔ valid s r ps := by
  induction ps with
  | nil => simp [check, valid]
  | cons p ps ih =>
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ih]
    simp only [valid, List.forall_mem_cons, List.pairwise_cons, separated]
    exact ⟨fun ⟨⟨a,b⟩,c,d,e⟩ => ⟨c,⟨a,d⟩,b,e⟩,
      fun ⟨c,⟨a,d⟩,b,e⟩ => ⟨⟨a,b⟩,c,d,e⟩⟩

theorem subset_valid {s r : Int} {xs ys : List Point}
    (h : valid s r ys) (sub : xs.Sublist ys) : valid s r xs :=
  ⟨h.1, fun p hp => h.2.1 p (sub.subset hp), h.2.2.sublist sub⟩

theorem prune {s r : Int} {xs ys : List Point}
    (bad : check s r xs = false) (sub : xs.Sublist ys) :
    check s r ys = false := by
  cases h : check s r ys with
  | false => rfl
  | true =>
    have ok := (check_iff s r xs).mpr (subset_valid ((check_iff s r ys).mp h) sub)
    simp [bad] at ok

theorem larger_square {s t r : Int} {ps : List Point}
    (h : check s r ps = true) (le : s ≤ t) : check t r ps = true := by
  obtain ⟨hr, bounds, pairs⟩ := (check_iff s r ps).mp h
  apply (check_iff t r ps).mpr
  refine ⟨hr, ?_, pairs⟩
  intro p hp
  have b := bounds p hp
  simp only [inside, decide_eq_true_eq] at b ⊢
  omega

end Packing

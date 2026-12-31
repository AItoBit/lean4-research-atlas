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

def cornerBox (c p : Point) : Bool × Bool :=
  (decide (p.1 = c.1), decide (p.2 = c.2))

private theorem small_square (x : Int) (h : -1 ≤ x ∧ x ≤ 1) : x^2 ≤ 1 := by
  have cases : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

def Corner (c : Point) : Prop :=
  (c.1 = 1 ∨ c.1 = 3) ∧ (c.2 = 1 ∨ c.2 = 3)

theorem box_ne {c : Point} (hc : Corner c) {p q : Point} (hp : inside 4 1 p = true)
    (hq : inside 4 1 q = true) (h : separated 1 p q) : cornerBox c p ≠ cornerBox c q := by
  intro eq
  simp [cornerBox] at eq
  unfold Corner at hc
  simp only [inside, decide_eq_true_eq] at hp hq
  have a := small_square (p.1 - q.1) (by omega)
  have b := small_square (p.2 - q.2) (by omega)
  change 4 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2 at h
  omega

theorem distinct_boxes {c : Point} (hc : Corner c) {ps : List Point} (h : valid 4 1 ps) :
    (ps.map (cornerBox c)).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hr, bounds, pairs⟩ := h
    rw [List.pairwise_cons] at pairs
    simp only [List.forall_mem_cons] at bounds
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ⟨hr, bounds.2, pairs.2⟩⟩
    intro mem
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp mem
    exact box_ne hc bounds.1 (bounds.2 q hq) (pairs.1 q hq) eq.symm

theorem capacity_cases {α : Type} [DecidableEq α] {xs : List α}
    (nd : xs.Nodup) (ys : List α) (sub : xs ⊆ ys) : xs.length < ys.length ∨ xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; exact fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    have bound := ih tail _ rest
    rcases bound with lt | perm
    · left
      rw [List.length_erase_of_mem mem] at lt
      simp only [List.length_cons]
      omega
    · exact Or.inr ((perm.cons x).trans (List.perm_cons_erase mem).symm)

def boxes := [(false,false),(false,true),(true,false),(true,true)]

theorem box_capacity {ps : List Point} (h : check 4 1 ps = true)
    {c : Point} (hc : Corner c) :
    ps.length < 4 ∨ (ps.map (cornerBox c)).Perm boxes := by
  have all : ps.map (cornerBox c) ⊆ boxes := by
    rintro ⟨a,b⟩ _
    cases a <;> cases b <;> decide
  have bound := capacity_cases (distinct_boxes hc ((check_iff 4 1 ps).mp h)) boxes all
  rw [List.length_map] at bound
  exact bound

theorem upper_four {ps : List Point} (h : check 4 1 ps = true) : ps.length ≤ 4 := by
  rcases box_capacity h (c := (3,3)) (by unfold Corner; decide) with lt | perm
  · exact Nat.le_of_lt lt
  · have eq := perm.length_eq
    rw [List.length_map] at eq
    exact Nat.le_of_eq eq

theorem optimum_four :
    (∃ ps, check 4 1 ps = true ∧ ps.length = 4) ∧
    ∀ ps, check 4 1 ps = true → ps.length ≤ 4 :=
  ⟨⟨_, four, rfl⟩, fun _ h => upper_four h⟩


theorem forced_corner {ps : List Point} (h : check 4 1 ps = true)
    (len : ps.length = 4) {c : Point} (hc : Corner c) : c ∈ ps := by
  have perm := (box_capacity h hc).resolve_left (by omega)
  have mem := perm.mem_iff.mpr (show (true,true) ∈ boxes by decide)
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  simp [cornerBox] at eq
  exact (Prod.ext eq.1 eq.2 : p = c) ▸ hp

def corners : List Point := [(1,1),(3,1),(1,3),(3,3)]

theorem unique_four {ps : List Point} (h : check 4 1 ps = true)
    (len : ps.length = 4) : ps.Perm corners := by
  have sub : corners ⊆ ps := by
    intro p hp
    apply forced_corner h len
    simp [corners] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> unfold Corner <;> decide
  have nd : corners.Nodup := by decide
  exact ((capacity_cases nd ps sub).resolve_left (by rw [len]; decide)).symm

theorem sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  rw [show p.1 - q.1 = -(q.1 - p.1) by omega,
      show p.2 - q.2 = -(q.2 - p.2) by omega]
  simp [Int.pow_succ, Int.neg_mul_neg]

theorem reorder {xs ys : List Point} (perm : xs.Perm ys) (s r : Int)
    (h : check s r xs = true) : check s r ys = true := by
  obtain ⟨hr, bounds, pairs⟩ := (check_iff s r xs).mp h
  apply (check_iff s r ys).mpr
  refine ⟨hr, fun p hp => bounds p (perm.mem_iff.mpr hp), perm.pairwise pairs ?_⟩
  intro p q hpq
  unfold separated
  rw [sqDist_comm]
  exact hpq

theorem optimal_iff (ps : List Point) :
    check 4 1 ps = true ∧ ps.length = 4 ↔ ps.Perm corners :=
  ⟨fun h => unique_four h.1 h.2, fun p => ⟨reorder p.symm 4 1 four, p.length_eq⟩⟩

end Packing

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

def box (p : Point) : Bool × Bool :=
  (decide (p.1 = 3), decide (p.2 = 3))

private theorem small_square (x : Int) (h : -1 ≤ x ∧ x ≤ 1) : x^2 ≤ 1 := by
  have cases : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

theorem box_ne {p q : Point} (hp : inside 4 1 p = true)
    (hq : inside 4 1 q = true) (h : separated 1 p q) : box p ≠ box q := by
  intro eq
  simp [box] at eq
  simp only [inside, decide_eq_true_eq] at hp hq
  have a := small_square (p.1 - q.1) (by omega)
  have b := small_square (p.2 - q.2) (by omega)
  change 4 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2 at h
  omega

theorem distinct_boxes {ps : List Point} (h : valid 4 1 ps) :
    (ps.map box).Nodup := by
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
    exact box_ne bounds.1 (bounds.2 q hq) (pairs.1 q hq) eq.symm

theorem capacity {α : Type} [DecidableEq α] {xs : List α}
    (nd : xs.Nodup) (ys : List α) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; exact fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    have bound := ih tail _ rest
    rw [List.length_erase_of_mem mem] at bound
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem upper_four {ps : List Point} (h : check 4 1 ps = true) : ps.length ≤ 4 := by
  let boxes := [(false,false),(false,true),(true,false),(true,true)]
  have all : ps.map box ⊆ boxes := by
    rintro ⟨a,b⟩ _
    cases a <;> cases b <;> decide
  have bound := capacity (distinct_boxes ((check_iff 4 1 ps).mp h)) boxes all
  rw [List.length_map] at bound
  exact bound

theorem optimum_four :
    (∃ ps, check 4 1 ps = true ∧ ps.length = 4) ∧
    ∀ ps, check 4 1 ps = true → ps.length ≤ 4 :=
  ⟨⟨_, four, rfl⟩, fun _ h => upper_four h⟩

end Packing

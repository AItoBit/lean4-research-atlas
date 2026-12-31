import Std.Data.HashMap.Lemmas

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

def cells (rows : List Nat) (n : Nat) : List (Nat × Nat) :=
  rows.flatMap fun i => (List.range n).map fun j => (i,j)

theorem cells_mem (rows : List Nat) (n i j : Nat) :
    (i,j) ∈ cells rows n ↔ i ∈ rows ∧ j < n := by
  simp [cells]

theorem cells_count (rows : List Nat) (n : Nat) :
    (cells rows n).length = rows.length * n := by
  induction rows with
  | nil => simp [cells]
  | cons i rows ih =>
    rw [List.length_cons,Nat.succ_mul]
    unfold cells at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_range,Nat.add_comm]

theorem cells_unique {rows : List Nat} (h : rows.Nodup) (n : Nat) :
    (cells rows n).Nodup := by
  induction rows with
  | nil => simp [cells]
  | cons i rows ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    change List.Pairwise (· ≠ ·) (((List.range n).map fun j => (i,j)) ++ cells rows n)
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,ih tail,?_⟩
    · exact (List.nodup_range (n:=n)).imp fun h e => h (congrArg Prod.snd e)
    · intro a ha b hb eq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      subst b
      exact fresh ((cells_mem _ _ _ _).mp hb).1

def tile (p : Point) : Nat × Nat :=
  ((p.1-1).toNat / 2,(p.2-1).toNat / 2)

theorem tile_distinct {p q : Point} (hp : 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hq : 1 ≤ q.1 ∧ 1 ≤ q.2) (h : separated 1 p q) : tile p ≠ tile q := by
  intro eq
  simp only [tile,Prod.mk.injEq] at eq
  have x := small_square (p.1-q.1) (by omega)
  have y := small_square (p.2-q.2) (by omega)
  change 4 ≤ (p.1-q.1)^2 + (p.2-q.2)^2 at h
  omega

theorem tile_unique {s : Int} {ps : List Point} (h : valid s 1 ps) :
    (ps.map tile).Nodup := by
  apply List.pairwise_map.mpr
  apply h.2.2.imp_of_mem
  intro p q hp hq sep
  have a := h.2.1 p hp
  have b := h.2.1 q hq
  simp only [inside,decide_eq_true_eq] at a b
  exact tile_distinct ⟨a.1,a.2.2.1⟩ ⟨b.1,b.2.2.1⟩ sep

theorem tile_bound {n : Nat} {s : Int} (hs : s ≤ 2*(n:Int)+1)
    {ps : List Point} (h : check s 1 ps = true) :
    ps.length < n*n ∨ (ps.map tile).Perm (cells (List.range n) n) := by
  have sub : ps.map tile ⊆ cells (List.range n) n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have b := bounded h p hp
    simp only [inside,decide_eq_true_eq] at b
    rw [tile,cells_mem,List.mem_range]
    omega
  have r := capacity_cases (tile_unique ((check_iff _ _ _).mp h)) _ sub
  simpa only [List.length_map,cells_count,List.length_range] using r

theorem unit_upper {n : Nat} {s : Int} (hs : s ≤ 2*(n:Int)+1)
    {ps : List Point} (h : check s 1 ps = true) : ps.length ≤ n*n := by
  rcases tile_bound hs h with lt | perm
  · exact Nat.le_of_lt lt
  · simpa [cells_count] using Nat.le_of_eq perm.length_eq

theorem square_lower (x : Int) (a : Int) (ha : 0 ≤ a)
    (h : x ≤ -a ∨ a ≤ x) : a*a ≤ x^2 := by
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  rcases h with neg | pos
  · have le : a ≤ -x := by omega
    have r := Int.le_trans (Int.mul_le_mul_of_nonneg_left le ha)
      (Int.mul_le_mul_of_nonneg_right le (by omega))
    simpa [Int.neg_mul,Int.mul_neg] using r
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left pos ha)
      (Int.mul_le_mul_of_nonneg_right pos (by omega))

def oddCenter (c : Nat × Nat) : Point :=
  (2*(c.1:Int)+1,2*(c.2:Int)+1)

theorem odd_separated {a b : Nat × Nat} (h : a ≠ b) :
    separated 1 (oddCenter a) (oddCenter b) := by
  let x := (oddCenter a).1 - (oddCenter b).1
  let y := (oddCenter a).2 - (oddCenter b).2
  change 4 ≤ x^2 + y^2
  have hx := square_lower x 0 (by decide) (by omega)
  have hy := square_lower y 0 (by decide) (by omega)
  by_cases e : a.1 = b.1
  · have ne : a.2 ≠ b.2 := fun eq => h (Prod.ext e eq)
    have r := square_lower y 2 (by decide) (by simp only [y,oddCenter]; omega)
    omega
  · have r := square_lower x 2 (by decide) (by simp only [x,oddCenter]; omega)
    omega

def unitGrid (n : Nat) := (cells (List.range n) n).map oddCenter

theorem grid_count (n : Nat) : (unitGrid n).length = n*n := by
  simp [unitGrid,cells_count]

theorem grid_fits {n : Nat} {s : Int} (hs : 2*(n:Int) ≤ s) :
    check s 1 (unitGrid n) = true := by
  apply (check_iff _ _ _).mpr
  refine ⟨by decide,?_,List.pairwise_map.mpr ((cells_unique List.nodup_range n).imp odd_separated)⟩
  intro p hp
  obtain ⟨⟨i,j⟩,mem,rfl⟩ := List.mem_map.mp hp
  rw [cells_mem,List.mem_range] at mem
  simp only [inside,oddCenter,decide_eq_true_eq]
  omega

theorem unit_optimum (s : Int) (hs : 0 ≤ s) :
    let n := s.toNat / 2
    check s 1 (unitGrid n) = true ∧ (unitGrid n).length = n*n ∧
      ∀ ps, check s 1 ps = true → ps.length ≤ n*n := by
  dsimp only
  exact ⟨grid_fits (by omega),grid_count _,fun _ ok => unit_upper (by omega) ok⟩

def axisBin (k : Nat) (x : Int) : Nat :=
  if x ≤ 2*(k:Int)+1 then (x-1).toNat / 2 else x.toNat / 2

theorem axis_range {n k : Nat} {x : Int} (lo : 1 ≤ x) (hi : x+1 ≤ 2*(n:Int)) :
    axisBin k x < n := by
  unfold axisBin
  split <;> omega

theorem axis_singleton {k : Nat} {x : Int} (lo : 1 ≤ x) (eq : axisBin k x = k) :
    x = 2*(k:Int)+1 := by
  unfold axisBin at eq
  split at eq <;> omega

theorem axis_close {k : Nat} {x y : Int} (lx : 1 ≤ x) (ly : 1 ≤ y)
    (eq : axisBin k x = axisBin k y) : -1 ≤ x-y ∧ x-y ≤ 1 := by
  unfold axisBin at eq
  split at eq <;> split at eq <;> omega

def focusedTile (c : Nat × Nat) (p : Point) :=
  (axisBin c.1 p.1,axisBin c.2 p.2)

theorem focused_unique {s : Int} {ps : List Point} (h : valid s 1 ps) (c : Nat × Nat) :
    (ps.map (focusedTile c)).Nodup := by
  apply List.pairwise_map.mpr
  apply h.2.2.imp_of_mem
  intro p q hp hq sep eq
  have a := h.2.1 p hp
  have b := h.2.1 q hq
  simp only [inside,decide_eq_true_eq] at a b
  simp only [focusedTile,Prod.mk.injEq] at eq
  have x := small_square _ (axis_close a.1 b.1 eq.1)
  have y := small_square _ (axis_close a.2.2.1 b.2.2.1 eq.2)
  change 4 ≤ (p.1-q.1)^2 + (p.2-q.2)^2 at sep
  omega

theorem focused_full {n : Nat} {ps : List Point} (h : check (2*(n:Int)) 1 ps = true)
    (len : ps.length = n*n) (c : Nat × Nat) :
    (ps.map (focusedTile c)).Perm (cells (List.range n) n) := by
  have sub : ps.map (focusedTile c) ⊆ cells (List.range n) n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have b := bounded h p hp
    simp only [inside,decide_eq_true_eq] at b
    rw [focusedTile,cells_mem,List.mem_range]
    exact ⟨axis_range b.1 b.2.1,axis_range b.2.2.1 b.2.2.2⟩
  apply (capacity_cases (focused_unique ((check_iff _ _ _).mp h) c) _ sub).resolve_left
  simp [cells_count,len]

theorem forced_odd {n : Nat} {ps : List Point} (h : check (2*(n:Int)) 1 ps = true)
    (len : ps.length = n*n) {c : Nat × Nat} (hc : c ∈ cells (List.range n) n) :
    oddCenter c ∈ ps := by
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp ((focused_full h len c).mem_iff.mpr hc)
  have b := bounded h p hp
  simp only [inside,decide_eq_true_eq] at b
  have e : p = oddCenter c := Prod.ext (axis_singleton b.1 (congrArg Prod.fst eq))
    (axis_singleton b.2.2.1 (congrArg Prod.snd eq))
  exact e ▸ hp

theorem even_optimal_iff (n : Nat) (ps : List Point) :
    check (2*(n:Int)) 1 ps = true ∧ ps.length = n*n ↔ ps.Perm (unitGrid n) := by
  constructor
  · rintro ⟨h,len⟩
    have sub : unitGrid n ⊆ ps := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      exact forced_odd h len hc
    have nd : (unitGrid n).Nodup := by
      apply List.pairwise_map.mpr
      apply (cells_unique List.nodup_range n).imp
      intro a b ne eq
      simp only [oddCenter,Prod.mk.injEq] at eq
      exact ne (Prod.ext (by omega) (by omega))
    exact ((capacity_cases nd ps sub).resolve_left (by simp [grid_count,len])).symm
  · intro perm
    exact ⟨reorder perm.symm _ _ (grid_fits (by omega)),perm.length_eq.trans (grid_count n)⟩

def translate (d : Point) (p : Point) : Point := (p.1+d.1,p.2+d.2)

theorem translate_dist (d p q : Point) :
    sqDist (translate d p) (translate d q) = sqDist p q := by
  simp only [sqDist,translate]
  rw [show p.1+d.1-(q.1+d.1) = p.1-q.1 by omega,
      show p.2+d.2-(q.2+d.2) = p.2-q.2 by omega]

theorem translate_check {s t r : Int} {ps : List Point} (h : check s r ps = true)
    (d : Point) (dx : 0 ≤ d.1 ∧ s+d.1 ≤ t) (dy : 0 ≤ d.2 ∧ s+d.2 ≤ t) :
    check t r (ps.map (translate d)) = true := by
  obtain ⟨hr,bounds,pairs⟩ := (check_iff _ _ _).mp h
  apply (check_iff _ _ _).mpr
  refine ⟨hr,?_,List.pairwise_map.mpr ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have b := bounds q hq
    simp only [inside,translate,decide_eq_true_eq] at b ⊢
    omega
  · apply pairs.imp
    intro p q sep
    unfold separated
    rw [translate_dist]
    exact sep

theorem odd_nonunique {n : Nat} (hn : 0 < n) :
    ∃ ps, check (2*(n:Int)+1) 1 ps = true ∧ ps.length = n*n ∧ ¬ ps.Perm (unitGrid n) := by
  refine ⟨(unitGrid n).map (translate (1,1)),?_,by simp [grid_count],?_⟩
  · exact translate_check (s:=2*(n:Int)) (grid_fits (by omega)) _
      (by simp) (by simp)
  · intro perm
    have origin : (1,1) ∈ unitGrid n := by
      apply List.mem_map.mpr
      exact ⟨(0,0),by simp [cells_mem,hn],rfl⟩
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (perm.mem_iff.mpr origin)
    have b := bounded (grid_fits (n:=n) (s:=2*(n:Int)) (by omega)) p hp
    simp only [inside,decide_eq_true_eq,translate,Prod.mk.injEq] at b e
    omega

theorem rigidity_iff (s : Int) (hs : 0 ≤ s) :
    (∀ ps, check s 1 ps = true → ps.length = (s.toNat/2)*(s.toNat/2) →
      ps.Perm (unitGrid (s.toNat/2))) ↔ s = 1 ∨ s % 2 = 0 := by
  constructor
  · intro all
    by_cases h : s = 1 ∨ s % 2 = 0
    · exact h
    · obtain ⟨ps,ok,len,ne⟩ := odd_nonunique (n:=s.toNat/2) (by omega)
      rw [show 2*((s.toNat/2:Nat):Int)+1 = s by omega] at ok
      exact False.elim (ne (all ps ok len))
  · rintro (rfl | even) ps ok len
    · have h : ps = [] := List.eq_nil_of_length_eq_zero len
      subst ps
      exact List.Perm.refl []
    · apply (even_optimal_iff _ _).mp
      exact ⟨by rw [show 2*((s.toNat/2:Nat):Int) = s by omega]; exact ok,len⟩

theorem unit_gap (p q : Point) :
    separated 1 p q ↔ p.1+2 ≤ q.1 ∨ q.1+2 ≤ p.1 ∨ p.2+2 ≤ q.2 ∨ q.2+2 ≤ p.2 := by
  change 4 ≤ (p.1-q.1)^2 + (p.2-q.2)^2 ↔ _
  constructor
  · intro h
    by_cases x : -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1
    · by_cases y : -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1
      · have a := small_square _ x
        have b := small_square _ y
        omega
      · omega
    · omega
  · intro h
    have a := square_lower (p.1-q.1) 0 (by decide) (by omega)
    have b := square_lower (p.2-q.2) 0 (by decide) (by omega)
    by_cases x : p.1+2 ≤ q.1 ∨ q.1+2 ≤ p.1
    · have r := square_lower (p.1-q.1) 2 (by decide) (by omega)
      omega
    · have r := square_lower (p.2-q.2) 2 (by decide) (by omega)
      omega

def options (c : Nat × Nat) : List Point :=
  let x := 2*(c.1:Int)+1
  let y := 2*(c.2:Int)+1
  [(x,y),(x,y+1),(x+1,y),(x+1,y+1)]

theorem options_spec (c : Nat × Nat) (p : Point) :
    p ∈ options c ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ tile p = c := by
  rcases c with ⟨i,j⟩
  rcases p with ⟨x,y⟩
  simp only [options,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,tile]
  simp only [or_false]; constructor <;> intro h <;> omega

theorem options_unique (c : Nat × Nat) : (options c).Nodup := by
  simp [options,List.nodup_cons] <;> omega

def extendTile (s : Int) (c : Nat × Nat) (ps : List Point) :=
  ((options c).filter fun p => inside s 1 p &&
    ps.all (fun q => decide ((2*1:Int)^2 ≤ sqDist p q))).map fun p => p :: ps

def enumerateTiles (s : Int) : List (Nat × Nat) → List (List Point)
  | [] => [[]]
  | c :: cs => (enumerateTiles s cs).flatMap (extendTile s c)

theorem extend_spec (s : Int) (c : Nat × Nat) (ps : List Point) (p : Point)
    (qs : List Point) :
    p :: qs ∈ extendTile s c ps ↔ qs = ps ∧ tile p = c ∧ inside s 1 p = true ∧
      ∀ q ∈ ps, (2*1:Int)^2 ≤ sqDist p q := by
  simp only [extendTile,List.mem_map,List.mem_filter,options_spec,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq,List.cons.injEq]
  constructor
  · rintro ⟨a,⟨⟨_,_,eq⟩,b,r⟩,rfl,rfl⟩
    exact ⟨rfl,eq,b,r⟩
  · rintro ⟨rfl,eq,b,r⟩
    have h := b
    simp only [inside,decide_eq_true_eq] at h
    exact ⟨p,⟨⟨h.1,h.2.2.1,eq⟩,b,r⟩,rfl,rfl⟩

theorem enumerate_spec (s : Int) (cs : List (Nat × Nat)) (ps : List Point) :
    ps ∈ enumerateTiles s cs ↔ check s 1 ps = true ∧ ps.map tile = cs := by
  induction cs generalizing ps with
  | nil => cases ps <;> simp [enumerateTiles,check]
  | cons c cs ih =>
    cases ps with
    | nil => simp [enumerateTiles,extendTile]
    | cons p ps =>
      simp only [enumerateTiles,List.mem_flatMap,ih,extend_spec,check,Bool.and_eq_true,
        List.all_eq_true,decide_eq_true_eq,List.map_cons,List.cons.injEq]
      constructor
      · rintro ⟨_,⟨ok,m⟩,rfl,t,b,r⟩
        exact ⟨⟨⟨b,r⟩,ok⟩,t,m⟩
      · rintro ⟨⟨⟨b,r⟩,ok⟩,t,m⟩
        exact ⟨ps,⟨ok,m⟩,rfl,t,b,r⟩

theorem extend_unique (s : Int) (c : Nat × Nat) (ps : List Point) :
    (extendTile s c ps).Nodup := by
  unfold extendTile
  apply List.pairwise_map.mpr
  apply ((options_unique c).filter _).imp
  intro a b ne eq
  exact ne (List.cons.inj eq).1

theorem extend_tail {s : Int} {c : Nat × Nat} {ps qs : List Point}
    (h : qs ∈ extendTile s c ps) : qs.tail = ps := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem batch_unique (s : Int) (c : Nat × Nat) {ls : List (List Point)}
    (h : ls.Nodup) : (ls.flatMap (extendTile s c)).Nodup := by
  induction ls with
  | nil => simp
  | cons ps ls ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨extend_unique _ _ _,ih tail,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨qs,hq,mem⟩ := List.mem_flatMap.mp hb
    have e := (extend_tail ha).symm.trans (extend_tail mem)
    exact fresh (e.symm ▸ hq)

theorem enumerate_unique (s : Int) (cs : List (Nat × Nat)) :
    (enumerateTiles s cs).Nodup := by
  induction cs with
  | nil => simp [enumerateTiles]
  | cons c cs ih => exact batch_unique s c ih

theorem sort_tiles {ps : List Point} {cs : List (Nat × Nat)}
    (h : (ps.map tile).Perm cs) : ∃ qs, ps.Perm qs ∧ qs.map tile = cs := by
  induction cs generalizing ps with
  | nil =>
    have e := h.length_eq
    simp at e
    subst ps
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons c cs ih =>
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (h.mem_iff.mpr (by simp : c ∈ c :: cs))
    subst c
    have perm := List.perm_cons_erase hp
    have t := ((perm.map tile).symm.trans h).cons_inv
    obtain ⟨qs,r,m⟩ := ih t
    exact ⟨p :: qs,perm.trans (r.cons p),by simp [m]⟩

theorem canonical_eq {ps qs : List Point} (h : ps.Perm qs)
    (m : ps.map tile = qs.map tile) (nd : (ps.map tile).Nodup) : ps = qs := by
  induction ps generalizing qs with
  | nil => simpa using h.length_eq.symm
  | cons p ps ih =>
    cases qs with
    | nil => simp at m
    | cons q qs =>
      obtain ⟨e,t⟩ := List.cons.inj m
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have eq : q = p := by
        rcases List.mem_cons.mp (h.mem_iff.mpr (by simp : q ∈ q :: qs)) with eq | mem
        · exact eq
        · exact False.elim (fresh (List.mem_map.mpr ⟨q,mem,e.symm⟩))
      subst q
      rw [ih h.cons_inv t tail]

def optima (n : Nat) := enumerateTiles (2*(n:Int)+1) (cells (List.range n) n)

theorem optima_complete (n : Nat) (ps : List Point) :
    check (2*(n:Int)+1) 1 ps = true ∧ ps.length = n*n ↔
      ∃ qs ∈ optima n, ps.Perm qs := by
  constructor
  · rintro ⟨ok,len⟩
    have perm := (tile_bound (n:=n) (Int.le_refl _) ok).resolve_left (by omega)
    obtain ⟨qs,r,m⟩ := sort_tiles perm
    exact ⟨qs,(enumerate_spec _ _ _).mpr ⟨reorder r _ _ ok,m⟩,r⟩
  · rintro ⟨qs,mem,r⟩
    obtain ⟨ok,m⟩ := (enumerate_spec _ _ _).mp mem
    refine ⟨reorder r.symm _ _ ok,r.length_eq.trans ?_⟩
    simpa [cells_count] using congrArg List.length m

theorem optima_canonical {n : Nat} {ps qs : List Point} (a : ps ∈ optima n)
    (b : qs ∈ optima n) (r : ps.Perm qs) : ps = qs := by
  obtain ⟨ok,m⟩ := (enumerate_spec _ _ _).mp a
  exact canonical_eq r (m.trans ((enumerate_spec _ _ _).mp b).2.symm)
    (tile_unique ((check_iff _ _ _).mp ok))

theorem count_three : (optima 1).length = 4 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem count_five : (optima 2).length = 79 := by decide +kernel

def nearRow (i : Nat) (ps : List Point) :=
  ps.filter fun p => decide (p.1 ≤ 2*(i:Int)+3)

theorem nearRow_nested {i j : Nat} (h : i ≤ j) (ps : List Point) :
    nearRow i (nearRow j ps) = nearRow i ps := by
  unfold nearRow
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem nearRow_cons {i j : Nat} (h : i ≤ j) (p : Point) (ps : List Point) :
    nearRow i (p :: nearRow j ps) = nearRow i (p :: ps) := by
  have eq := nearRow_nested h ps
  unfold nearRow at *
  simp only [List.filter_cons,eq]

theorem far_safe {c : Nat × Nat} {p q : Point} (hp : p ∈ options c)
    (hq : 2*(c.1:Int)+3 < q.1) : separated 1 p q := by
  obtain ⟨lo,_,eq⟩ := (options_spec _ _).mp hp
  have x := congrArg Prod.fst eq
  simp only [tile] at x
  exact (unit_gap p q).mpr (Or.inl (by omega))

def allowed (s : Int) (ps : List Point) (p : Point) :=
  inside s 1 p && ps.all (fun q => decide ((2*1:Int)^2 ≤ sqDist p q))

theorem allowed_near (s : Int) (ps : List Point) {c : Nat × Nat} {p : Point}
    (hp : p ∈ options c) :
    allowed s (nearRow c.1 ps) p = allowed s ps p := by
  apply Bool.eq_iff_iff.mpr; simp only [allowed,Bool.and_eq_true,List.all_eq_true,
    nearRow,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    intro q hq
    by_cases close : q.1 ≤ 2*(c.1:Int)+3
    · exact h q ⟨hq,close⟩
    · exact far_safe hp (by omega)
  · exact fun ⟨b,h⟩ => ⟨b,fun q hq => h q hq.1⟩

def totalWeight {α : Type} (ls : List α) (w : α → Nat) :=
  ls.foldr (fun a n => w a + n) 0

theorem weight_append {α : Type} (xs ys : List α) (w : α → Nat) :
    totalWeight (xs ++ ys) w = totalWeight xs w + totalWeight ys w := by
  induction xs with
  | nil => simp [totalWeight]
  | cons a xs ih =>
    unfold totalWeight at *
    simp only [List.cons_append,List.foldr_cons,ih,Nat.add_assoc]

theorem weight_flat {α β : Type} (xs : List α) (f : α → List β) (w : β → Nat) :
    totalWeight (xs.flatMap f) w = totalWeight xs (fun a => totalWeight (f a) w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,weight_append,ih]
    rfl

theorem weight_map {α β : Type} (xs : List α) (f : α → β) (w : β → Nat) :
    totalWeight (xs.map f) w = totalWeight xs (fun a => w (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold totalWeight at *
    simp only [List.map_cons,List.foldr_cons,ih]

theorem weight_one {α : Type} (xs : List α) :
    totalWeight xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold totalWeight at *
    simp only [List.foldr_cons,List.length_cons,ih]; omega

def LocalWeight (i : Nat) (w : List Point → Nat) : Prop :=
  ∀ ps, w (nearRow i ps) = w ps

theorem local_mono {i j : Nat} {w : List Point → Nat}
    (hw : LocalWeight i w) (h : i ≤ j) : LocalWeight j w := by
  intro ps
  exact (hw _).symm.trans (by rw [nearRow_nested h,hw ps])

def advance (s : Int) (c : Nat × Nat) (w : List Point → Nat) (ps : List Point) :=
  totalWeight (extendTile s c (nearRow c.1 ps)) w

theorem advance_exact (s : Int) (c : Nat × Nat) {w : List Point → Nat}
    (hw : LocalWeight c.1 w) (ps : List Point) :
    advance s c w ps = totalWeight (extendTile s c ps) w := by
  change totalWeight (((options c).filter (allowed s (nearRow c.1 ps))).map
    (fun p => p :: nearRow c.1 ps)) w =
    totalWeight (((options c).filter (allowed s ps)).map (fun p => p :: ps)) w
  rw [weight_map,weight_map,List.filter_congr (fun _ hp => allowed_near s ps hp)]
  congr 1
  funext p
  exact (hw _).symm.trans (by rw [nearRow_cons (Nat.le_refl _),hw])

theorem advance_local (s : Int) (c : Nat × Nat) (w : List Point → Nat) :
    LocalWeight c.1 (advance s c w) := by
  intro ps
  unfold advance
  rw [nearRow_nested (Nat.le_refl _)]

def orderedRows (cs : List (Nat × Nat)) :=
  cs.Pairwise fun a b => a.1 ≤ b.1

theorem cells_ordered (n : Nat) : orderedRows (cells (List.range n) n) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (List.nodup_range (n:=n)).imp (fun _ => Nat.le_refl i)
  · suffices h : (List.range n).Pairwise (· ≤ ·) by
      apply h.imp
      intro i j le a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact le
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.pairwise_append]
      refine ⟨ih,by simp,?_⟩
      intro i hi j hj
      simp only [List.mem_range] at hi
      simp only [List.mem_singleton] at hj
      omega

def sweep (s : Int) (cs : List (Nat × Nat)) (w : List Point → Nat) :=
  cs.foldl (fun f c => advance s c f) w

theorem sweep_exact (s : Int) (cs : List (Nat × Nat)) (order : orderedRows cs)
    (w : List Point → Nat) (hw : ∀ c ∈ cs, LocalWeight c.1 w) :
    sweep s cs w [] = totalWeight (enumerateTiles s cs) w := by
  induction cs generalizing w with
  | nil => simp [sweep,enumerateTiles,totalWeight]
  | cons c cs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp order
    change sweep s cs (advance s c w) [] = _
    rw [ih tail _ (fun d hd => local_mono (advance_local _ _ _) (le d hd)),
      enumerateTiles,weight_flat]
    exact congrArg (totalWeight _) (funext (advance_exact s c (hw c (by simp))))

def sweepCount (n : Nat) :=
  sweep (2*(n:Int)+1) (cells (List.range n) n) (fun _ => 1) []

theorem sweep_count_eq (n : Nat) : sweepCount n = (optima n).length := by
  unfold sweepCount optima
  rw [sweep_exact _ _ (cells_ordered n) _ (fun _ _ _ => rfl),weight_one]

abbrev BoundaryMap := Std.HashMap (List Point) Nat

inductive SweepCache where
  | stop
  | layer (entries : BoundaryMap) (child : SweepCache)

def emptySweep : List (Nat × Nat) → SweepCache
  | [] => .stop
  | _ :: cs => .layer ∅ (emptySweep cs)

def cacheSize : SweepCache → Nat
  | .stop => 0
  | .layer entries child => entries.size + cacheSize child

def suffixCount (s : Int) (todo : List (Nat × Nat)) :=
  sweep s todo.reverse (fun _ => 1)

theorem suffix_step (s : Int) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    suffixCount s (c :: cs) = advance s c (suffixCount s cs) := by
  simp [suffixCount,sweep,List.foldl_append]

def agrees (m : BoundaryMap) (f : List Point → Nat) : Prop :=
  ∀ ps v, m[ps]? = some v → v = f ps

theorem agrees_insert {m : BoundaryMap} {f : List Point → Nat}
    (h : agrees m f) (ps : List Point) {v : Nat} (hv : v = f ps) :
    agrees (m.insert ps v) f := by
  intro qs u hu
  rw [Std.HashMap.getElem?_insert] at hu
  split at hu
  · next eq =>
      have e : ps = qs := eq_of_beq eq
      subst qs
      exact (Option.some.inj hu).symm.trans hv
  · exact h qs u hu

def soundCache (s : Int) : List (Nat × Nat) → SweepCache → Prop
  | [], .stop => True
  | c :: cs, .layer m child =>
      agrees m (suffixCount s (c :: cs)) ∧ soundCache s cs child
  | _, _ => False

theorem empty_sound (s : Int) (cs : List (Nat × Nat)) :
    soundCache s cs (emptySweep cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    rw [emptySweep,soundCache]
    exact ⟨by intro ps v h; simp at h,ih⟩

abbrev Counter := List Point → SweepCache → Nat × SweepCache

def sumBranches (run : Counter) : List (List Point) → SweepCache → Nat × SweepCache
  | [], cache => (0,cache)
  | ps :: rest, cache =>
      let (x,next) := run ps cache
      let (y,last) := sumBranches run rest next
      (x+y,last)

def correctCounter (s : Int) (cs : List (Nat × Nat)) (run : Counter) : Prop :=
  ∀ ps cache, soundCache s cs cache →
    (run ps cache).1 = suffixCount s cs ps ∧ soundCache s cs (run ps cache).2

theorem sumBranches_correct {s : Int} {cs : List (Nat × Nat)} {run : Counter}
    (ok : correctCounter s cs run) (ls : List (List Point)) (cache : SweepCache)
    (h : soundCache s cs cache) :
    (sumBranches run ls cache).1 = totalWeight ls (suffixCount s cs) ∧
      soundCache s cs (sumBranches run ls cache).2 := by
  induction ls generalizing cache with
  | nil => exact ⟨rfl,h⟩
  | cons ps rest ih =>
    obtain ⟨x,hx⟩ := ok ps cache h
    obtain ⟨y,hy⟩ := ih _ hx
    exact ⟨(congrArg (· + _) x).trans (congrArg (_ + ·) y),hy⟩

def memoSweep (s : Int) : List (Nat × Nat) → Counter
  | [], _, cache => (1,cache)
  | _ :: _, _, .stop => (0,.stop)
  | c :: cs, ps, .layer m child =>
      let key := nearRow c.1 ps
      match m[key]? with
      | some v => (v,.layer m child)
      | none =>
          let (v,next) := sumBranches (memoSweep s cs) (extendTile s c key) child
          (v,.layer (m.insert key v) next)

theorem suffix_local (s : Int) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    LocalWeight c.1 (suffixCount s (c :: cs)) := by
  rw [suffix_step]
  exact advance_local _ _ _

theorem memo_correct (s : Int) (cs : List (Nat × Nat)) :
    correctCounter s cs (memoSweep s cs) := by
  induction cs with
  | nil => intro ps cache h; exact ⟨rfl,h⟩
  | cons c cs ih =>
    intro ps cache h
    cases cache with
    | stop => exact False.elim h
    | layer m child =>
      rw [soundCache] at h
      have loc := suffix_local s c cs ps
      cases lookup : m[nearRow c.1 ps]? with
      | some v =>
        simp only [memoSweep,lookup,soundCache]
        exact ⟨(h.1 _ _ lookup).trans loc,h⟩
      | none =>
        obtain ⟨eq,next⟩ := sumBranches_correct ih (extendTile s c (nearRow c.1 ps)) child h.2
        rw [show totalWeight (extendTile s c (nearRow c.1 ps)) (suffixCount s cs) =
          suffixCount s (c :: cs) ps by rw [suffix_step]; rfl] at eq
        simp only [memoSweep,lookup,soundCache]
        exact ⟨eq,agrees_insert h.1 _ (eq.trans loc.symm),next⟩

def memoRun (n : Nat) :=
  let todo := (cells (List.range n) n).reverse
  memoSweep (2*(n:Int)+1) todo [] (emptySweep todo)

theorem memo_count_eq (n : Nat) : (memoRun n).1 = (optima n).length := by
  rw [← sweep_count_eq]
  unfold memoRun
  have r := (memo_correct (2*(n:Int)+1) (cells (List.range n) n).reverse []
    _ (empty_sound _ _)).1
  simpa only [suffixCount,List.reverse_reverse,sweepCount] using r

theorem memo_same_boundary (s : Int) (c : Nat × Nat) (cs : List (Nat × Nat))
    {ps qs : List Point} (e : nearRow c.1 ps = nearRow c.1 qs) (cache : SweepCache) :
    memoSweep s (c :: cs) ps cache = memoSweep s (c :: cs) qs cache := by
  cases cache <;> simp only [memoSweep,e]

theorem memo_repeat (s : Int) (cs : List (Nat × Nat)) (ps : List Point)
    (cache : SweepCache) :
    memoSweep s cs ps (memoSweep s cs ps cache).2 = memoSweep s cs ps cache := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases cache with
    | stop => rfl
    | layer m child =>
      cases lookup : m[nearRow c.1 ps]? with
      | some v => simp only [memoSweep,lookup]
      | none => simp [memoSweep,lookup,Std.HashMap.getElem?_insert]

theorem memo_warm (n : Nat) :
    memoSweep (2*(n:Int)+1) (cells (List.range n) n).reverse [] (memoRun n).2 =
      ((optima n).length,(memoRun n).2) := by
  rw [← memo_count_eq]
  exact memo_repeat _ _ _ _

abbrev Domains := List (List Point)

def domains (s : Int) (todo : List (Nat × Nat)) (ps : List Point) : Domains :=
  todo.map fun c => (options c).filter (allowed s ps)

def restrictAfter (p : Point) (ds : Domains) : Domains :=
  ds.map fun xs => xs.filter fun q => decide ((2*1:Int)^2 ≤ sqDist q p)

theorem domains_cons (s : Int) (todo : List (Nat × Nat)) (ps : List Point) (p : Point) :
    domains s todo (p :: ps) = restrictAfter p (domains s todo ps) := by
  unfold domains restrictAfter
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply,List.filter_filter]
  apply List.filter_congr
  intro q _
  simp only [allowed,List.all_cons,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem domains_near (s : Int) (cs : List (Nat × Nat)) (i : Nat)
    (bound : ∀ c ∈ cs, c.1 ≤ i) (ps : List Point) :
    domains s cs (nearRow i ps) = domains s cs ps := by
  apply List.map_congr_left
  intro c hc
  apply List.filter_congr
  intro p hp
  rw [← allowed_near s (nearRow i ps) hp,nearRow_nested (bound c hc),allowed_near s ps hp]

def domainCount : Domains → Nat
  | [] => 1
  | xs :: rest => totalWeight xs (fun p => domainCount (restrictAfter p rest))
termination_by ds => ds.length
decreasing_by simp [restrictAfter]

theorem weight_congr {α : Type} (xs : List α) {f g : α → Nat}
    (eq : ∀ x ∈ xs, f x = g x) : totalWeight xs f = totalWeight xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := eq x (by simp)
    have t := ih (fun a ha => eq a (by simp [ha]))
    unfold totalWeight at *
    rw [List.foldr_cons,List.foldr_cons,e,t]

def descendingRows (cs : List (Nat × Nat)) :=
  cs.Pairwise fun a b => b.1 ≤ a.1

theorem domain_suffix (s : Int) (cs : List (Nat × Nat)) (order : descendingRows cs)
    (ps : List Point) : domainCount (domains s cs ps) = suffixCount s cs ps := by
  induction cs generalizing ps with
  | nil => simp [domains,domainCount,suffixCount,sweep]
  | cons c cs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp order
    rw [suffix_step]
    change domainCount (((options c).filter (allowed s ps)) :: domains s cs ps) =
      totalWeight (((options c).filter (allowed s (nearRow c.1 ps))).map
        (fun p => p :: nearRow c.1 ps)) (suffixCount s cs)
    rw [domainCount,weight_map,List.filter_congr (l:=options c)
      (p:=allowed s (nearRow c.1 ps)) (fun _ hp => allowed_near s ps hp)]
    apply weight_congr
    intro p _
    rw [← domains_near s cs c.1 le ps,← domains_cons,ih tail]

theorem domains_equivalent (s : Int) (cs : List (Nat × Nat)) (order : descendingRows cs)
    {ps qs : List Point} (same : domains s cs ps = domains s cs qs) :
    suffixCount s cs ps = suffixCount s cs qs := by
  rw [← domain_suffix s cs order,← domain_suffix s cs order,same]

theorem initial_descending (n : Nat) :
    descendingRows (cells (List.range n) n).reverse :=
  List.pairwise_reverse.mpr (cells_ordered n)

def initialDomains (n : Nat) :=
  domains (2*(n:Int)+1) (cells (List.range n) n).reverse []

theorem domain_count_eq (n : Nat) : domainCount (initialDomains n) = (optima n).length := by
  rw [initialDomains,domain_suffix _ _ (initial_descending n),← sweep_count_eq]
  simp [suffixCount,sweepCount]

theorem restrict_dead (p : Point) {ds : Domains} (h : [] ∈ ds) :
    [] ∈ restrictAfter p ds := by
  exact List.mem_map.mpr ⟨[],h,rfl⟩

theorem weight_zero {α : Type} (xs : List α) {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : totalWeight xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t := ih (fun a ha => h a (by simp [ha]))
    unfold totalWeight at *
    rw [List.foldr_cons,h x (by simp),t]

theorem domain_dead (ds : Domains) (h : [] ∈ ds) : domainCount ds = 0 := by
  cases ds with
  | nil => simp at h
  | cons xs rest =>
    rw [domainCount]
    rcases List.mem_cons.mp h with e | mem
    · subst xs; rfl
    · apply weight_zero
      intro p _
      exact domain_dead (restrictAfter p rest) (restrict_dead p mem)
termination_by ds.length
decreasing_by simp_all [restrictAfter]

def pruneCount : Domains → Nat
  | [] => 1
  | xs :: rest =>
    if rest.any List.isEmpty then 0
    else totalWeight xs (fun p => pruneCount (restrictAfter p rest))
termination_by ds => ds.length
decreasing_by simp [restrictAfter]

theorem prune_exact (ds : Domains) : pruneCount ds = domainCount ds := by
  cases ds with
  | nil => rw [pruneCount,domainCount]
  | cons xs rest =>
    rw [pruneCount]
    split
    · next dead =>
        obtain ⟨ys,hy,e⟩ := List.any_eq_true.mp dead
        have eq : ys = [] := by simpa using e
        subst ys
        exact (domain_dead _ (List.mem_cons_of_mem _ hy)).symm
    · rw [domainCount]
      apply weight_congr
      intro p _
      exact prune_exact (restrictAfter p rest)
termination_by ds.length
decreasing_by simp [restrictAfter]

theorem pruned_optima (n : Nat) : pruneCount (initialDomains n) = (optima n).length :=
  (prune_exact _).trans (domain_count_eq n)

theorem boundary_collision :
    nearRow 0 [(3,1)] ≠ nearRow 0 [(3,2)] ∧
    domains 5 [(0,0)] [(3,1)] = domains 5 [(0,0)] [(3,2)] ∧
    domains 5 [(0,0)] [(3,1)] = [[(1,1),(1,2)]] := by decide

abbrev DomainTable := Std.HashMap Domains Nat

def consistent (t : DomainTable) : Prop :=
  ∀ ds v, t[ds]? = some v → v = domainCount ds

theorem consistent_empty : consistent ∅ := by
  intro ds v h
  simp at h

theorem consistent_store {t : DomainTable} (h : consistent t) (ds : Domains)
    {v : Nat} (eq : v = domainCount ds) : consistent (t.insert ds v) := by
  intro es u get
  rw [Std.HashMap.getElem?_insert] at get
  split at get
  · next same =>
      have e : ds = es := eq_of_beq same
      subst es
      exact (Option.some.inj get).symm.trans eq
  · exact h es u get

abbrev DomainSolver := Domains → DomainTable → Nat × DomainTable

def collectChoices (solve : DomainSolver) (rest : Domains) :
    List Point → DomainTable → Nat × DomainTable
  | [], t => (0,t)
  | p :: ps, t =>
    let (a,t₁) := solve (restrictAfter p rest) t
    let (b,t₂) := collectChoices solve rest ps t₁
    (a+b,t₂)

def solvesThrough (k : Nat) (solve : DomainSolver) : Prop :=
  ∀ ds t, ds.length ≤ k → consistent t →
    (solve ds t).1 = domainCount ds ∧ consistent (solve ds t).2

theorem collect_correct {solve : DomainSolver} {k : Nat} (ok : solvesThrough k solve)
    (rest : Domains) (bound : rest.length ≤ k) (xs : List Point)
    (t : DomainTable) (ht : consistent t) :
    (collectChoices solve rest xs t).1 =
      totalWeight xs (fun p => domainCount (restrictAfter p rest)) ∧
    consistent (collectChoices solve rest xs t).2 := by
  induction xs generalizing t with
  | nil => exact ⟨rfl,ht⟩
  | cons p ps ih =>
    obtain ⟨a,ha⟩ := ok (restrictAfter p rest) t (by simpa [restrictAfter]) ht
    obtain ⟨b,hb⟩ := ih _ ha
    exact ⟨(congrArg (· + _) a).trans (congrArg (_ + ·) b),hb⟩

def cacheStep (solve : DomainSolver) (xs : List Point) (rest : Domains)
    (t : DomainTable) : Nat × DomainTable :=
  match t[xs :: rest]? with
  | some v => (v,t)
  | none =>
    if (xs :: rest).any List.isEmpty then (0,t)
    else
      let (v,t') := collectChoices solve rest xs t
      (v,t'.insert (xs :: rest) v)

def domainMemo : Nat → DomainSolver
  | 0, ds, t => (pruneCount ds,t)
  | _+1, [], t => (1,t)
  | k+1, xs :: rest, t => cacheStep (domainMemo k) xs rest t

theorem cacheStep_correct {k : Nat} {solve : DomainSolver} (ok : solvesThrough k solve)
    (xs : List Point) (rest : Domains) (bound : rest.length ≤ k)
    (t : DomainTable) (ht : consistent t) :
    (cacheStep solve xs rest t).1 = domainCount (xs :: rest) ∧
      consistent (cacheStep solve xs rest t).2 := by
  unfold cacheStep
  cases lookup : t[xs :: rest]? with
  | some v => exact ⟨ht _ _ lookup,ht⟩
  | none =>
    simp only
    split
    · next dead =>
        obtain ⟨ys,hy,e⟩ := List.any_eq_true.mp dead
        have eq : ys = [] := by simpa using e
        subst ys
        exact ⟨(domain_dead _ hy).symm,ht⟩
    · obtain ⟨val,next⟩ := collect_correct ok rest bound xs t ht
      rw [← show domainCount (xs :: rest) =
        totalWeight xs (fun p => domainCount (restrictAfter p rest)) by rw [domainCount]] at val
      exact ⟨val,consistent_store next _ val⟩

theorem domainMemo_correct (k : Nat) : solvesThrough k (domainMemo k) := by
  induction k with
  | zero =>
    intro ds t _ ht
    exact ⟨prune_exact ds,ht⟩
  | succ k ih =>
    intro ds t bound ht
    cases ds with
    | nil => exact ⟨by rw [domainMemo,domainCount],ht⟩
    | cons xs rest =>
      exact cacheStep_correct ih xs rest (by simpa using bound) t ht

def runDomains (ds : Domains) := domainMemo ds.length ds

theorem runDomains_correct (ds : Domains) {t : DomainTable} (ht : consistent t) :
    (runDomains ds t).1 = domainCount ds ∧ consistent (runDomains ds t).2 :=
  domainMemo_correct ds.length ds t (Nat.le_refl _) ht

def cachedDomains (n : Nat) := runDomains (initialDomains n) ∅

theorem cached_optima (n : Nat) : (cachedDomains n).1 = (optima n).length :=
  (runDomains_correct (initialDomains n) consistent_empty).1.trans (domain_count_eq n)

theorem cached_agreement (n : Nat) : (cachedDomains n).1 = (memoRun n).1 := by
  rw [cached_optima,memo_count_eq]

theorem runDomains_hit (xs : List Point) (rest : Domains) (t : DomainTable)
    {v : Nat} (h : t[xs :: rest]? = some v) :
    runDomains (xs :: rest) t = (v,t) := by
  simp only [runDomains,List.length_cons,domainMemo,cacheStep,h]

theorem runDomains_repeat (ds : Domains) (t : DomainTable) :
    runDomains ds (runDomains ds t).2 = runDomains ds t := by
  cases ds with
  | nil => rfl
  | cons xs rest =>
    cases get : t[xs :: rest]? with
    | some v => rw [runDomains_hit xs rest t get]; exact runDomains_hit xs rest t get
    | none =>
      by_cases dead : (xs :: rest).any List.isEmpty = true
      · simp only [runDomains,List.length_cons,domainMemo,cacheStep,get,if_pos dead]
      · simp only [runDomains,List.length_cons,domainMemo,cacheStep,get,if_neg dead]
        simp [Std.HashMap.getElem?_insert]

def countSeries : List Nat → DomainTable → List Nat × DomainTable
  | [], t => ([],t)
  | n :: ns, t =>
    let (a,t₁) := runDomains (initialDomains n) t
    let (tail,t₂) := countSeries ns t₁
    (a :: tail,t₂)

theorem series_correct (ns : List Nat) (t : DomainTable) (ht : consistent t) :
    (countSeries ns t).1 = ns.map (fun n => (optima n).length) ∧
    consistent (countSeries ns t).2 := by
  induction ns generalizing t with
  | nil => exact ⟨rfl,ht⟩
  | cons n ns ih =>
    obtain ⟨a,ha⟩ := runDomains_correct (initialDomains n) ht
    obtain ⟨tail,last⟩ := ih _ ha
    simp only [countSeries,List.map_cons,a,domain_count_eq,tail]
    exact ⟨trivial,last⟩

theorem series_append (xs ys : List Nat) (t : DomainTable) :
    countSeries (xs ++ ys) t =
      let a := countSeries xs t
      let b := countSeries ys a.2
      (a.1 ++ b.1,b.2) := by
  induction xs generalizing t with
  | nil => simp [countSeries]
  | cons n ns ih => simp only [List.cons_append,countSeries,ih]

def transformDomains (f : Point → Point) (ds : Domains) : Domains :=
  ds.map (List.map f)

def preservesDistance (f : Point → Point) : Prop :=
  ∀ p q, sqDist (f p) (f q) = sqDist p q

theorem transform_restrict {f : Point → Point} (hf : preservesDistance f)
    (p : Point) (ds : Domains) :
    restrictAfter (f p) (transformDomains f ds) =
      transformDomains f (restrictAfter p ds) := by
  unfold preservesDistance at hf
  unfold transformDomains restrictAfter
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro xs _
  simp only [Function.comp_apply,List.filter_map,Function.comp_def,hf]

theorem transform_count {f : Point → Point} (hf : preservesDistance f) (ds : Domains) :
    domainCount (transformDomains f ds) = domainCount ds := by
  cases ds with
  | nil => rfl
  | cons xs rest =>
    change domainCount (xs.map f :: transformDomains f rest) = _
    rw [domainCount,domainCount,weight_map]
    apply weight_congr
    intro p _
    rw [transform_restrict hf,transform_count hf (restrictAfter p rest)]
termination_by ds.length
decreasing_by simp_all [restrictAfter]

theorem swap_distance : preservesDistance Prod.swap := by
  intro p q
  exact Int.add_comm _ _

theorem reflect_distance : preservesDistance (fun p => (-p.1,p.2)) := by
  intro p q
  simp only [sqDist]
  rw [show -p.1 - -q.1 = -(p.1-q.1) by omega]
  simp [Int.pow_succ,Int.neg_mul_neg]

def shiftDomains (d : Point) := transformDomains (translate d)

theorem shift_count (d : Point) (ds : Domains) :
    domainCount (shiftDomains d ds) = domainCount ds :=
  transform_count (translate_dist d) ds

theorem shift_zero (ds : Domains) : shiftDomains (0,0) ds = ds := by
  have e : translate (0,0) = id := by funext p; simp [translate]
  simp [shiftDomains,transformDomains,e]

theorem shift_add (a b : Point) (ds : Domains) :
    shiftDomains b (shiftDomains a ds) = shiftDomains (a.1+b.1,a.2+b.2) ds := by
  unfold shiftDomains transformDomains
  rw [List.map_map]
  apply List.map_congr_left
  intro xs _
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro p _
  simp [translate,Int.add_assoc]

def anchor : Domains → Option Point
  | [] => none
  | [] :: ds => anchor ds
  | (p :: _) :: _ => some p

theorem anchor_shift (d : Point) (ds : Domains) :
    anchor (shiftDomains d ds) = (anchor ds).map (translate d) := by
  induction ds with
  | nil => rfl
  | cons xs rest ih =>
    cases xs with
    | nil => exact ih
    | cons => rfl

theorem no_anchor (ds : Domains) (h : anchor ds = none) (d : Point) :
    shiftDomains d ds = ds := by
  induction ds with
  | nil => rfl
  | cons xs rest ih =>
    cases xs with
    | nil => exact congrArg (List.cons []) (ih h)
    | cons => simp [anchor] at h

def offset (ds : Domains) : Point :=
  match anchor ds with
  | none => (0,0)
  | some p => (-p.1,-p.2)

def normalizeDomains (ds : Domains) := shiftDomains (offset ds) ds

theorem normalize_shift (d : Point) (ds : Domains) :
    normalizeDomains (shiftDomains d ds) = normalizeDomains ds := by
  by_cases h : anchor ds = none
  · rw [no_anchor ds h]
  unfold normalizeDomains offset
  rw [anchor_shift,shift_add]
  cases eq : anchor ds with
  | none => contradiction
  | some p =>
    simp only [Option.map_some,translate]
    congr 1
    exact Prod.ext (by dsimp [translate]; omega) (by dsimp [translate]; omega)

theorem normalize_twice (ds : Domains) :
    normalizeDomains (normalizeDomains ds) = normalizeDomains ds :=
  normalize_shift _ _

theorem recover_shift (ds : Domains) :
    shiftDomains (-(offset ds).1,-(offset ds).2) (normalizeDomains ds) = ds := by
  unfold normalizeDomains
  rw [shift_add]
  rw [show ((offset ds).1 + -(offset ds).1,(offset ds).2 + -(offset ds).2) = ((0,0) : Point) by exact Prod.ext (by dsimp; omega) (by dsimp; omega),shift_zero]

theorem normalize_iff (ds es : Domains) :
    normalizeDomains ds = normalizeDomains es ↔ ∃ d, shiftDomains d ds = es := by
  constructor
  · intro eq
    have r := recover_shift es
    rw [← eq,normalizeDomains,shift_add] at r
    exact ⟨_,r⟩
  · rintro ⟨d,rfl⟩
    exact (normalize_shift _ _).symm

def normalizedRun (ds : Domains) := runDomains (normalizeDomains ds)

theorem normalized_correct (ds : Domains) {t : DomainTable} (ht : consistent t) :
    (normalizedRun ds t).1 = domainCount ds ∧ consistent (normalizedRun ds t).2 := by
  obtain ⟨value,next⟩ := runDomains_correct (normalizeDomains ds) ht
  exact ⟨value.trans (shift_count _ _),next⟩

theorem shifted_repeat (ds : Domains) (d : Point) (t : DomainTable) :
    normalizedRun (shiftDomains d ds) (normalizedRun ds t).2 = normalizedRun ds t := by
  unfold normalizedRun
  rw [normalize_shift,runDomains_repeat]

def prefer (a b : Domains) := if compare a b = .gt then b else a

theorem prefer_comm (a b : Domains) : prefer a b = prefer b a := by
  have rev : compare b a = (compare a b).swap := Std.OrientedCmp.eq_swap
  unfold prefer
  rw [rev]
  cases h : compare a b with
  | lt => rfl
  | gt => rfl
  | eq =>
    have e : a = b := Std.compare_eq_iff_eq.mp h
    subst b
    rfl

theorem prefer_count {a b : Domains} {v : Nat}
    (ha : domainCount a = v) (hb : domainCount b = v) :
    domainCount (prefer a b) = v := by
  unfold prefer
  split <;> assumption

def flipX (p : Point) : Point := (-p.1,p.2)
def flipY (p : Point) : Point := (p.1,-p.2)

theorem transform_comp (f g : Point → Point) (ds : Domains) :
    transformDomains f (transformDomains g ds) = transformDomains (f ∘ g) ds := by
  simp [transformDomains,List.map_map,Function.comp_def]

theorem transform_id (ds : Domains) : transformDomains id ds = ds := by
  simp [transformDomains]

theorem transform_twice {f : Point → Point} (h : ∀ p, f (f p) = p) (ds : Domains) :
    transformDomains f (transformDomains f ds) = ds := by
  rw [transform_comp,show f ∘ f = id from funext h,transform_id]

theorem flipX_twice (ds : Domains) :
    transformDomains flipX (transformDomains flipX ds) = ds :=
  transform_twice (by intro p; simp [flipX]) ds

theorem flipY_twice (ds : Domains) :
    transformDomains flipY (transformDomains flipY ds) = ds :=
  transform_twice (by intro p; simp [flipY]) ds

theorem flip_comm (ds : Domains) :
    transformDomains flipY (transformDomains flipX ds) =
      transformDomains flipX (transformDomains flipY ds) := by
  rw [transform_comp,transform_comp]
  rfl

theorem move_shift (f : Point → Point)
    (linear : ∀ d p, f (translate d p) = translate (f d) (f p)) (d : Point) (ds : Domains) :
    transformDomains f (shiftDomains d ds) = shiftDomains (f d) (transformDomains f ds) := by
  unfold shiftDomains
  rw [transform_comp,transform_comp,show f ∘ translate d = translate (f d) ∘ f from funext (linear d)]

theorem move_x (d : Point) (ds : Domains) :
    transformDomains flipX (shiftDomains d ds) =
      shiftDomains (flipX d) (transformDomains flipX ds) :=
  move_shift _ (by intro a b; apply Prod.ext <;> simp [flipX,translate] <;> omega) d ds

theorem move_y (d : Point) (ds : Domains) :
    transformDomains flipY (shiftDomains d ds) =
      shiftDomains (flipY d) (transformDomains flipY ds) :=
  move_shift _ (by intro a b; apply Prod.ext <;> simp [flipY,translate] <;> omega) d ds

def xKey (ds : Domains) :=
  prefer (normalizeDomains ds) (normalizeDomains (transformDomains flipX ds))

def signKey (ds : Domains) := prefer (xKey ds) (xKey (transformDomains flipY ds))

def squareKey (ds : Domains) :=
  prefer (signKey ds) (signKey (transformDomains Prod.swap ds))

theorem xKey_flip (ds : Domains) : xKey (transformDomains flipX ds) = xKey ds := by
  unfold xKey
  rw [flipX_twice,prefer_comm]

theorem signKey_x (ds : Domains) : signKey (transformDomains flipX ds) = signKey ds := by
  unfold signKey
  rw [flip_comm,xKey_flip,xKey_flip]

theorem signKey_y (ds : Domains) : signKey (transformDomains flipY ds) = signKey ds := by
  unfold signKey
  rw [flipY_twice,prefer_comm]

theorem squareKey_x (ds : Domains) :
    squareKey (transformDomains flipX ds) = squareKey ds := by
  unfold squareKey
  rw [signKey_x,transform_comp,show Prod.swap ∘ flipX = flipY ∘ Prod.swap by rfl,
    ← transform_comp,signKey_y]

theorem squareKey_y (ds : Domains) :
    squareKey (transformDomains flipY ds) = squareKey ds := by
  unfold squareKey
  rw [signKey_y,transform_comp,show Prod.swap ∘ flipY = flipX ∘ Prod.swap by rfl,
    ← transform_comp,signKey_x]

theorem squareKey_swap (ds : Domains) :
    squareKey (transformDomains Prod.swap ds) = squareKey ds := by
  unfold squareKey
  rw [transform_twice (f:=Prod.swap) (fun _ => rfl),prefer_comm]

theorem squareKey_shift (d : Point) (ds : Domains) :
    squareKey (shiftDomains d ds) = squareKey ds := by
  have move := move_shift Prod.swap (fun _ _ => rfl) d ds
  unfold squareKey signKey xKey
  simp only [move,move_x,move_y,normalize_shift]

theorem xKey_count (ds : Domains) : domainCount (xKey ds) = domainCount ds := by
  apply prefer_count
  · exact shift_count _ _
  · exact (shift_count _ _).trans (transform_count reflect_distance ds)

theorem signKey_count (ds : Domains) : domainCount (signKey ds) = domainCount ds := by
  apply prefer_count (xKey_count ds)
  rw [xKey_count,show flipY = Prod.swap ∘ (flipX ∘ Prod.swap) by rfl,
    ← transform_comp,← transform_comp]
  exact (transform_count swap_distance _).trans
    ((transform_count reflect_distance _).trans (transform_count swap_distance _))

theorem squareKey_count (ds : Domains) : domainCount (squareKey ds) = domainCount ds :=
  prefer_count (signKey_count ds) ((signKey_count _).trans (transform_count swap_distance _))

def symmetricRun (ds : Domains) := runDomains (squareKey ds)

theorem symmetric_correct (ds : Domains) {t : DomainTable} (ht : consistent t) :
    (symmetricRun ds t).1 = domainCount ds ∧ consistent (symmetricRun ds t).2 := by
  obtain ⟨eq,next⟩ := runDomains_correct (squareKey ds) ht
  exact ⟨eq.trans (squareKey_count ds),next⟩

theorem symmetric_repeat {ds es : Domains} (eq : squareKey es = squareKey ds)
    (t : DomainTable) :
    symmetricRun es (symmetricRun ds t).2 = symmetricRun ds t := by
  unfold symmetricRun
  rw [eq,runDomains_repeat]

theorem weight_perm {α : Type} {xs ys : List α} (e : xs.Perm ys) (w : α → Nat) :
    totalWeight xs w = totalWeight ys w :=
  e.foldr_eq' (fun x _ y _ z => Nat.add_left_comm (w y) (w x) z) 0

theorem weight_add {α : Type} (xs : List α) (f g : α → Nat) :
    totalWeight xs (fun x => f x + g x) = totalWeight xs f + totalWeight xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold totalWeight at *
    simp only [List.foldr_cons,ih]
    omega

theorem weight_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    totalWeight xs (fun x => totalWeight ys (f x)) =
      totalWeight ys (fun y => totalWeight xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (weight_zero ys (fun _ _ => rfl)).symm
  | cons x xs ih =>
    change totalWeight ys (f x) + totalWeight xs (fun a => totalWeight ys (f a)) =
      totalWeight ys (fun y => f x y + totalWeight xs (fun a => f a y))
    rw [weight_add,ih]

theorem weight_filter {α : Type} (xs : List α) (p : α → Bool) (w : α → Nat) :
    totalWeight (xs.filter p) w = totalWeight xs (fun a => if p a then w a else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold totalWeight at *
    cases h : p x <;> simp [h,ih]

theorem restrict_comm (p q : Point) (ds : Domains) :
    restrictAfter p (restrictAfter q ds) = restrictAfter q (restrictAfter p ds) := by
  unfold restrictAfter
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro xs _
  simp only [Function.comp_apply,List.filter_filter,Bool.and_comm]

def pairWeight (ds : Domains) (p q : Point) :=
  if decide ((2*1:Int)^2 ≤ sqDist q p) then domainCount (restrictAfter q (restrictAfter p ds))
  else 0

theorem pairWeight_symm (ds : Domains) (p q : Point) : pairWeight ds p q = pairWeight ds q p := by
  unfold pairWeight
  rw [sqDist_comm q p,restrict_comm q p]

theorem two_domains (xs ys : List Point) (ds : Domains) :
    domainCount (xs :: ys :: ds) = totalWeight xs (fun p => totalWeight ys (pairWeight ds p)) := by
  rw [domainCount]
  apply weight_congr
  intro p _
  change domainCount ((ys.filter fun q => decide ((2*1:Int)^2 ≤ sqDist q p)) ::
    restrictAfter p ds) = _
  rw [domainCount,weight_filter]
  rfl

theorem swap_domains (xs ys : List Point) (ds : Domains) :
    domainCount (xs :: ys :: ds) = domainCount (ys :: xs :: ds) := by
  rw [two_domains,two_domains,weight_exchange]
  apply weight_congr
  intro q _
  apply weight_congr
  exact fun p _ => pairWeight_symm ds p q

theorem perm_filtered {ds es : Domains} (perm : ds.Perm es) (f : Point → Bool) :
    domainCount (ds.map (List.filter f)) = domainCount (es.map (List.filter f)) := by
  induction perm generalizing f with
  | nil => rfl
  | swap => exact swap_domains _ _ _
  | trans _ _ left right => exact (left f).trans (right f)
  | cons xs _ ih =>
    rw [List.map_cons,List.map_cons,domainCount,domainCount]
    apply weight_congr
    intro p _
    simp only [restrictAfter,List.map_map,Function.comp_def,List.filter_filter]
    exact ih _

theorem domain_permutation {ds es : Domains} (perm : ds.Perm es) :
    domainCount ds = domainCount es := by
  have ident : List.filter (fun _ : Point => true) = id := by funext xs; simp
  simpa [ident] using perm_filtered perm (fun _ => true)

theorem reorder_options (ds : Domains) (f : List Point → List Point)
    (hf : ∀ xs, (f xs).Perm xs) (pred : Point → Bool) :
    domainCount ((ds.map f).map (List.filter pred)) =
      domainCount (ds.map (List.filter pred)) := by
  induction ds generalizing pred with
  | nil => rfl
  | cons xs ds ih =>
    simp only [List.map_cons]
    rw [domainCount,domainCount,weight_perm ((hf xs).filter pred)]
    apply weight_congr
    intro p _
    have step (ls : Domains) : restrictAfter p (ls.map (List.filter pred)) =
        ls.map (List.filter (fun a => decide ((2*1:Int)^2 ≤ sqDist a p) && pred a)) := by
      simp only [restrictAfter,List.map_map,Function.comp_def,List.filter_filter]
    rw [step,step]
    exact ih _

def orderedList {α : Type} [Ord α] (xs : List α) :=
  xs.mergeSort fun x y => (compare x y).isLE

theorem ordered_perm {α : Type} [Ord α] (xs : List α) : (orderedList xs).Perm xs :=
  List.mergeSort_perm _ _

theorem ordered_sorted {α : Type} [Ord α] [Std.TransOrd α] (xs : List α) :
    (orderedList xs).Pairwise (fun a b => (compare a b).isLE = true) := by
  apply List.sorted_mergeSort
  · exact fun _ _ _ => Std.TransCmp.isLE_trans
  · intro a b
    have e : compare b a = (compare a b).swap := Std.OrientedCmp.eq_swap
    rw [e]
    cases compare a b <;> rfl

theorem sorted_unique {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {xs ys : List α} (perm : xs.Perm ys)
    (hx : xs.Pairwise (fun a b => (compare a b).isLE = true))
    (hy : ys.Pairwise (fun a b => (compare a b).isLE = true)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using perm.length_eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at perm
    | cons y ys =>
      obtain ⟨lx,tx⟩ := List.pairwise_cons.mp hx
      obtain ⟨ly,ty⟩ := List.pairwise_cons.mp hy
      have eq : x = y := by
        rcases List.mem_cons.mp (perm.mem_iff.mp (by simp : x ∈ x :: xs)) with h | mx
        · exact h
        rcases List.mem_cons.mp (perm.mem_iff.mpr (by simp : y ∈ y :: ys)) with h | my
        · exact h.symm
        have a := lx y my
        have b := ly x mx
        rw [show compare y x = (compare x y).swap from Std.OrientedCmp.eq_swap] at b
        apply (Std.compare_eq_iff_eq (cmp:=compare)).mp
        cases e : compare x y <;> simp [e] at a b ⊢
      subst y
      rw [ih perm.cons_inv tx ty]

theorem ordered_eq {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {xs ys : List α} (p : xs.Perm ys) : orderedList xs = orderedList ys :=
  sorted_unique (((ordered_perm xs).trans p).trans (ordered_perm ys).symm)
    (ordered_sorted _) (ordered_sorted _)

def orderKey (ds : Domains) := orderedList (ds.map orderedList)

theorem orderKey_count (ds : Domains) : domainCount (orderKey ds) = domainCount ds := by
  unfold orderKey
  rw [domain_permutation (ordered_perm _)]
  have ident : List.filter (fun _ : Point => true) = id := by funext xs; simp
  simpa [ident] using reorder_options ds orderedList ordered_perm (fun _ => true)

theorem orderKey_perm {ds es : Domains} (p : ds.Perm es) : orderKey ds = orderKey es :=
  ordered_eq (p.map orderedList)

theorem orderKey_options (ds : Domains) (f : List Point → List Point)
    (h : ∀ xs, (f xs).Perm xs) : orderKey (ds.map f) = orderKey ds := by
  unfold orderKey
  rw [List.map_map]
  exact congrArg orderedList (List.map_congr_left (fun xs _ => ordered_eq (h xs)))

def orderedRun (ds : Domains) := runDomains (orderKey ds)

theorem ordered_correct (ds : Domains) {t : DomainTable} (ht : consistent t) :
    (orderedRun ds t).1 = domainCount ds ∧ consistent (orderedRun ds t).2 := by
  obtain ⟨eq,next⟩ := runDomains_correct (orderKey ds) ht
  exact ⟨eq.trans (orderKey_count ds),next⟩

theorem ordered_map {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (f : α → α) (hf : ∀ a b, compare (f a) (f b) = compare a b) (xs : List α) :
    orderedList (xs.map f) = (orderedList xs).map f := by
  apply sorted_unique ((ordered_perm _).trans ((ordered_perm xs).map f).symm) (ordered_sorted _)
  apply List.pairwise_map.mpr
  simpa only [hf] using ordered_sorted xs

theorem compare_int_shift (a b d : Int) : compare (a+d) (b+d) = compare a b := by
  change compareOfLessAndEq (a+d) (b+d) = compareOfLessAndEq a b
  simp only [compareOfLessAndEq,show a+d < b+d ↔ a < b by omega,
    show a+d = b+d ↔ a = b by omega]

theorem compare_point_shift (d p q : Point) :
    compare (translate d p) (translate d q) = compare p q := by
  change (compare (p.1+d.1) (q.1+d.1)).then (compare (p.2+d.2) (q.2+d.2)) = _
  rw [compare_int_shift,compare_int_shift]
  rfl

theorem compare_row_shift (d : Point) (xs ys : List Point) :
    compare (xs.map (translate d)) (ys.map (translate d)) = compare xs ys := by
  change List.compareLex compare _ _ = List.compareLex compare xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons p xs ih =>
    cases ys with
    | nil => rfl
    | cons q ys =>
      simp only [List.map_cons,List.compareLex,compare_point_shift,ih]

theorem order_shift (d : Point) (ds : Domains) :
    orderKey (shiftDomains d ds) = shiftDomains d (orderKey ds) := by
  unfold orderKey shiftDomains transformDomains
  rw [← ordered_map _ (compare_row_shift d),List.map_map,List.map_map]
  apply congrArg orderedList
  apply List.map_congr_left
  intro xs _
  exact ordered_map _ (compare_point_shift d) xs

def sortedOrigin (ds : Domains) := normalizeDomains (orderKey ds)

theorem origin_shift (d : Point) (ds : Domains) :
    sortedOrigin (shiftDomains d ds) = sortedOrigin ds := by
  unfold sortedOrigin
  rw [order_shift,normalize_shift]

def chooseImage (f : Point → Point) (key : Domains → Domains) (ds : Domains) :=
  prefer (key ds) (key (transformDomains f ds))

theorem image_invariant (f : Point → Point) (inv : ∀ p, f (f p) = p)
    (key : Domains → Domains) (ds : Domains) :
    chooseImage f key (transformDomains f ds) = chooseImage f key ds := by
  unfold chooseImage
  rw [transform_twice inv,prefer_comm]

theorem image_count (f : Point → Point) (hf : preservesDistance f)
    (key : Domains → Domains) (h : ∀ ds, domainCount (key ds) = domainCount ds)
    (ds : Domains) : domainCount (chooseImage f key ds) = domainCount ds :=
  prefer_count (h _) ((h _).trans (transform_count hf ds))

def axisKey := chooseImage flipY (chooseImage flipX sortedOrigin)
def combinedKey := chooseImage Prod.swap axisKey

theorem axis_x (ds : Domains) : axisKey (transformDomains flipX ds) = axisKey ds := by
  have inv := image_invariant flipX (by intro p; simp [flipX]) sortedOrigin
  unfold axisKey
  rw [chooseImage,flip_comm,inv,inv]
  rfl

theorem axis_y (ds : Domains) : axisKey (transformDomains flipY ds) = axisKey ds :=
  image_invariant flipY (by intro p; simp [flipY]) _ ds

theorem combined_x (ds : Domains) :
    combinedKey (transformDomains flipX ds) = combinedKey ds := by
  unfold combinedKey chooseImage
  rw [axis_x,transform_comp,show Prod.swap ∘ flipX = flipY ∘ Prod.swap by rfl,
    ← transform_comp,axis_y]

theorem combined_y (ds : Domains) :
    combinedKey (transformDomains flipY ds) = combinedKey ds := by
  unfold combinedKey chooseImage
  rw [axis_y,transform_comp,show Prod.swap ∘ flipY = flipX ∘ Prod.swap by rfl,
    ← transform_comp,axis_x]

theorem combined_swap (ds : Domains) :
    combinedKey (transformDomains Prod.swap ds) = combinedKey ds :=
  image_invariant Prod.swap (fun _ => rfl) _ ds

theorem combined_shift (d : Point) (ds : Domains) :
    combinedKey (shiftDomains d ds) = combinedKey ds := by
  have move := move_shift Prod.swap (fun _ _ => rfl) d ds
  unfold combinedKey axisKey chooseImage
  simp only [move,move_x,move_y,origin_shift]

theorem combined_count (ds : Domains) : domainCount (combinedKey ds) = domainCount ds := by
  have fy : preservesDistance flipY := by
    intro p q
    change sqDist (Prod.swap (flipX p.swap)) (Prod.swap (flipX q.swap)) = _
    rw [swap_distance,show sqDist (flipX p.swap) (flipX q.swap) = sqDist p.swap q.swap from
      reflect_distance _ _,swap_distance]
  apply image_count _ swap_distance
  apply image_count _ fy
  apply image_count _ reflect_distance
  intro es
  exact (shift_count _ _).trans (orderKey_count es)

def imageAgreement (key : Domains → Domains) (ds es : Domains) : Prop :=
  ∀ f, key (transformDomains f ds) = key (transformDomains f es)

theorem lift_agreement {key : Domains → Domains} {ds es : Domains}
    (eq : imageAgreement key ds es) (g : Point → Point) :
    imageAgreement (chooseImage g key) ds es := by
  intro f
  unfold chooseImage
  rw [transform_comp,transform_comp,eq f,eq (g ∘ f)]

theorem combined_congr {ds es : Domains} (eq : imageAgreement orderKey ds es) :
    combinedKey ds = combinedKey es := by
  have base : imageAgreement sortedOrigin ds es :=
    fun f => congrArg normalizeDomains (eq f)
  have h := lift_agreement (lift_agreement (lift_agreement base flipX) flipY) Prod.swap id
  rw [transform_id,transform_id] at h
  exact h

theorem combined_perm {ds es : Domains} (perm : ds.Perm es) :
    combinedKey ds = combinedKey es :=
  combined_congr (fun f => orderKey_perm (perm.map (List.map f)))

theorem combined_options (ds : Domains) (g : List Point → List Point)
    (hg : ∀ xs, (g xs).Perm xs) : combinedKey (ds.map g) = combinedKey ds := by
  apply combined_congr
  intro f
  unfold orderKey transformDomains
  simp only [List.map_map,Function.comp_def]
  apply congrArg orderedList
  apply List.map_congr_left
  intro xs _
  exact ordered_eq ((hg xs).map f)

theorem combined_reverse (ds : Domains) :
    combinedKey (ds.reverse.map List.reverse) = combinedKey ds := by
  rw [combined_options _ _ List.reverse_perm,combined_perm (List.reverse_perm ds)]

def combinedRun (ds : Domains) := runDomains (combinedKey ds)

theorem combined_correct (ds : Domains) {t : DomainTable} (ht : consistent t) :
    (combinedRun ds t).1 = domainCount ds ∧ consistent (combinedRun ds t).2 := by
  obtain ⟨eq,next⟩ := runDomains_correct (combinedKey ds) ht
  exact ⟨eq.trans (combined_count ds),next⟩

theorem combined_repeat {ds es : Domains} (eq : combinedKey es = combinedKey ds)
    (t : DomainTable) : combinedRun es (combinedRun ds t).2 = combinedRun ds t := by
  unfold combinedRun
  rw [eq,runDomains_repeat]

theorem combined_optima (n : Nat) :
    (combinedRun (initialDomains n) ∅).1 = (optima n).length :=
  (combined_correct _ consistent_empty).1.trans (domain_count_eq n)

inductive RowPerm : Domains → Domains → Prop where
  | nil : RowPerm [] []
  | cons {xs ys : List Point} {ds es : Domains} :
      xs.Perm ys → RowPerm ds es → RowPerm (xs :: ds) (ys :: es)

theorem row_sort (ds : Domains) : RowPerm ds (ds.map orderedList) := by
  induction ds with
  | nil => exact .nil
  | cons xs ds ih => exact .cons (ordered_perm xs).symm ih

theorem row_transform {ds es : Domains} (h : RowPerm ds es) (f : Point → Point) :
    RowPerm (transformDomains f ds) (transformDomains f es) := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons (p.map f) ih

theorem row_sorted_eq {ds es : Domains} (h : RowPerm ds es) :
    ds.map orderedList = es.map orderedList := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [List.map_cons,List.map_cons,ordered_eq p,ih]

theorem combined_rows {ds es : Domains} (h : RowPerm ds es) :
    combinedKey ds = combinedKey es := by
  apply combined_congr
  intro f
  exact congrArg orderedList (row_sorted_eq (row_transform h f))

inductive QueryEquiv : Domains → Domains → Prop where
  | tiles {ds es : Domains} : ds.Perm es → QueryEquiv ds es
  | rows {ds es : Domains} : RowPerm ds es → QueryEquiv ds es
  | shift (d : Point) (ds : Domains) : QueryEquiv ds (shiftDomains d ds)
  | mirrorX (ds : Domains) : QueryEquiv ds (transformDomains flipX ds)
  | mirrorY (ds : Domains) : QueryEquiv ds (transformDomains flipY ds)
  | swap (ds : Domains) : QueryEquiv ds (transformDomains Prod.swap ds)
  | symm {ds es : Domains} : QueryEquiv ds es → QueryEquiv es ds
  | trans {ds es fs : Domains} : QueryEquiv ds es → QueryEquiv es fs → QueryEquiv ds fs

theorem query_refl (ds : Domains) : QueryEquiv ds ds := .tiles (.refl ds)

theorem query_key {ds es : Domains} (h : QueryEquiv ds es) :
    combinedKey ds = combinedKey es := by
  induction h with
  | tiles p => exact combined_perm p
  | rows p => exact combined_rows p
  | shift d ds => exact (combined_shift d ds).symm
  | mirrorX ds => exact (combined_x ds).symm
  | mirrorY ds => exact (combined_y ds).symm
  | swap ds => exact (combined_swap ds).symm
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem query_origin (ds : Domains) : QueryEquiv ds (sortedOrigin ds) := by
  have sort : QueryEquiv ds (orderKey ds) :=
    .trans (.rows (row_sort ds)) (.tiles (ordered_perm _).symm)
  exact .trans sort (.shift (offset (orderKey ds)) (orderKey ds))

theorem query_choice {f : Point → Point} {key : Domains → Domains}
    (move : ∀ ds, QueryEquiv ds (transformDomains f ds))
    (base : ∀ ds, QueryEquiv ds (key ds)) (ds : Domains) :
    QueryEquiv ds (chooseImage f key ds) := by
  unfold chooseImage prefer
  split
  · exact .trans (move ds) (base _)
  · exact base ds

theorem query_representative (ds : Domains) : QueryEquiv ds (combinedKey ds) :=
  query_choice QueryEquiv.swap
    (query_choice QueryEquiv.mirrorY (query_choice QueryEquiv.mirrorX query_origin)) ds

theorem query_iff (ds es : Domains) :
    QueryEquiv ds es ↔ combinedKey ds = combinedKey es := by
  refine ⟨query_key,fun eq => ?_⟩
  have left := query_representative ds
  rw [eq] at left
  exact .trans left (.symm (query_representative es))

theorem combined_idempotent (ds : Domains) :
    combinedKey (combinedKey ds) = combinedKey ds :=
  (query_key (query_representative ds)).symm

theorem representative_unique {ds es : Domains} (h : QueryEquiv ds es)
    (fixed : combinedKey es = es) : combinedKey ds = es :=
  (query_key h).trans fixed

def sameQuery (ds es : Domains) : Bool := combinedKey ds == combinedKey es

theorem sameQuery_spec (ds es : Domains) :
    sameQuery ds es = true ↔ QueryEquiv ds es := by
  rw [sameQuery,beq_iff_eq,query_iff]

theorem equivalent_counts {ds es : Domains} (h : QueryEquiv ds es) :
    domainCount ds = domainCount es := by
  rw [← combined_count ds,← combined_count es,query_key h]

theorem equivalent_cache {ds es : Domains} (h : QueryEquiv ds es) (t : DomainTable) :
    combinedRun es (combinedRun ds t).2 = combinedRun ds t :=
  combined_repeat (query_key h).symm t

def forcedPair (gap : Int) : Domains := [[(0,0)],[(gap,0)]]

theorem forcedPair_count (gap : Int) (h : 2 ≤ gap) : domainCount (forcedPair gap) = 1 := by
  have sep : (2*1:Int)^2 ≤ sqDist (gap,0) (0,0) :=
    (unit_gap _ _).mpr (Or.inr (Or.inl (by dsimp; omega)))
  rw [forcedPair,domainCount]
  change domainCount (restrictAfter (0,0) [[(gap,0)]]) + 0 = 1
  have step : restrictAfter (0,0) [[(gap,0)]] = [[(gap,0)]] := by
    simp [restrictAfter]; exact sep
  rw [step,domainCount]
  change domainCount [] + 0 + 0 = 1
  rw [domainCount]

theorem query_length {ds es : Domains} (h : QueryEquiv ds es) :
    ds.length = es.length := by
  induction h with
  | tiles p => exact p.length_eq
  | rows p =>
    have eq := congrArg List.length (row_sorted_eq p)
    simpa using eq
  | shift | mirrorX | mirrorY | swap => simp [shiftDomains,transformDomains]
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

def fastSameQuery (ds es : Domains) :=
  ds.length == es.length && sameQuery ds es

theorem fastSameQuery_spec (ds es : Domains) :
    fastSameQuery ds es = true ↔ QueryEquiv ds es := by
  rw [fastSameQuery,Bool.and_eq_true,beq_iff_eq,sameQuery_spec]
  exact ⟨And.right,fun h => ⟨query_length h,h⟩⟩

def occurs (p : Point) (ds : Domains) := ∃ xs ∈ ds, p ∈ xs

def realizes (d : Int) (ds : Domains) :=
  ∃ p q, occurs p ds ∧ occurs q ds ∧ sqDist p q = d

theorem occurs_transform (f : Point → Point) (ds : Domains) (p : Point) :
    occurs p (transformDomains f ds) ↔ ∃ q, occurs q ds ∧ f q = p := by
  constructor
  · rintro ⟨xs,h,hp⟩
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨q,⟨ys,hy,hq⟩,rfl⟩
  · rintro ⟨q,⟨ys,hy,hq⟩,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨ys,hy,rfl⟩,List.mem_map.mpr ⟨q,hq,rfl⟩⟩

theorem realizes_transform {f : Point → Point} (hf : preservesDistance f)
    (d : Int) (ds : Domains) : realizes d ds ↔ realizes d (transformDomains f ds) := by
  constructor
  · rintro ⟨p,q,hp,hq,e⟩
    exact ⟨f p,f q,(occurs_transform _ _ _).mpr ⟨p,hp,rfl⟩,
      (occurs_transform _ _ _).mpr ⟨q,hq,rfl⟩,(hf p q).trans e⟩
  · rintro ⟨p,q,hp,hq,e⟩
    obtain ⟨a,ha,rfl⟩ := (occurs_transform _ _ _).mp hp
    obtain ⟨b,hb,rfl⟩ := (occurs_transform _ _ _).mp hq
    exact ⟨a,b,ha,hb,(hf a b).symm.trans e⟩

theorem occurs_sorted (p : Point) (ds : Domains) :
    occurs p (ds.map orderedList) ↔ occurs p ds := by
  constructor
  · rintro ⟨xs,h,hp⟩
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
    exact ⟨ys,hy,(ordered_perm ys).mem_iff.mp hp⟩
  · rintro ⟨ys,hy,hp⟩
    exact ⟨_,List.mem_map.mpr ⟨ys,hy,rfl⟩,(ordered_perm ys).mem_iff.mpr hp⟩

theorem query_distance {ds es : Domains} (h : QueryEquiv ds es) (d : Int) :
    realizes d ds ↔ realizes d es := by
  induction h with
  | tiles p => simp only [realizes,occurs,p.mem_iff]
  | rows p =>
    have e (q : Point) : occurs q _ ↔ occurs q _ :=
      (occurs_sorted q _).symm.trans ((row_sorted_eq p) ▸ (occurs_sorted q _))
    simp only [realizes,e]
  | shift a => exact realizes_transform (translate_dist a) _ _
  | mirrorX => exact realizes_transform reflect_distance _ _
  | mirrorY =>
    apply realizes_transform
    intro p q
    change sqDist (Prod.swap (flipX p.swap)) (Prod.swap (flipX q.swap)) = _
    exact (swap_distance _ _).trans ((reflect_distance _ _).trans (swap_distance _ _))
  | swap => exact realizes_transform swap_distance _ _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem same_count_different_query :
    domainCount (forcedPair 2) = domainCount (forcedPair 3) ∧
    ¬ QueryEquiv (forcedPair 2) (forcedPair 3) := by
  constructor
  · rw [forcedPair_count _ (by decide),forcedPair_count _ (by decide)]
  · intro h
    have r : realizes 4 (forcedPair 2) :=
      ⟨(0,0),(2,0),by simp [occurs,forcedPair],by simp [occurs,forcedPair],rfl⟩
    obtain ⟨p,q,hp,hq,e⟩ := (query_distance h 4).mp r
    simp [occurs,forcedPair] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> revert e <;> decide

def taxi (p q : Point) : Nat := (p.1-q.1).natAbs + (p.2-q.2).natAbs

def pairData (p q : Point) : Int × Nat := (sqDist p q,taxi p q)

def crossData (xs ys : List Point) :=
  xs.flatMap fun p => ys.map (pairData p)

def spectrum (ds : Domains) := crossData ds.flatten ds.flatten

theorem cross_right (xs : List Point) {ys zs : List Point} (h : ys.Perm zs) :
    (crossData xs ys).Perm (crossData xs zs) := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    unfold crossData at *
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h.map _).append ih

theorem cross_perm {xs ys : List Point} (h : xs.Perm ys) :
    (crossData xs xs).Perm (crossData ys ys) :=
  (cross_right xs h).trans (h.flatMap_right _)

theorem rows_flat_perm {ds es : Domains} (h : RowPerm ds es) :
    ds.flatten.Perm es.flatten := by
  induction h with
  | nil => exact .nil
  | cons p _ ih =>
    rw [List.flatten_cons,List.flatten_cons]
    exact p.append ih

theorem transform_flat (f : Point → Point) (ds : Domains) :
    (transformDomains f ds).flatten = ds.flatten.map f := by
  induction ds with
  | nil => rfl
  | cons xs ds ih =>
    unfold transformDomains at *
    simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

theorem spectrum_transform (f : Point → Point)
    (h : ∀ p q, pairData (f p) (f q) = pairData p q) (ds : Domains) :
    spectrum (transformDomains f ds) = spectrum ds := by
  unfold spectrum crossData
  rw [transform_flat,List.flatMap_map]
  simp only [List.map_map,Function.comp_def,h]

theorem data_shift (d p q : Point) :
    pairData (translate d p) (translate d q) = pairData p q := by
  unfold pairData
  rw [translate_dist]
  simp only [taxi,translate]
  rw [show p.1+d.1-(q.1+d.1) = p.1-q.1 by omega,
      show p.2+d.2-(q.2+d.2) = p.2-q.2 by omega]

theorem data_swap (p q : Point) : pairData p.swap q.swap = pairData p q := by
  unfold pairData
  rw [swap_distance]
  exact congrArg (Prod.mk _) (Nat.add_comm _ _)

theorem data_flip (p q : Point) : pairData (flipX p) (flipX q) = pairData p q := by
  unfold pairData
  rw [show sqDist (flipX p) (flipX q) = sqDist p q from reflect_distance _ _]
  simp only [taxi,flipX]
  rw [show -p.1 - -q.1 = -(p.1-q.1) by omega,Int.natAbs_neg]

theorem data_flip_y (p q : Point) : pairData (flipY p) (flipY q) = pairData p q :=
  (data_swap (flipX p.swap) (flipX q.swap)).trans
    ((data_flip _ _).trans (data_swap p q))

theorem spectrum_perm {ds es : Domains} (h : QueryEquiv ds es) :
    (spectrum ds).Perm (spectrum es) := by
  induction h with
  | tiles p => exact cross_perm p.flatten
  | rows p => exact cross_perm (rows_flat_perm p)
  | shift d ds => exact List.Perm.of_eq (spectrum_transform _ (data_shift d) ds).symm
  | mirrorX ds => exact List.Perm.of_eq (spectrum_transform _ data_flip ds).symm
  | mirrorY ds => exact List.Perm.of_eq (spectrum_transform _ data_flip_y ds).symm
  | swap ds => exact List.Perm.of_eq (spectrum_transform _ data_swap ds).symm
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

def spectrumKey (ds : Domains) := orderedList (spectrum ds)

theorem spectrum_invariant {ds es : Domains} (h : QueryEquiv ds es) :
    spectrumKey ds = spectrumKey es := ordered_eq (spectrum_perm h)

def spectralCheck (ds es : Domains) :=
  ds.length == es.length && spectrumKey ds == spectrumKey es && sameQuery ds es

theorem spectral_exact (ds es : Domains) :
    spectralCheck ds es = true ↔ QueryEquiv ds es := by
  simp only [spectralCheck,Bool.and_eq_true,beq_iff_eq,sameQuery_spec]
  exact ⟨And.right,fun h => ⟨⟨query_length h,spectrum_invariant h⟩,h⟩⟩

theorem spectrum_size (ds : Domains) :
    (spectrum ds).length = ds.flatten.length * ds.flatten.length := by
  suffices ∀ xs ys : List Point, (crossData xs ys).length = xs.length * ys.length from
    this _ _
  intro xs ys
  induction xs with
  | nil => simp [crossData]
  | cons p xs ih =>
    unfold crossData at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

def obliquePair : Domains := [[(0,0)],[(3,4)]]

theorem euclidean_collision :
    (spectrum (forcedPair 5)).map Prod.fst = (spectrum obliquePair).map Prod.fst ∧
    ¬ QueryEquiv (forcedPair 5) obliquePair := by
  constructor
  · rfl
  · intro h
    have mem : ((25:Int),(5:Nat)) ∈ spectrum (forcedPair 5) := by decide
    have bad : ((25:Int),(5:Nat)) ∉ spectrum obliquePair := by decide
    exact bad ((spectrum_perm h).mem_iff.mp mem)

def groupedPairs : Domains := [[(0,0),(1,0)],[(4,0),(5,0)]]
def splitPairs : Domains := [[(0,0),(4,0)],[(1,0),(5,0)]]

theorem regroup_spectrum : spectrumKey groupedPairs = spectrumKey splitPairs := by
  apply ordered_eq
  apply cross_perm
  exact List.Perm.cons (0,0) (List.Perm.swap (4,0) (1,0) [(5,0)])

theorem grouped_count : domainCount groupedPairs = 4 := by
  rw [groupedPairs,two_domains]
  simp [totalWeight,pairWeight,restrictAfter,domainCount,sqDist]

theorem split_count : domainCount splitPairs = 2 := by
  rw [splitPairs,two_domains]
  simp [totalWeight,pairWeight,restrictAfter,domainCount,sqDist]

theorem spectrum_incomplete :
    spectrumKey groupedPairs = spectrumKey splitPairs ∧
    groupedPairs.map List.length = splitPairs.map List.length ∧
    ¬ QueryEquiv groupedPairs splitPairs := by
  refine ⟨regroup_spectrum,rfl,?_⟩
  intro h
  have eq := equivalent_counts h
  rw [grouped_count,split_count] at eq
  contradiction

def rowProfile (xs : List Point) := orderedList (crossData xs xs)

def localProfile (ds : Domains) := orderedList (ds.map rowProfile)

theorem profile_perm {xs ys : List Point} (h : xs.Perm ys) :
    rowProfile xs = rowProfile ys := ordered_eq (cross_perm h)

theorem profile_rows {ds es : Domains} (h : RowPerm ds es) :
    ds.map rowProfile = es.map rowProfile := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [List.map_cons,List.map_cons,profile_perm p,ih]

theorem profile_move (f : Point → Point)
    (h : ∀ p q, pairData (f p) (f q) = pairData p q) (ds : Domains) :
    localProfile (transformDomains f ds) = localProfile ds := by
  unfold localProfile transformDomains
  rw [List.map_map]
  apply congrArg orderedList
  apply List.map_congr_left
  intro xs _
  have e := spectrum_transform f h [xs]
  simp only [spectrum,transformDomains,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil] at e
  exact congrArg orderedList e

theorem local_invariant {ds es : Domains} (h : QueryEquiv ds es) :
    localProfile ds = localProfile es := by
  induction h with
  | tiles p => exact ordered_eq (p.map rowProfile)
  | rows p => exact congrArg orderedList (profile_rows p)
  | shift d ds => exact (profile_move _ (data_shift d) ds).symm
  | mirrorX ds => exact (profile_move _ data_flip ds).symm
  | mirrorY ds => exact (profile_move _ data_flip_y ds).symm
  | swap ds => exact (profile_move _ data_swap ds).symm
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

def localCheck (ds es : Domains) :=
  localProfile ds == localProfile es && sameQuery ds es

theorem localCheck_exact (ds es : Domains) :
    localCheck ds es = true ↔ QueryEquiv ds es := by
  rw [localCheck,Bool.and_eq_true,beq_iff_eq,sameQuery_spec]
  exact ⟨And.right,fun h => ⟨local_invariant h,h⟩⟩

theorem rowProfile_size (xs : List Point) : (rowProfile xs).length = xs.length * xs.length := by
  have e := spectrum_size [xs]
  simp only [spectrum,List.flatten_cons,List.flatten_nil,List.append_nil] at e
  exact (ordered_perm _).length_eq.trans e

theorem profile_budget (ds : Domains) (k : Nat) (bound : ∀ xs ∈ ds, xs.length ≤ k) :
    (ds.map rowProfile).flatten.length ≤ k * ds.flatten.length := by
  induction ds with
  | nil => simp
  | cons xs ds ih =>
    have a := Nat.mul_le_mul_right xs.length (bound xs (by simp))
    have b := ih (fun ys hy => bound ys (by simp [hy]))
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.length_append,
      List.length_append,rowProfile_size,Nat.mul_add]
    exact Nat.add_le_add a b

theorem profile_distinguishes : localProfile groupedPairs ≠ localProfile splitPairs := by
  intro e
  have p := ((ordered_perm (groupedPairs.map rowProfile)).symm.trans
    (List.Perm.of_eq e)).trans (ordered_perm (splitPairs.map rowProfile))
  have mem : rowProfile [(0,0),(1,0)] ∈ splitPairs.map rowProfile :=
    p.mem_iff.mp (by simp [groupedPairs])
  have bad (xs : List Point) (eq : rowProfile [(0,0),(1,0)] = rowProfile xs) :
      ((1:Int),(1:Nat)) ∈ crossData xs xs := by
    have q := ((ordered_perm (crossData [(0,0),(1,0)] [(0,0),(1,0)])).symm.trans
      (List.Perm.of_eq eq)).trans (ordered_perm (crossData xs xs))
    exact q.mem_iff.mp (by decide)
  simp only [splitPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with a | b
  · exact (by decide : ((1:Int),(1:Nat)) ∉ crossData [(0,0),(4,0)] [(0,0),(4,0)]) (bad _ a)
  · exact (by decide : ((1:Int),(1:Nat)) ∉ crossData [(1,0),(5,0)] [(1,0),(5,0)]) (bad _ b)

def tripleA : Domains := [[(0,0),(0,1)],[(0,2),(1,0)],[(1,1),(2,1)]]
def tripleB : Domains := [[(0,0),(0,1)],[(0,2),(2,1)],[(1,0),(1,1)]]

theorem triple_global : spectrumKey tripleA = spectrumKey tripleB := by
  apply ordered_eq
  apply cross_perm
  apply List.Perm.cons (0,0)
  apply List.Perm.cons (0,1)
  apply List.Perm.cons (0,2)
  exact ((List.Perm.cons (1,0) (List.Perm.swap (2,1) (1,1) [])).trans
    (List.Perm.swap (2,1) (1,0) [(1,1)]))

theorem triple_local : localProfile tripleA = localProfile tripleB := by
  have a : rowProfile [(0,2),(1,0)] = rowProfile [(0,2),(2,1)] := by
    apply congrArg orderedList
    rfl
  have b : rowProfile [(1,1),(2,1)] = rowProfile [(1,0),(1,1)] := by
    apply congrArg orderedList
    rfl
  simp only [localProfile,tripleA,tripleB,List.map_cons,a,b]

theorem tripleA_count : domainCount tripleA = 1 := by
  simp [tripleA,domainCount,totalWeight,restrictAfter,sqDist]

theorem tripleB_count : domainCount tripleB = 0 := by
  simp [tripleB,domainCount,totalWeight,restrictAfter,sqDist]

theorem joint_incomplete :
    spectrumKey tripleA = spectrumKey tripleB ∧ localProfile tripleA = localProfile tripleB ∧
    ¬ QueryEquiv tripleA tripleB := by
  refine ⟨triple_global,triple_local,?_⟩
  intro h
  have eq := equivalent_counts h
  rw [tripleA_count,tripleB_count] at eq
  contradiction

def supported (rest : Domains) (p : Point) :=
  rest.all fun xs => xs.any fun q => decide ((2*1:Int)^2 ≤ sqDist q p)

theorem supported_spec (rest : Domains) (p : Point) :
    supported rest p = true ↔ ∀ xs ∈ rest, ∃ q ∈ xs, separated 1 q p := by
  simp only [supported,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,separated]

theorem unsupported_empty {rest : Domains} {p : Point} (h : supported rest p ≠ true) :
    [] ∈ restrictAfter p rest := by
  apply Classical.byContradiction
  intro absent
  apply h
  rw [supported_spec]
  intro xs hx
  apply Classical.byContradiction
  intro bad
  apply absent
  refine List.mem_map.mpr ⟨xs,hx,List.filter_eq_nil_iff.mpr ?_⟩
  intro q hq sep
  have ok := of_decide_eq_true sep
  exact bad ⟨q,hq,ok⟩

theorem support_head (xs : List Point) (rest : Domains) :
    domainCount (xs.filter (supported rest) :: rest) = domainCount (xs :: rest) := by
  rw [domainCount,domainCount,weight_filter]
  apply weight_congr
  intro p _
  split
  · rfl
  · next h => exact (domain_dead _ (unsupported_empty h)).symm

def reviewRows : Domains → Domains → Domains
  | [], done => done
  | xs :: todo, done =>
    let kept := xs.filter (supported (todo ++ done))
    reviewRows todo (done ++ [kept])

theorem review_count (todo done : Domains) :
    domainCount (reviewRows todo done) = domainCount (todo ++ done) := by
  induction todo generalizing done with
  | nil => rfl
  | cons xs todo ih =>
    rw [reviewRows,ih,← List.append_assoc,List.cons_append]
    exact (domain_permutation (List.perm_append_comm (l₁:=todo ++ done)
      (l₂:=[xs.filter (supported (todo ++ done))]))).trans (support_head _ _)

theorem review_mass (todo done : Domains) :
    (reviewRows todo done).flatten.length ≤ todo.flatten.length + done.flatten.length := by
  induction todo generalizing done with
  | nil => simp [reviewRows]
  | cons xs todo ih =>
    let kept := xs.filter (supported (todo ++ done))
    have h := ih (done ++ [kept])
    have le : kept.length ≤ xs.length := List.length_filter_le _ _
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.length_append] at h
    change (reviewRows todo (done ++ [kept])).flatten.length ≤ _
    rw [List.flatten_cons,List.length_append]
    omega

theorem review_unchanged (todo done : Domains)
    (eq : (reviewRows todo done).flatten.length = todo.flatten.length + done.flatten.length) :
    reviewRows todo done = done ++ todo := by
  induction todo generalizing done with
  | nil => simp [reviewRows]
  | cons xs todo ih =>
    let kept := xs.filter (supported (todo ++ done))
    have h := review_mass todo (done ++ [kept])
    have le : kept.length ≤ xs.length := List.length_filter_le _ _
    change (reviewRows todo (done ++ [kept])).flatten.length = _ at eq
    rw [List.flatten_cons,List.length_append] at eq
    have size : (done ++ [kept]).flatten.length = done.flatten.length + kept.length := by
      simp [List.flatten_append]
    rw [size] at h
    have len : kept.length = xs.length := by omega
    have same : kept = xs := List.filter_sublist.eq_of_length len
    change reviewRows todo (done ++ [kept]) = _
    rw [ih _ (by rw [size]; omega),same,List.append_assoc]
    rfl

def supportPass (ds : Domains) := reviewRows ds []

theorem pass_count (ds : Domains) : domainCount (supportPass ds) = domainCount ds := by
  simpa [supportPass] using review_count ds []

theorem pass_decrease (ds : Domains) (h : supportPass ds ≠ ds) :
    (supportPass ds).flatten.length < ds.flatten.length := by
  have le : (supportPass ds).flatten.length ≤ ds.flatten.length := by
    simpa [supportPass] using review_mass ds []
  apply Nat.lt_of_le_of_ne le
  intro eq
  apply h
  exact review_unchanged ds [] (by simpa [supportPass] using eq)

def stabilize (ds : Domains) : Domains :=
  if _h : supportPass ds = ds then ds else stabilize (supportPass ds)
termination_by ds.flatten.length
decreasing_by exact pass_decrease ds _h

theorem stabilize_count (ds : Domains) :
    domainCount (stabilize ds) = domainCount ds := by
  rw [stabilize]
  split
  · rfl
  · rw [stabilize_count (supportPass ds),pass_count]
termination_by ds.flatten.length
decreasing_by apply pass_decrease; assumption

theorem stabilize_fixed (ds : Domains) :
    supportPass (stabilize ds) = stabilize ds := by
  rw [stabilize]
  split
  · assumption
  · exact stabilize_fixed (supportPass ds)
termination_by ds.flatten.length
decreasing_by apply pass_decrease; assumption

theorem stabilize_twice (ds : Domains) : stabilize (stabilize ds) = stabilize ds := by
  conv => lhs; rw [stabilize]
  simp [stabilize_fixed]

theorem empty_certificate {ds : Domains} (h : [] ∈ stabilize ds) : domainCount ds = 0 := by
  rw [← stabilize_count ds]
  exact domain_dead _ h

theorem tripleB_pass : supportPass tripleB = [[],[],[]] := by decide

theorem tripleA_pass : supportPass tripleA = [[(0,0)],[(0,2)],[(2,1)]] := by decide

def twoSeats : Domains := List.replicate 3 [(0,0),(2,0)]

theorem local_support_insufficient :
    stabilize twoSeats = twoSeats ∧ [] ∉ twoSeats ∧ domainCount twoSeats = 0 := by
  have fixed : supportPass twoSeats = twoSeats := by decide
  refine ⟨?_,by decide,?_⟩
  · rw [stabilize]
    simp [fixed]
  · simp [twoSeats,List.replicate_succ,domainCount,totalWeight,restrictAfter,sqDist]

def supportedRun (ds : Domains) := runDomains (stabilize ds)

theorem supportedRun_correct (ds : Domains) {t : DomainTable} (ht : consistent t) :
    (supportedRun ds t).1 = domainCount ds ∧ consistent (supportedRun ds t).2 := by
  obtain ⟨eq,next⟩ := runDomains_correct (stabilize ds) ht
  exact ⟨eq.trans (stabilize_count ds),next⟩

theorem supported_optima (n : Nat) :
    (supportedRun (initialDomains n) ∅).1 = (optima n).length :=
  (supportedRun_correct _ consistent_empty).1.trans (domain_count_eq n)

def passesSupport (ds : Domains) := !((supportPass ds).any List.isEmpty)

theorem failed_support {ds : Domains} (h : passesSupport ds = false) :
    domainCount ds = 0 := by
  have hit : (supportPass ds).any List.isEmpty = true := by
    unfold passesSupport at h
    cases e : (supportPass ds).any List.isEmpty <;> simp_all
  simp only [List.any_eq_true,List.isEmpty_iff] at hit
  obtain ⟨xs,hx,rfl⟩ := hit
  rw [← pass_count ds]
  exact domain_dead _ hx

def viable : Nat → Domains → Bool
  | 0, ds => passesSupport ds
  | _+1, [] => true
  | k+1, xs :: rest =>
    passesSupport (xs :: rest) && xs.any (fun p => viable k (restrictAfter p rest))

theorem viable_weaken (k : Nat) (ds : Domains) (h : viable (k+1) ds = true) :
    viable k ds = true := by
  induction k generalizing ds with
  | zero =>
    cases ds with
    | nil => rfl
    | cons xs rest => rw [viable,Bool.and_eq_true] at h; exact h.1
  | succ k ih =>
    cases ds with
    | nil => rfl
    | cons xs rest =>
      rw [viable,Bool.and_eq_true,List.any_eq_true] at h ⊢
      obtain ⟨ok,p,hp,next⟩ := h
      exact ⟨ok,p,hp,ih _ next⟩

theorem viable_mono {k m : Nat} (le : k ≤ m) (ds : Domains) :
    viable m ds = true → viable k ds = true := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun h => ih (viable_weaken _ _ h)

theorem failed_probe (k : Nat) (ds : Domains) (h : viable k ds = false) :
    domainCount ds = 0 := by
  induction k generalizing ds with
  | zero => exact failed_support h
  | succ k ih =>
    cases ds with
    | nil => simp [viable] at h
    | cons xs rest =>
      cases e : passesSupport (xs :: rest) with
      | false => exact failed_support e
      | true =>
        simp only [viable,e,Bool.true_and,List.any_eq_false] at h
        rw [domainCount]
        apply weight_zero
        intro p hp
        exact ih _ (Bool.eq_false_iff.mpr (h p hp))

theorem weight_positive {α : Type} (xs : List α) (w : α → Nat)
    {x : α} (hx : x ∈ xs) (pos : 0 < w x) : 0 < totalWeight xs w := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    change 0 < w y + totalWeight ys w
    rcases List.mem_cons.mp hx with rfl | mem
    · omega
    · have h := ih mem
      omega

theorem full_probe_positive (k : Nat) (ds : Domains) (bound : ds.length ≤ k)
    (h : viable k ds = true) : 0 < domainCount ds := by
  induction k generalizing ds with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    rw [eq,domainCount]
    decide
  | succ k ih =>
    cases ds with
    | nil => rw [domainCount]; decide
    | cons xs rest =>
      rw [viable,Bool.and_eq_true,List.any_eq_true] at h
      obtain ⟨_,p,hp,next⟩ := h
      rw [domainCount]
      exact weight_positive _ _ hp (ih _ (by simpa [restrictAfter] using bound) next)

theorem full_probe_iff (k : Nat) (ds : Domains) (bound : ds.length ≤ k) :
    viable k ds = true ↔ 0 < domainCount ds := by
  refine ⟨full_probe_positive k ds bound,fun pos => ?_⟩
  cases h : viable k ds with
  | true => rfl
  | false =>
    have eq := failed_probe k ds h
    omega

def probeHead (k : Nat) (xs : List Point) (rest : Domains) :=
  xs.filter fun p => viable k (restrictAfter p rest)

theorem probeHead_count (k : Nat) (xs : List Point) (rest : Domains) :
    domainCount (probeHead k xs rest :: rest) = domainCount (xs :: rest) := by
  rw [domainCount,domainCount,probeHead,weight_filter]
  apply weight_congr
  intro p _
  split
  · rfl
  · next h => exact (failed_probe _ _ (Bool.eq_false_iff.mpr h)).symm

theorem probeHead_complete (k : Nat) (xs : List Point) (rest : Domains)
    (bound : rest.length ≤ k) (p : Point) :
    p ∈ probeHead k xs rest ↔ p ∈ xs ∧ 0 < domainCount (restrictAfter p rest) := by
  rw [probeHead,List.mem_filter,full_probe_iff _ _ (by simpa [restrictAfter])]

def threeSeats : Domains := List.replicate 4 [(0,0),(2,0),(4,0)]

theorem twoSeats_threshold : viable 0 twoSeats = true ∧ viable 1 twoSeats = false := by
  decide

theorem threeSeats_threshold : viable 1 threeSeats = true ∧ viable 2 threeSeats = false := by
  decide

theorem threeSeats_impossible : domainCount threeSeats = 0 :=
  failed_probe 2 threeSeats threeSeats_threshold.2

section SeatThreshold
local instance : BEq Point := instBEqOfDecidableEq

def spaced (xs : List Point) : Prop := xs.Pairwise (separated 1)

theorem spaced_move {xs ys : List Point} (h : spaced xs) (perm : xs.Perm ys) :
    spaced ys := by
  apply perm.pairwise h
  intro p q hpq
  unfold separated
  rw [sqDist_comm]
  exact hpq

theorem spaced_choice {xs : List Point} (h : spaced xs) {p : Point} (hp : p ∈ xs) :
    (∀ q ∈ xs.erase p, separated 1 q p) ∧ spaced (xs.erase p) := by
  obtain ⟨all,rest⟩ := List.pairwise_cons.mp (spaced_move h (List.perm_cons_erase hp))
  refine ⟨?_,rest⟩
  intro q hq
  unfold separated
  rw [sqDist_comm]
  exact all q hq

theorem spaced_unique {xs : List Point} (h : spaced xs) : xs.Nodup := by
  apply h.imp
  intro p q sep eq
  subst q
  simp [separated,sqDist] at sep

theorem spaced_filter {xs : List Point} (h : spaced xs) {p : Point} (hp : p ∈ xs) :
    xs.filter (fun q => decide ((2*1:Int)^2 ≤ sqDist q p)) = xs.erase p := by
  rw [(spaced_unique h).erase_eq_filter]
  apply List.filter_congr
  intro q hq
  by_cases eq : q = p
  · subst q; simp [sqDist]
  · have mem : q ∈ xs.erase p := by
      rw [(spaced_unique h).erase_eq_filter]
      simp [hq,eq]
    have sep := (spaced_choice h hp).1 q mem
    unfold separated at sep
    rw [decide_eq_true sep]
    simp [eq]

theorem spaced_restrict {xs : List Point} (h : spaced xs) {p : Point} (hp : p ∈ xs)
    (n : Nat) :
    restrictAfter p (List.replicate n xs) = List.replicate n (xs.erase p) := by
  rw [restrictAfter,List.map_replicate,spaced_filter h hp]

theorem spaced_partner {xs : List Point} (h : spaced xs) (size : 2 ≤ xs.length)
    {p : Point} (hp : p ∈ xs) : ∃ q ∈ xs, separated 1 q p := by
  have len := List.length_erase_of_mem hp
  have pos : 0 < (xs.erase p).length := by omega
  obtain ⟨q,hq⟩ := List.exists_mem_of_length_pos pos
  exact ⟨q,List.mem_of_mem_erase hq,(spaced_choice h hp).1 q hq⟩

theorem identical_review {xs : List Point} (h : spaced xs) (size : 2 ≤ xs.length)
    (n : Nat) (done : Domains) (uniform : ∀ ys ∈ done, ys = xs) :
    reviewRows (List.replicate n xs) done = done ++ List.replicate n xs := by
  induction n generalizing done with
  | zero => simp [reviewRows]
  | succ n ih =>
    have keep : xs.filter (supported (List.replicate n xs ++ done)) = xs := by
      apply List.filter_eq_self.mpr
      intro p hp
      apply (supported_spec _ _).mpr
      intro ys hy
      have eq : ys = xs := by
        rcases List.mem_append.mp hy with a | b
        · exact (List.mem_replicate.mp a).2
        · exact uniform _ b
      rw [eq]
      exact spaced_partner h size hp
    rw [List.replicate_succ,reviewRows,keep,ih, List.append_assoc]
    · rfl
    · intro ys hy
      rcases List.mem_append.mp hy with a | b
      · exact uniform _ a
      · simpa using b

theorem identical_pass {xs : List Point} (h : spaced xs) (size : 2 ≤ xs.length)
    (n : Nat) : passesSupport (List.replicate n xs) = true := by
  have eq := identical_review h size n [] (by simp)
  have no : (List.replicate n xs).any List.isEmpty = false := by
    apply List.any_eq_false.mpr
    intro ys mem empty
    have e := (List.mem_replicate.mp mem).2
    rw [e,List.isEmpty_iff] at empty
    simp [empty] at size
  simp [passesSupport,supportPass,eq,no]

theorem singleton_failure (p : Point) :
    passesSupport [[p],[p]] = false := by
  simp [passesSupport,supportPass,reviewRows,supported,sqDist]

theorem seat_threshold (n k : Nat) (xs : List Point) (h : spaced xs)
    (len : xs.length = n+1) :
    viable k (List.replicate (n+2) xs) = true ↔ k < n := by
  induction n generalizing k xs with
  | zero =>
    match xs with
    | [] => simp at len
    | [p] =>
      constructor
      · intro ok
        have base := viable_mono (Nat.zero_le k) _ ok
        change passesSupport [[p],[p]] = true at base
        rw [singleton_failure] at base
        contradiction
      · omega
    | _ :: _ :: _ => simp at len
  | succ n ih =>
    have pass := identical_pass h (by omega) (n+1+2)
    cases k with
    | zero => exact iff_of_true pass (by omega)
    | succ k =>
      rw [List.replicate_succ] at pass ⊢
      rw [viable,pass,Bool.true_and,List.any_eq_true]
      constructor
      · rintro ⟨p,hp,next⟩
        rw [spaced_restrict h hp] at next
        have e := (ih k _ (spaced_choice h hp).2
          (by rw [List.length_erase_of_mem hp,len]; omega)).mp next
        omega
      · intro lt
        obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by omega)
        refine ⟨p,hp,?_⟩
        rw [spaced_restrict h hp]
        apply (ih k _ (spaced_choice h hp).2
          (by rw [List.length_erase_of_mem hp,len]; omega)).mpr
        omega

def seatLine (n : Nat) := (List.range n).map fun i => oddCenter (i,0)

theorem seatLine_spaced (n : Nat) : spaced (seatLine n) := by
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp
  intro i j ne
  exact odd_separated (fun e => ne (congrArg Prod.fst e))

def depthWitness (k : Nat) := List.replicate (k+3) (seatLine (k+2))

theorem depth_strict (k : Nat) :
    viable k (depthWitness k) = true ∧ viable (k+1) (depthWitness k) = false ∧
      domainCount (depthWitness k) = 0 := by
  have e (m : Nat) : viable m (depthWitness k) = true ↔ m < k+1 :=
    seat_threshold (k+1) m _ (seatLine_spaced (k+2)) (by simp [seatLine])
  have fail : viable (k+1) (depthWitness k) = false :=
    Bool.eq_false_iff.mpr (fun ok => (Nat.lt_irrefl _) ((e _).mp ok))
  exact ⟨(e k).mpr (by omega),fail,failed_probe _ _ fail⟩

end SeatThreshold
def capacityLabel {α : Type} (label : Point → α) : Prop :=
  ∀ p q, separated 1 p q → label p ≠ label q

def confined {α : Type} (label : Point → α) (pool : List α) (ds : Domains) : Prop :=
  ∀ xs ∈ ds, ∀ p ∈ xs, label p ∈ pool

theorem confined_after {α : Type} [DecidableEq α] {label : Point → α}
    (safe : capacityLabel label) {pool : List α} {ds : Domains}
    (h : confined label pool ds) (p : Point) :
    confined label (pool.erase (label p)) (restrictAfter p ds) := by
  intro ys hy q hq
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨mem,sep⟩ := List.mem_filter.mp hq
  have ok := of_decide_eq_true sep
  exact (List.mem_erase_of_ne (safe q p ok)).mpr (h xs hx q mem)

theorem capacity_prefix {α : Type} [DecidableEq α] {label : Point → α}
    (safe : capacityLabel label) (ds tail : Domains) (pool : List α)
    (h : confined label pool ds) (short : pool.length < ds.length) :
    domainCount (ds ++ tail) = 0 := by
  generalize len : ds.length = n
  induction n generalizing ds pool tail with
  | zero => omega
  | succ n ih =>
    cases ds with
    | nil => simp at short
    | cons xs ds =>
      rw [List.cons_append,domainCount]
      apply weight_zero
      intro p hp
      have mem := h xs (by simp) p hp
      have rest : confined label pool ds := fun ys hy => h ys (by simp [hy])
      rw [restrictAfter,List.map_append]
      apply ih _ (restrictAfter p tail) _ (confined_after safe rest p)
      case len => simpa [restrictAfter] using len
      simp only [restrictAfter,List.length_map]
      have pos := List.length_pos_of_mem mem
      rw [List.length_erase_of_mem mem]
      rw [List.length_cons] at short
      omega

theorem capacity_sublist {α : Type} [DecidableEq α] {label : Point → α}
    (safe : capacityLabel label) {ds selected : Domains} (sub : selected.Sublist ds)
    (pool : List α) (h : confined label pool selected) (short : pool.length < selected.length) :
    domainCount ds = 0 := by
  obtain ⟨tail,perm⟩ := sub.exists_perm_append
  rw [domain_permutation perm]
  exact capacity_prefix safe selected tail pool h short

def trapped {α : Type} [DecidableEq α] (label : Point → α) (pool : List α) (ds : Domains) :=
  ds.filter fun xs => xs.all fun p => decide (label p ∈ pool)

theorem trapped_confined {α : Type} [DecidableEq α] (label : Point → α)
    (pool : List α) (ds : Domains) : confined label pool (trapped label pool ds) := by
  intro xs hx p hp
  exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 p hp)

theorem trapped_full {α : Type} [DecidableEq α] {label : Point → α} {pool : List α}
    {ds : Domains} (h : confined label pool ds) : trapped label pool ds = ds := by
  apply List.filter_eq_self.mpr
  intro xs hx
  exact List.all_eq_true.mpr (fun p hp => decide_eq_true (h xs hx p hp))

def overloaded {α : Type} [DecidableEq α] (label : Point → α) (pool : List α)
    (ds : Domains) := decide (pool.length < (trapped label pool ds).length)

theorem overload_zero {α : Type} [DecidableEq α] {label : Point → α}
    (safe : capacityLabel label) {pool : List α} {ds : Domains}
    (h : overloaded label pool ds = true) : domainCount ds = 0 :=
  capacity_sublist safe List.filter_sublist pool (trapped_confined label pool ds)
    (of_decide_eq_true h)

theorem necessary_capacity {α : Type} [DecidableEq α] {label : Point → α}
    (safe : capacityLabel label) {ds : Domains} (pos : 0 < domainCount ds) (pool : List α) :
    (trapped label pool ds).length ≤ pool.length := by
  apply Nat.le_of_not_gt
  intro h
  have e := overload_zero safe (pool:=pool) (ds:=ds) (decide_eq_true h)
  omega

theorem point_capacity : capacityLabel (id : Point → Point) := by
  intro p q sep eq
  change p = q at eq
  subst q
  simp [separated,sqDist] at sep

def blockLabel (origin p : Point) : Point :=
  ((p.1-origin.1)/2,(p.2-origin.2)/2)

theorem block_capacity (origin : Point) : capacityLabel (blockLabel origin) := by
  intro p q sep eq
  simp only [blockLabel,Prod.mk.injEq] at eq
  have gap := (unit_gap p q).mp sep
  omega

theorem witness_overload (k : Nat) :
    overloaded id (seatLine (k+2)) (depthWitness k) = true := by
  have h : confined id (seatLine (k+2)) (depthWitness k) := by
    intro xs hx p hp
    have e := (List.mem_replicate.mp hx).2
    exact e ▸ hp
  rw [overloaded,trapped_full h]
  simp [seatLine,depthWitness]

theorem depth_bypass (k : Nat) :
    viable k (depthWitness k) = true ∧ overloaded id (seatLine (k+2)) (depthWitness k) = true :=
  ⟨(depth_strict k).1,witness_overload k⟩

def capacityRun {α : Type} [DecidableEq α] (label : Point → α) (pools : List (List α))
    (ds : Domains) (t : DomainTable) : Nat × DomainTable :=
  if pools.any (fun pool => overloaded label pool ds) then (0,t)
  else supportedRun ds t

theorem capacityRun_correct {α : Type} [DecidableEq α] {label : Point → α}
    (safe : capacityLabel label) (pools : List (List α)) (ds : Domains)
    {t : DomainTable} (ht : consistent t) :
    (capacityRun label pools ds t).1 = domainCount ds ∧
    consistent (capacityRun label pools ds t).2 := by
  unfold capacityRun
  split
  · next hit =>
      obtain ⟨pool,_,over⟩ := List.any_eq_true.mp hit
      exact ⟨(overload_zero safe over).symm,ht⟩
  · exact supportedRun_correct ds ht

theorem bypass_table (k : Nat) (t : DomainTable) :
    capacityRun id [seatLine (k+2)] (depthWitness k) t = (0,t) := by
  simp [capacityRun,witness_overload]

def crowdedRows : Domains :=
  List.replicate 3 [(0,0),(1,0),(4,0),(5,0)] ++ [[(8,0),(10,0)]]

theorem local_bottleneck :
    passesSupport crowdedRows = true ∧
    overloaded (blockLabel (0,0)) [(0,0),(2,0),(4,0),(5,0)] crowdedRows = false ∧
    overloaded (blockLabel (0,0)) [(0,0),(2,0)] crowdedRows = true := by
  decide

theorem crowded_zero : domainCount crowdedRows = 0 :=
  overload_zero (block_capacity (0,0)) local_bottleneck.2.2

def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: xs =>
    let tail := selections xs
    tail ++ tail.map (List.cons a)

theorem selection_sound {α : Type} {xs ys : List α} (h : ys ∈ selections xs) :
    ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    simp [selections] at h
    subst ys
    exact .slnil
  | cons a xs ih =>
    rw [selections,List.mem_append] at h
    rcases h with skip | take
    · exact .cons a (ih skip)
    · obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp take
      exact .cons₂ a (ih mem)

theorem selection_complete {α : Type} {xs ys : List α} (h : ys.Sublist xs) :
    ys ∈ selections xs := by
  induction h with
  | slnil => simp [selections]
  | cons a _ ih => exact List.mem_append.mpr (Or.inl ih)
  | cons₂ a _ ih =>
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

theorem selection_count {α : Type} (xs : List α) :
    (selections xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [selections,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

def uniqueLabels {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs =>
    let tail := uniqueLabels xs
    if a ∈ tail then tail else a :: tail

theorem unique_mem {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ uniqueLabels xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [uniqueLabels,List.mem_cons]
    split
    · next h =>
        constructor
        · exact fun ha => Or.inr (ih.mp ha)
        · rintro (rfl | ha)
          · exact h
          · exact ih.mpr ha
    · rw [List.mem_cons,ih]

theorem unique_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (uniqueLabels xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [uniqueLabels]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def rowUnion {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :=
  uniqueLabels (ds.flatten.map label)

theorem union_confined {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    confined label (rowUnion label ds) ds := by
  intro xs hx p hp
  exact (unique_mem _ _).mpr (List.mem_map.mpr ⟨p,List.mem_flatten.mpr ⟨xs,hx,hp⟩,rfl⟩)

theorem union_minimal {α : Type} [DecidableEq α] {label : Point → α} {ds : Domains}
    {pool : List α} (h : confined label pool ds) :
    (rowUnion label ds).length ≤ pool.length := by
  have sub : rowUnion label ds ⊆ pool := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((unique_mem _ _).mp ha)
    obtain ⟨xs,hx,mem⟩ := List.mem_flatten.mp hp
    exact h xs hx p mem
  rcases capacity_cases (unique_nodup _) pool sub with lt | perm
  · exact Nat.le_of_lt lt
  · exact Nat.le_of_eq perm.length_eq

def findShortage {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :=
  (selections ds).find? fun rows => decide ((rowUnion label rows).length < rows.length)

theorem trapped_lower {α : Type} [DecidableEq α] {label : Point → α} {ds rows : Domains}
    {pool : List α} (sub : rows.Sublist ds) (h : confined label pool rows) :
    rows.length ≤ (trapped label pool ds).length := by
  have le : (trapped label pool rows).length ≤ (trapped label pool ds).length :=
    (sub.filter _).length_le
  rwa [trapped_full h] at le

theorem shortage_certificate {α : Type} [DecidableEq α] {label : Point → α}
    {ds rows : Domains} (found : findShortage label ds = some rows) :
    rows.Sublist ds ∧ (rowUnion label rows).length < rows.length := by
  unfold findShortage at found
  have test := List.find?_some found
  exact ⟨selection_sound (List.mem_of_find?_eq_some found),
    of_decide_eq_true test⟩

theorem shortage_iff {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    (findShortage label ds).isSome = true ↔ ∃ pool, overloaded label pool ds = true := by
  rw [findShortage,List.find?_isSome]
  constructor
  · rintro ⟨rows,mem,hit⟩
    have le := trapped_lower (selection_sound mem) (union_confined label rows)
    exact ⟨rowUnion label rows,decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hit) le)⟩
  · rintro ⟨pool,hit⟩
    have le := union_minimal (trapped_confined label pool ds)
    exact ⟨trapped label pool ds,selection_complete List.filter_sublist,
      decide_eq_true (Nat.lt_of_le_of_lt le (of_decide_eq_true hit))⟩

def visitSelections {α β : Type} (test : β → Bool) :
    List α → (List α → β) → Option β × Nat
  | [], build =>
    let item := build []
    (if test item then some item else none,1)
  | a :: xs, build =>
    let first := visitSelections test xs build
    match first.1 with
    | some item => (some item,first.2)
    | none =>
      let next := visitSelections test xs (fun ys => build (a :: ys))
      (next.1,first.2 + next.2)

theorem visit_exact {α β : Type} (test : β → Bool) (xs : List α) (build : List α → β) :
    (visitSelections test xs build).1 = ((selections xs).map build).find? test := by
  induction xs generalizing build with
  | nil => simp [visitSelections,selections,List.find?]
  | cons a xs ih =>
    rw [visitSelections,selections,List.map_append,List.find?_append,List.map_map]
    simp only [← ih,Function.comp_def]
    cases (visitSelections test xs build).1 <;> rfl

theorem visit_bounds {α β : Type} (test : β → Bool) (xs : List α) (build : List α → β) :
    1 ≤ (visitSelections test xs build).2 ∧
      (visitSelections test xs build).2 ≤ 2^xs.length := by
  induction xs generalizing build with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a xs ih =>
    have left := ih build
    have right := ih (fun ys => build (a :: ys))
    rw [visitSelections,List.length_cons,Nat.pow_succ]
    cases (visitSelections test xs build).1 <;> simp only <;> omega

theorem visit_miss {α β : Type} (test : β → Bool) (xs : List α) (build : List α → β)
    (miss : (visitSelections test xs build).1 = none) :
    (visitSelections test xs build).2 = 2^xs.length := by
  induction xs generalizing build with
  | nil => rfl
  | cons a xs ih =>
    rw [visitSelections] at miss ⊢
    cases e : (visitSelections test xs build).1 with
    | some item => simp [e] at miss
    | none =>
      simp only [e] at miss ⊢
      rw [ih _ e,ih _ miss,List.length_cons,Nat.pow_succ]
      omega

theorem visit_first {α β : Type} (test : β → Bool) (xs : List α) (build : List α → β)
    (hit : test (build []) = true) :
    visitSelections test xs build = (some (build []),1) := by
  induction xs with
  | nil => simp [visitSelections,hit]
  | cons a xs ih => simp only [visitSelections,ih]

theorem visit_skip {α β : Type} (test : β → Bool) (front back : List α)
    (build : List α → β) (item : β)
    (found : (visitSelections test back build).1 = some item) :
    visitSelections test (front ++ back) build = visitSelections test back build := by
  induction front with
  | nil => rfl
  | cons a front ih =>
    rw [List.cons_append,visitSelections,ih,found]
    exact Prod.ext found.symm rfl

def shortageSearch {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :=
  visitSelections (fun rows => decide ((rowUnion label rows).length < rows.length)) ds id

theorem shortageSearch_eq {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    (shortageSearch label ds).1 = findShortage label ds := by
  rw [shortageSearch,visit_exact,List.map_id]
  rfl

theorem search_miss_cost {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains)
    (miss : (shortageSearch label ds).1 = none) :
    (shortageSearch label ds).2 = 2^ds.length :=
  visit_miss _ _ _ miss

theorem search_suffix {α : Type} [DecidableEq α] (label : Point → α)
    (front back rows : Domains) (found : findShortage label back = some rows) :
    shortageSearch label (front ++ back) = shortageSearch label back := by
  rw [← shortageSearch_eq] at found
  exact visit_skip _ _ _ _ _ found

def deficient {α : Type} [DecidableEq α] (label : Point → α) (rows : Domains) :=
  decide ((rowUnion label rows).length < rows.length)

theorem union_append_lower {α : Type} [DecidableEq α] (label : Point → α)
    (chosen extra : Domains) :
    (rowUnion label chosen).length ≤ (rowUnion label (chosen ++ extra)).length := by
  apply union_minimal
  intro xs hx
  exact union_confined label (chosen ++ extra) xs (List.mem_append.mpr (Or.inl hx))

theorem safe_extension {α : Type} [DecidableEq α] (label : Point → α)
    (chosen todo : Domains)
    (safe : chosen.length + todo.length ≤ (rowUnion label chosen).length)
    {extra : Domains} (sub : extra.Sublist todo) :
    deficient label (chosen ++ extra) = false := by
  have a := union_append_lower label chosen extra
  have b := sub.length_le
  unfold deficient
  rw [List.length_append]
  exact decide_eq_false (by omega)

def remainingSearch {α : Type} [DecidableEq α] (label : Point → α)
    (todo chosen : Domains) :=
  ((selections todo).map (fun extra => chosen ++ extra)).find? (deficient label)

theorem safe_branch {α : Type} [DecidableEq α] (label : Point → α)
    (todo chosen : Domains)
    (safe : chosen.length + todo.length ≤ (rowUnion label chosen).length) :
    remainingSearch label todo chosen = none := by
  apply List.find?_eq_none.mpr
  intro rows mem
  obtain ⟨extra,h,rfl⟩ := List.mem_map.mp mem
  rw [safe_extension label chosen todo safe (selection_sound h)]
  decide

theorem remaining_split {α : Type} [DecidableEq α] (label : Point → α)
    (xs : List Point) (todo chosen : Domains) :
    remainingSearch label (xs :: todo) chosen =
      (remainingSearch label todo chosen).or (remainingSearch label todo (chosen ++ [xs])) := by
  unfold remainingSearch
  simp only [selections,List.map_append,List.find?_append,List.map_map,Function.comp_def,
    List.append_assoc,List.singleton_append]

def branchSearch {α : Type} [DecidableEq α] (label : Point → α) :
    Domains → Domains → Option Domains × Nat
  | [], chosen => (if deficient label chosen then some chosen else none,1)
  | xs :: todo, chosen =>
    if chosen.length + (xs :: todo).length ≤ (rowUnion label chosen).length then (none,1)
    else
      let left := branchSearch label todo chosen
      match left.1 with
      | some rows => (some rows,left.2+1)
      | none =>
        let right := branchSearch label todo (chosen ++ [xs])
        (right.1,left.2+right.2+1)

theorem branch_exact {α : Type} [DecidableEq α] (label : Point → α)
    (todo chosen : Domains) :
    (branchSearch label todo chosen).1 = remainingSearch label todo chosen := by
  induction todo generalizing chosen with
  | nil => simp [branchSearch,remainingSearch,selections,List.find?]
  | cons xs todo ih =>
    rw [branchSearch]
    split
    · next safe => exact (safe_branch label _ _ safe).symm
    · rw [remaining_split,← ih,← ih]
      dsimp only; cases (branchSearch label todo chosen).1 <;> rfl

theorem branch_bounds {α : Type} [DecidableEq α] (label : Point → α)
    (todo chosen : Domains) :
    1 ≤ (branchSearch label todo chosen).2 ∧
    (branchSearch label todo chosen).2 + 1 ≤ 2^(todo.length+1) := by
  induction todo generalizing chosen with
  | nil => exact ⟨by simp [branchSearch],by simp [branchSearch]⟩
  | cons xs todo ih =>
    have l := ih chosen
    have r := ih (chosen ++ [xs])
    rw [branchSearch,List.length_cons,Nat.pow_succ]
    split
    · simp only; omega
    · dsimp only; cases (branchSearch label todo chosen).1 <;> simp only <;> omega

theorem branch_first {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    (branchSearch label ds []).1 = findShortage label ds := by
  rw [branch_exact]
  simp [remainingSearch,findShortage,deficient]
  rfl

def addLabels {α : Type} [DecidableEq α] (label : Point → α) :
    List Point → List α → List α
  | [], seen => seen
  | p :: ps, seen =>
    addLabels label ps (if label p ∈ seen then seen else label p :: seen)

theorem addLabels_mem {α : Type} [DecidableEq α] (label : Point → α)
    (xs : List Point) (seen : List α) (a : α) :
    a ∈ addLabels label xs seen ↔ a ∈ seen ∨ a ∈ xs.map label := by
  induction xs generalizing seen with
  | nil => simp [addLabels]
  | cons p ps ih =>
    rw [addLabels,ih,List.map_cons,List.mem_cons]
    split
    · next present =>
        constructor
        · exact fun h => h.imp_right Or.inr
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl present
          · exact Or.inr h
    · rw [List.mem_cons,or_assoc,or_left_comm]

theorem addLabels_unique {α : Type} [DecidableEq α] (label : Point → α)
    (xs : List Point) {seen : List α} (nd : seen.Nodup) :
    (addLabels label xs seen).Nodup := by
  induction xs generalizing seen with
  | nil => exact nd
  | cons p ps ih =>
    rw [addLabels]
    apply ih
    split
    · exact nd
    · exact List.nodup_cons.mpr ⟨by assumption,nd⟩

def tracksLabels {α : Type} [DecidableEq α] (label : Point → α)
    (chosen : Domains) (seen : List α) : Prop :=
  seen.Nodup ∧ ∀ a, a ∈ seen ↔ a ∈ chosen.flatten.map label

theorem tracks_empty {α : Type} [DecidableEq α] (label : Point → α) :
    tracksLabels label [] [] := by simp [tracksLabels]

theorem tracks_add {α : Type} [DecidableEq α] {label : Point → α}
    {chosen : Domains} {seen : List α} (h : tracksLabels label chosen seen)
    (xs : List Point) :
    tracksLabels label (chosen ++ [xs]) (addLabels label xs seen) := by
  refine ⟨addLabels_unique _ _ h.1,fun a => ?_⟩
  rw [addLabels_mem,h.2]
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.map_append,List.mem_append]

theorem tracks_size {α : Type} [DecidableEq α] {label : Point → α}
    {chosen : Domains} {seen : List α} (h : tracksLabels label chosen seen) :
    seen.length = (rowUnion label chosen).length := by
  have eq (a : α) : a ∈ seen ↔ a ∈ rowUnion label chosen :=
    (h.2 a).trans (unique_mem _ _).symm
  have fwd := capacity_cases h.1 (rowUnion label chosen) (fun a ha => (eq a).mp ha)
  have rev := capacity_cases (unique_nodup (chosen.flatten.map label)) seen
    (fun a ha => (eq a).mpr ha)
  rcases fwd with lt | perm
  · rcases rev with gt | perm
    · exact False.elim (Nat.lt_asymm lt gt)
    · exact perm.length_eq.symm
  · exact perm.length_eq

structure SizedLabels (α : Type) where
  items : List α
  size : Nat
  exactSize : size = items.length

def measureLabels {α : Type} (xs : List α) : SizedLabels α :=
  ⟨xs,xs.length,rfl⟩

theorem sized_ext {α : Type} {a b : SizedLabels α} (e : a.items = b.items) : a = b := by
  cases a with
  | mk xs m hm =>
    cases b with
    | mk ys n hn =>
      change xs = ys at e
      subst ys
      subst m
      subst n
      rfl

theorem measure_items {α : Type} (s : SizedLabels α) : measureLabels s.items = s :=
  sized_ext rfl

def rememberLabel {α : Type} [DecidableEq α] (a : α) (s : SizedLabels α) : SizedLabels α :=
  if a ∈ s.items then s
  else ⟨a :: s.items,s.size+1,by rw [List.length_cons,s.exactSize]⟩

theorem remember_items {α : Type} [DecidableEq α] (a : α) (s : SizedLabels α) :
    (rememberLabel a s).items = if a ∈ s.items then s.items else a :: s.items := by
  unfold rememberLabel
  split <;> rfl

theorem remember_size {α : Type} [DecidableEq α] (a : α) (s : SizedLabels α) :
    (rememberLabel a s).size = s.size + (if a ∈ s.items then 0 else 1) := by
  unfold rememberLabel
  split <;> rfl

theorem remember_twice {α : Type} [DecidableEq α] (a : α) (s : SizedLabels α) :
    rememberLabel a (rememberLabel a s) = rememberLabel a s := by
  have mem : a ∈ (rememberLabel a s).items := by
    rw [remember_items]
    split <;> simp_all
  exact if_pos mem

def rememberRow {α : Type} [DecidableEq α] (label : Point → α) :
    List Point → SizedLabels α → SizedLabels α
  | [], s => s
  | p :: ps, s => rememberRow label ps (rememberLabel (label p) s)

theorem rememberRow_items {α : Type} [DecidableEq α] (label : Point → α)
    (xs : List Point) (s : SizedLabels α) :
    (rememberRow label xs s).items = addLabels label xs s.items := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih => rw [rememberRow,ih,remember_items,addLabels]

theorem rememberRow_size {α : Type} [DecidableEq α] (label : Point → α)
    (xs : List Point) (s : SizedLabels α) :
    s.size ≤ (rememberRow label xs s).size ∧
      (rememberRow label xs s).size ≤ s.size + xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons p xs ih =>
    have step := ih (rememberLabel (label p) s)
    rw [remember_size] at step
    rw [rememberRow,List.length_cons]
    split at step <;> omega

theorem rememberRow_append {α : Type} [DecidableEq α] (label : Point → α)
    (xs ys : List Point) (s : SizedLabels α) :
    rememberRow label (xs ++ ys) s = rememberRow label ys (rememberRow label xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih => rw [List.cons_append,rememberRow,rememberRow,ih]

theorem rememberRow_measure {α : Type} [DecidableEq α] (label : Point → α)
    (xs : List Point) (seen : List α) :
    rememberRow label xs (measureLabels seen) = measureLabels (addLabels label xs seen) :=
  sized_ext (rememberRow_items label xs (measureLabels seen))

def sizedSearch {α : Type} [DecidableEq α] (label : Point → α) :
    Domains → Domains → SizedLabels α → Nat → Nat → Option Domains × Nat
  | [], rev, seen, chosenSize, _ =>
    (if seen.size < chosenSize then some rev.reverse else none,1)
  | xs :: todo, rev, seen, chosenSize, remaining =>
    if chosenSize + remaining ≤ seen.size then (none,1)
    else
      let left := sizedSearch label todo rev seen chosenSize (remaining-1)
      match left.1 with
      | some rows => (some rows,left.2+1)
      | none =>
        let right := sizedSearch label todo (xs :: rev) (rememberRow label xs seen)
          (chosenSize+1) (remaining-1)
        (right.1,left.2+right.2+1)

def deltaSearch {α : Type} [DecidableEq α] (label : Point → α) :
    Domains → Domains → List α → Nat → Nat → Option Domains × Nat
  | [], rev, seen, chosenSize, _ =>
    (if seen.length < chosenSize then some rev.reverse else none,1)
  | xs :: todo, rev, seen, chosenSize, remaining =>
    if chosenSize + remaining ≤ seen.length then (none,1)
    else
      let left := deltaSearch label todo rev seen chosenSize (remaining-1)
      match left.1 with
      | some rows => (some rows,left.2+1)
      | none =>
        let right := deltaSearch label todo (xs :: rev) (addLabels label xs seen)
          (chosenSize+1) (remaining-1)
        (right.1,left.2+right.2+1)

theorem delta_exact {α : Type} [DecidableEq α] (label : Point → α)
    (todo chosen : Domains) (seen : List α) (h : tracksLabels label chosen seen) :
    deltaSearch label todo chosen.reverse seen chosen.length todo.length =
      branchSearch label todo chosen := by
  induction todo generalizing chosen seen with
  | nil =>
    simp [deltaSearch,branchSearch,deficient,tracks_size h]
  | cons xs todo ih =>
    have left := ih chosen seen h
    have right := ih _ _ (tracks_add h xs)
    simp only [List.reverse_append,show [xs].reverse = [xs] by rfl,List.singleton_append,
      List.length_append,List.length_singleton] at right
    rw [deltaSearch,branchSearch,tracks_size h]
    simp only [List.length_cons,Nat.add_sub_cancel,left,right]

theorem sized_matches_delta {α : Type} [DecidableEq α] (label : Point → α)
    (todo rev : Domains) (s : SizedLabels α) (chosenSize remaining : Nat) :
    sizedSearch label todo rev s chosenSize remaining =
      deltaSearch label todo rev s.items chosenSize remaining := by
  induction todo generalizing rev s chosenSize remaining with
  | nil => simp [sizedSearch,deltaSearch,s.exactSize]
  | cons xs todo ih =>
    rw [sizedSearch,deltaSearch,s.exactSize]
    simp only [ih,rememberRow_items]

def countedSearch {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :=
  sizedSearch label ds [] (measureLabels []) 0 ds.length

def incrementalSearch {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :=
  deltaSearch label ds [] [] 0 ds.length

theorem counted_eq {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    countedSearch label ds = incrementalSearch label ds :=
  sized_matches_delta label ds [] (measureLabels []) 0 ds.length

theorem incremental_eq {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    incrementalSearch label ds = branchSearch label ds [] :=
  delta_exact label ds [] [] (tracks_empty label)

theorem incremental_first {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    (incrementalSearch label ds).1 = findShortage label ds := by
  rw [incremental_eq,branch_first]

def scanCapacity {α : Type} [DecidableEq α] (limit : Nat) (label : Point → α)
    (ds : Domains) : Option Domains :=
  if (rowUnion label ds).length < ds.length then some ds
  else if ds.length ≤ limit then (incrementalSearch label ds).1 else none

theorem scan_sound {α : Type} [DecidableEq α] {limit : Nat} {label : Point → α}
    {ds rows : Domains} (hit : scanCapacity limit label ds = some rows) :
    rows.Sublist ds ∧ (rowUnion label rows).length < rows.length := by
  unfold scanCapacity at hit
  rw [incremental_first] at hit
  split at hit
  · next short =>
      have eq := Option.some.inj hit
      subst rows
      exact ⟨.refl _,short⟩
  · split at hit
    · exact shortage_certificate hit
    · contradiction

theorem scan_complete {α : Type} [DecidableEq α] {limit : Nat} {label : Point → α}
    {ds : Domains} (small : ds.length ≤ limit) {pool : List α}
    (over : overloaded label pool ds = true) : (scanCapacity limit label ds).isSome = true := by
  unfold scanCapacity
  rw [incremental_first]
  split
  · rfl
  · exact (shortage_iff label ds).mpr ⟨pool,over⟩

theorem scan_zero {α : Type} [DecidableEq α] {limit : Nat} {label : Point → α}
    (safe : capacityLabel label) {ds rows : Domains}
    (hit : scanCapacity limit label ds = some rows) : domainCount ds = 0 := by
  obtain ⟨sub,short⟩ := scan_sound hit
  exact capacity_sublist safe sub _ (union_confined label rows) short

def autoCapacity {α : Type} [DecidableEq α] (limit : Nat) (label : Point → α)
    (ds : Domains) (t : DomainTable) : Nat × DomainTable :=
  match scanCapacity limit label ds with
  | some _ => (0,t)
  | none => supportedRun ds t

theorem auto_correct {α : Type} [DecidableEq α] (limit : Nat) {label : Point → α}
    (safe : capacityLabel label) (ds : Domains) {t : DomainTable} (ht : consistent t) :
    (autoCapacity limit label ds t).1 = domainCount ds ∧
    consistent (autoCapacity limit label ds t).2 := by
  unfold autoCapacity
  cases h : scanCapacity limit label ds with
  | some rows => exact ⟨(scan_zero safe h).symm,ht⟩
  | none => exact supportedRun_correct ds ht

theorem automatic_depth_witness (k limit : Nat) :
    scanCapacity limit id (depthWitness k) = some (depthWitness k) := by
  have h : confined id (seatLine (k+2)) (depthWitness k) := by
    intro xs hx p hp
    exact (List.mem_replicate.mp hx).2 ▸ hp
  have le := union_minimal h
  have short : (seatLine (k+2)).length < (depthWitness k).length := by simp [depthWitness,seatLine]
  exact if_pos (Nat.lt_of_le_of_lt le short)

theorem crowded_scan :
    scanCapacity 3 (blockLabel (0,0)) crowdedRows = none ∧
    scanCapacity 4 (blockLabel (0,0)) crowdedRows =
      some (List.replicate 3 [(0,0),(1,0),(4,0),(5,0)]) := by decide

theorem search_certificate {α : Type} [DecidableEq α] {label : Point → α}
    {ds rows : Domains} (found : (shortageSearch label ds).1 = some rows) :
    rows.Sublist ds ∧ (rowUnion label rows).length < rows.length :=
  shortage_certificate ((shortageSearch_eq _ _).symm.trans found)

theorem search_exact {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    (shortageSearch label ds).1.isSome = true ↔ ∃ pool, overloaded label pool ds = true := by
  rw [shortageSearch_eq,shortage_iff]

theorem search_cost {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains) :
    1 ≤ (shortageSearch label ds).2 ∧ (shortageSearch label ds).2 ≤ 2^ds.length :=
  visit_bounds _ _ _

theorem empty_last_cost {α : Type} [DecidableEq α] (label : Point → α) (front : Domains) :
    shortageSearch label (front ++ [[]]) = (some [[]],2) := by
  have base : shortageSearch label [[]] = (some [[]],2) := by rfl
  have e : findShortage label [[]] = some [[]] := by rw [← shortageSearch_eq,base]
  rw [search_suffix label front _ _ e,base]

theorem twoSeats_search (front : Domains) :
    shortageSearch id (front ++ twoSeats) = (some twoSeats,8) := by
  have e : findShortage id twoSeats = some twoSeats := by decide
  rw [search_suffix id front _ _ e]
  decide

theorem crowded_search_cost :
    shortageSearch (blockLabel (0,0)) crowdedRows =
      (some (List.replicate 3 [(0,0),(1,0),(4,0),(5,0)]),15) := by decide

theorem closed_cost {α : Type} [DecidableEq α] (label : Point → α)
    (todo chosen : Domains)
    (safe : chosen.length + todo.length ≤ (rowUnion label chosen).length) :
    branchSearch label todo chosen = (none,1) := by
  cases todo with
  | nil =>
    have e := safe_extension label chosen [] safe (List.Sublist.refl [])
    rw [List.append_nil] at e
    simp [branchSearch,e]
  | cons xs todo => rw [branchSearch,if_pos safe]

theorem abundant_cost {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains)
    (large : ∀ xs ∈ ds, ds.length ≤ (rowUnion label [xs]).length) :
    branchSearch label ds [] = (none,2*ds.length+1) := by
  induction ds with
  | nil => rfl
  | cons xs ds ih =>
    have left := ih (fun ys hy => Nat.le_trans (Nat.le_succ _) (large ys (by simp [hy])))
    have size := large xs (by simp)
    have right := closed_cost label ds [xs] (by simp only [List.length_cons,List.length_nil] at *; omega)
    have no : ¬ (([] : Domains).length + (xs :: ds).length ≤ (rowUnion label []).length) := by
      simp [rowUnion,uniqueLabels]
    rw [branchSearch,if_neg no]
    simp only [left,List.nil_append,right,List.length_cons]
    congr 1

theorem abundant_miss {α : Type} [DecidableEq α] (label : Point → α) (ds : Domains)
    (large : ∀ xs ∈ ds, ds.length ≤ (rowUnion label [xs]).length) :
    shortageSearch label ds = (none,2^ds.length) := by
  have miss : (shortageSearch label ds).1 = none := by
    rw [shortageSearch_eq,← branch_first,abundant_cost label ds large]
  exact Prod.ext miss (search_miss_cost label ds miss)

theorem unique_fixed {α : Type} [DecidableEq α] {xs : List α} (nd : xs.Nodup) :
    uniqueLabels xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [uniqueLabels,ih tail,if_neg fresh]

def fullSeats (n : Nat) := List.replicate n (seatLine n)

theorem fullSeats_large (n : Nat) :
    ∀ xs ∈ fullSeats n, (fullSeats n).length ≤ (rowUnion id [xs]).length := by
  intro xs h
  have eq := (List.mem_replicate.mp h).2
  rw [eq]
  simp only [fullSeats,List.length_replicate,rowUnion,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.map_id,unique_fixed (spaced_unique (seatLine_spaced n))]
  simp [seatLine]

theorem fullSeats_comparison (n : Nat) :
    branchSearch id (fullSeats n) [] = (none,2*n+1) ∧
    shortageSearch id (fullSeats n) = (none,2^n) := by
  have a := abundant_cost id _ (fullSeats_large n)
  have b := abundant_miss id _ (fullSeats_large n)
  simpa only [fullSeats,List.length_replicate] using And.intro a b

def quadrant (r : Int) (p : Point) : Bool × Bool :=
  (decide (p.1 > 2*r), decide (p.2 > 2*r))

theorem square_bound {x r : Int} (lo : -r ≤ x) (hi : x ≤ r) : x^2 ≤ r^2 := by
  have h := Int.mul_nonneg (show 0 ≤ r-x by omega) (show 0 ≤ r+x by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm x r] at h
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  omega

theorem product_square (a b : Int) : (a*b)^2 = a^2*b^2 := by
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  rw [Int.mul_assoc,← Int.mul_assoc b a b,Int.mul_comm b a,Int.mul_assoc a b b,Int.mul_assoc]

theorem quadrant_ne {r : Int} {p q : Point} (hr : 0 < r)
    (hp : inside (4*r) r p = true) (hq : inside (4*r) r q = true)
    (sep : separated r p q) : quadrant r p ≠ quadrant r q := by
  intro eq
  simp [quadrant] at eq
  simp [inside] at hp hq
  have hx : (p.1-q.1)^2 ≤ r^2 := square_bound (by omega) (by omega)
  have hy : (p.2-q.2)^2 ≤ r^2 := square_bound (by omega) (by omega)
  have pos := Int.mul_pos hr hr
  unfold separated sqDist at sep
  rw [product_square] at sep
  have two : (2:Int)^2 = 4 := rfl
  have sq : r^2 = r*r := by simp [Int.pow_succ]
  rw [two] at sep
  omega

theorem quadrant_nodup {r : Int} {ps : List Point} (h : valid (4*r) r ps) :
    (ps.map (quadrant r)).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hr, bounds, pairs⟩ := h
    rw [List.pairwise_cons] at pairs
    simp only [List.forall_mem_cons] at bounds
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ⟨hr, bounds.2, pairs.2⟩⟩
    intro mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    exact quadrant_ne hr bounds.1 (bounds.2 q hq) (pairs.1 q hq) eq.symm

theorem quadrant_capacity {r s : Int} {ps : List Point} (side : s ≤ 4*r)
    (ok : check s r ps = true) :
    ps.length < 4 ∨ (ps.map (quadrant r)).Perm boxes := by
  have nd := quadrant_nodup ((check_iff _ _ _).mp (larger_square ok side))
  have all : ps.map (quadrant r) ⊆ boxes := by
    rintro ⟨a,b⟩ _
    cases a <;> cases b <;> decide
  have bound := capacity_cases nd boxes all
  rw [List.length_map] at bound
  exact bound

theorem scaled_upper {r s : Int} {ps : List Point} (side : s ≤ 4*r)
    (ok : check s r ps = true) : ps.length ≤ 4 := by
  rcases quadrant_capacity side ok with lt | perm
  · omega
  · simpa [boxes] using Nat.le_of_eq perm.length_eq

def dilate (k : Int) (p : Point) : Point := (k*p.1,k*p.2)

theorem distance_dilate (k : Int) (p q : Point) :
    sqDist (dilate k p) (dilate k q) = k^2 * sqDist p q := by
  simp only [sqDist,dilate,← Int.mul_sub,product_square,Int.mul_add]

theorem valid_dilate {s r k : Int} {ps : List Point} (hk : 0 < k)
    (ok : valid s r ps) : valid (k*s) (k*r) (ps.map (dilate k)) := by
  refine ⟨Int.mul_pos hk ok.1,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have b := ok.2.1 q hq
    simp only [inside,dilate,decide_eq_true_eq,← Int.mul_add] at b ⊢
    have mono := fun {a b : Int} (h : a ≤ b) => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hk)
    exact ⟨mono b.1,mono b.2.1,mono b.2.2.1,mono b.2.2.2⟩
  · rw [List.pairwise_map]
    refine ok.2.2.imp ?_
    intro p q sep
    unfold separated at *
    rw [distance_dilate,← Int.mul_assoc,Int.mul_comm 2 k,Int.mul_assoc,product_square]
    have pos : 0 < k^2 := by simpa [Int.pow_succ] using Int.mul_pos hk hk
    exact Int.mul_le_mul_of_nonneg_left sep (Int.le_of_lt pos)

theorem scaled_optimum {r : Int} (hr : 0 < r) :
    (∃ ps, check (4*r) r ps = true ∧ ps.length = 4) ∧
    ∀ ps, check (4*r) r ps = true → ps.length ≤ 4 := by
  have h := valid_dilate hr ((check_iff _ _ _).mp four)
  rw [Int.mul_comm r 4,Int.mul_one] at h
  exact ⟨⟨_,(check_iff _ _ _).mpr h,rfl⟩,fun _ ok => scaled_upper (Int.le_refl _) ok⟩

theorem separate_members {r s : Int} {ps : List Point} (h : valid s r ps)
    {p q : Point} (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q) : separated r p q := by
  induction ps with
  | nil => simp at hp
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h.2.2
    rcases List.mem_cons.mp hp with rfl | hp
    · exact first q ((List.mem_cons.mp hq).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp hq with rfl | hq
    · unfold separated
      rw [sqDist_comm]
      exact first p ((List.mem_cons.mp hp).resolve_left ne)
    exact ih ⟨h.1,fun x hx => h.2.1 x (by simp [hx]),rest⟩ hp hq

theorem transverse_bound {r y z : Int} (yr : -r ≤ y ∧ y ≤ r)
    (yz : -z ≤ y ∧ y ≤ z) : y^2 ≤ r*z := by
  by_cases hy : 0 ≤ y
  · have a := Int.mul_le_mul_of_nonneg_right yr.2 hy
    have b := Int.mul_le_mul_of_nonneg_left yz.2 (show 0 ≤ r by omega)
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
    omega
  · have hn : 0 ≤ -y := by omega
    have a := Int.mul_le_mul_of_nonneg_right (show -y ≤ r by omega) hn
    have b := Int.mul_le_mul_of_nonneg_left (show -y ≤ z by omega) (show 0 ≤ r by omega)
    simp only [Int.neg_mul_neg] at a
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
    omega

theorem inset_bound {r x y z : Int} (hr : 0 < r) (hx : -2*r ≤ x ∧ x ≤ 0)
    (yr : -r ≤ y ∧ y ≤ r) (yz : -z ≤ y ∧ y ≤ z)
    (sep : (2*r)^2 ≤ x^2 + y^2) : 2*(2*r+x) ≤ z := by
  have t := transverse_bound yr yz
  have u := transverse_bound (r := 2*r) (y := x) (z := -x)
    (by omega) (by omega)
  apply Int.le_of_mul_le_mul_left _ hr
  rw [Int.mul_neg,Int.mul_assoc] at u
  rw [product_square,show (2:Int)^2 = 4 by rfl,show r^2 = r*r by simp [Int.pow_succ]] at sep
  rw [← Int.mul_assoc r 2, Int.mul_comm r 2,Int.mul_assoc 2 r,Int.mul_add,← Int.mul_assoc r 2 r,Int.mul_comm r 2,
    Int.mul_assoc 2 r r]
  omega

theorem quadrant_point {r : Int} {ps : List Point} (ok : check (4*r) r ps = true)
    (len : ps.length = 4) (i j : Bool) :
    ∃ p ∈ ps, quadrant r p = (i,j) := by
  have perm := (quadrant_capacity (Int.le_refl _) ok).resolve_left (by omega)
  apply List.mem_map.mp
  apply perm.mem_iff.mpr
  cases i <;> cases j <;> decide

theorem scaled_unique {r : Int} {ps : List Point} (ok : check (4*r) r ps = true)
    (len : ps.length = 4) : ps.Perm (corners.map (dilate r)) := by
  have v := (check_iff _ _ _).mp ok
  have hr := v.1
  obtain ⟨a,ma,qa⟩ := quadrant_point ok len false false
  have ba := v.2.1 a ma
  obtain ⟨b,mb,qb⟩ := quadrant_point ok len true false
  have bb := v.2.1 b mb
  obtain ⟨c,mc,qc⟩ := quadrant_point ok len false true
  have bc := v.2.1 c mc
  obtain ⟨d,md,qd⟩ := quadrant_point ok len true true
  have bd := v.2.1 d md
  have sab := separate_members v ma mb (by intro eq; rw [eq,qb] at qa; contradiction)
  have scd := separate_members v mc md (by intro eq; rw [eq,qd] at qc; contradiction)
  have sac := separate_members v ma mc (by intro eq; rw [eq,qc] at qa; contradiction)
  have sbd := separate_members v mb md (by intro eq; rw [eq,qd] at qb; contradiction)
  simp [inside,quadrant] at ba bb bc bd qa qb qc qd
  unfold separated sqDist at sab scd sac sbd
  rw [Int.add_comm] at sac sbd
  have iab := inset_bound (z := a.2+b.2-2*r) hr (sep := sab) (by omega) (by omega) (by omega)
  have icd := inset_bound (z := 6*r-c.2-d.2) hr (sep := scd) (by omega) (by omega) (by omega)
  have iac := inset_bound (z := a.1+c.1-2*r) hr (sep := sac) (by omega) (by omega) (by omega)
  have ibd := inset_bound (z := 6*r-b.1-d.1) hr (sep := sbd) (by omega) (by omega) (by omega)
  have all : ps.Perm [a,b,c,d] := by
    have nd : [a,b,c,d].Nodup := by
      simp [Prod.ext_iff]
      all_goals omega
    have sub : [a,b,c,d] ⊆ ps := by
      intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    exact ((capacity_cases nd ps sub).resolve_left (by simp [len])).symm
  suffices [a,b,c,d] = corners.map (dilate r) by rw [← this]; exact all
  simp only [corners,List.map_cons,List.map_nil,dilate,List.cons.injEq,Prod.ext_iff,
    Int.mul_one,Int.mul_comm r 3]
  simp [Prod.ext_iff]
  all_goals omega

-- Coordinates are measured in units of the disk radius.
structure FractionCenter where
  num : Point
  den : Int
  positive : 0 < den

def commonScale : List FractionCenter → Int
  | [] => 1
  | p::ps => p.den * commonScale ps

theorem common_positive (ps : List FractionCenter) : 0 < commonScale ps := by
  induction ps with
  | nil => decide
  | cons p ps ih => exact Int.mul_pos p.positive ih

theorem common_factor {p : FractionCenter} {ps : List FractionCenter} (hp : p ∈ ps) :
    ∃ k : Int, 0 < k ∧ commonScale ps = p.den*k := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | mem
    · exact ⟨_,common_positive qs,rfl⟩
    obtain ⟨k,hk,eq⟩ := ih mem
    refine ⟨q.den*k,Int.mul_pos q.positive hk,?_⟩
    rw [commonScale,eq,← Int.mul_assoc,Int.mul_comm q.den p.den,Int.mul_assoc]

def onGrid (d : Int) (p : FractionCenter) : Point := dilate (d / p.den) p.num

theorem dilate_comp (a b : Int) (p : Point) :
    dilate a (dilate b p) = dilate (a*b) p := by
  simp [dilate,Int.mul_assoc]

def CoversGrid (ps : List FractionCenter) (d : Int) : Prop :=
  0 < d ∧ ∀ p ∈ ps, ∃ k : Int, 0 < k ∧ d = p.den*k

theorem product_covers (ps : List FractionCenter) : CoversGrid ps (commonScale ps) :=
  ⟨common_positive ps,fun _ hp => common_factor hp⟩

def leastGrid : List FractionCenter → Nat
  | [] => 1
  | p::ps => Nat.lcm p.den.toNat (leastGrid ps)

theorem least_positive (ps : List FractionCenter) : 0 < leastGrid ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := p.positive
    rw [leastGrid]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem least_dvd_iff (ps : List FractionCenter) (n : Nat) :
    leastGrid ps ∣ n ↔ ∀ p ∈ ps, p.den.toNat ∣ n := by
  induction ps with
  | nil => simp [leastGrid]
  | cons p ps ih =>
    rw [leastGrid,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,
      Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩,fun h => Nat.lcm_dvd h.1 h.2⟩

theorem least_covers (ps : List FractionCenter) : CoversGrid ps (leastGrid ps : Int) := by
  have pos := least_positive ps
  refine ⟨by omega,?_⟩
  intro p hp
  obtain ⟨k,hk⟩ := (least_dvd_iff ps (leastGrid ps)).mp (Nat.dvd_refl _) p hp
  have kn : k ≠ 0 := by
    intro e
    rw [e,Nat.mul_zero] at hk
    omega
  have hp' := p.positive
  refine ⟨(k : Int),by omega,?_⟩
  rw [hk,Int.natCast_mul,show (p.den.toNat : Int) = p.den by omega]

theorem least_minimal {ps : List FractionCenter} {d : Int} (hd : CoversGrid ps d) :
    (leastGrid ps : Int) ≤ d := by
  have pos := hd.1
  have dvd : leastGrid ps ∣ d.toNat := by
    apply (least_dvd_iff ps _).mpr
    intro p hp
    obtain ⟨k,hk,eq⟩ := hd.2 p hp
    have hp' := p.positive
    refine ⟨k.toNat,?_⟩
    have e : ((p.den.toNat * k.toNat : Nat) : Int) = d := by
      rw [Int.natCast_mul,show (p.den.toNat : Int) = p.den by omega,
        show (k.toNat : Int) = k by omega,← eq]
    omega
  have := Nat.le_of_dvd (show 0 < d.toNat by omega) dvd
  omega

theorem grid_exact {p : FractionCenter} {ps : List FractionCenter} {d : Int} (hd : CoversGrid ps d) (hp : p ∈ ps) :
    dilate p.den (onGrid d p) = dilate d p.num := by
  obtain ⟨k,_,eq⟩ := hd.2 p hp
  rw [onGrid,eq,Int.mul_ediv_cancel_left k (Int.ne_of_gt p.positive),dilate_comp]

theorem dilate_sep_iff {k : Int} (hk : 0 < k) (r : Int) (p q : Point) :
    separated (k*r) (dilate k p) (dilate k q) ↔ separated r p q := by
  unfold separated
  rw [distance_dilate,← Int.mul_assoc,Int.mul_comm 2 k,Int.mul_assoc,product_square]
  have pos : 0 < k^2 := by simpa [Int.pow_succ] using Int.mul_pos hk hk
  exact ⟨fun h => Int.le_of_mul_le_mul_left h pos,
    fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pos)⟩

def fractionSep (p q : FractionCenter) : Prop :=
  separated (p.den*q.den) (dilate q.den p.num) (dilate p.den q.num)

def fractionValid (ps : List FractionCenter) : Prop :=
  (∀ p ∈ ps, inside (4*p.den) p.den p.num = true) ∧ ps.Pairwise fractionSep

theorem grid_pair {ps : List FractionCenter} {d : Int} (hd : CoversGrid ps d) {p q : FractionCenter}
    (hp : p ∈ ps) (hq : q ∈ ps) :
    separated d (onGrid d p) (onGrid d q)
      ↔ fractionSep p q := by
  unfold fractionSep
  rw [← dilate_sep_iff (Int.mul_pos p.positive q.positive),
      ← dilate_sep_iff (hd.1) (p.den*q.den)]
  have comm (a b : Int) (x : Point) : dilate a (dilate b x) = dilate b (dilate a x) := by
    rw [dilate_comp,dilate_comp,Int.mul_comm]
  rw [Int.mul_comm (p.den*q.den) d,← dilate_comp p.den q.den,
    comm p.den q.den,grid_exact hd hp,comm q.den d,
    ← dilate_comp p.den q.den,grid_exact hd hq,comm p.den d]

theorem grid_inside {ps : List FractionCenter} {d : Int} (hd : CoversGrid ps d) {p : FractionCenter} (hp : p ∈ ps) :
    inside (4*d) d (onGrid d p) = true ↔
      inside (4*p.den) p.den p.num = true := by
  obtain ⟨k,hk,eq⟩ := hd.2 p hp
  rw [onGrid,eq,Int.mul_ediv_cancel_left k (Int.ne_of_gt p.positive),Int.mul_comm p.den k,
    ← Int.mul_assoc 4 k,Int.mul_comm 4 k,Int.mul_assoc]
  have mono (a b : Int) : k*a ≤ k*b ↔ a ≤ b :=
    ⟨fun h => Int.le_of_mul_le_mul_left h hk,
      fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hk)⟩
  simp only [inside,dilate,decide_eq_true_eq,← Int.mul_add,mono]

theorem pairwise_local_iff {α : Type} {R S : α → α → Prop} {xs : List α}
    (eq : ∀ a ∈ xs, ∀ b ∈ xs, R a b ↔ S a b) :
    xs.Pairwise R ↔ xs.Pairwise S := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons,List.pairwise_cons,ih (fun x hx y hy =>
      eq x (by simp [hx]) y (by simp [hy]))]
    have rel := fun b (hb : b ∈ xs) => eq a (by simp) b (by simp [hb])
    exact and_congr (forall_congr' (fun b => forall_congr' (fun hb => rel b hb))) Iff.rfl

def checkAt (ps : List FractionCenter) (d : Int) : Bool :=
  check (4*d) d (ps.map (onGrid d))

theorem checkAt_iff (ps : List FractionCenter) {d : Int} (hd : CoversGrid ps d) :
    checkAt ps d = true ↔ fractionValid ps := by
  rw [checkAt,check_iff,valid,List.pairwise_map,
    pairwise_local_iff (S := fractionSep) (fun _ hp _ hq => grid_pair hd hp hq)]
  constructor
  · intro h
    exact ⟨fun p hp => (grid_inside hd hp).mp (h.2.1 _ (List.mem_map_of_mem hp)),h.2.2⟩
  · intro h
    refine ⟨hd.1,?_,h.2⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (grid_inside hd hp).mpr (h.1 p hp)

def checkFraction (ps : List FractionCenter) := checkAt ps (commonScale ps)

theorem fraction_check_iff (ps : List FractionCenter) :
    checkFraction ps = true ↔ fractionValid ps := checkAt_iff ps (product_covers ps)

def compactCheck (ps : List FractionCenter) := checkAt ps (leastGrid ps : Int)

theorem compact_eq (ps : List FractionCenter) : compactCheck ps = checkFraction ps := by
  have eq : compactCheck ps = true ↔ checkFraction ps = true :=
    (checkAt_iff ps (least_covers ps)).trans (fraction_check_iff ps).symm
  cases h : compactCheck ps <;> cases g : checkFraction ps <;> simp_all

def sharedFactors : List FractionCenter :=
  [⟨(6,6),6,by decide⟩,⟨(30,10),10,by decide⟩,
   ⟨(15,45),15,by decide⟩,⟨(90,90),30,by decide⟩]

theorem shared_grid_example :
    leastGrid sharedFactors = 30 ∧ commonScale sharedFactors = 27000 ∧
    compactCheck sharedFactors = true := by decide

theorem fraction_upper {ps : List FractionCenter} (ok : fractionValid ps) :
    ps.length ≤ 4 := by
  have b := scaled_upper (Int.le_refl _) ((fraction_check_iff ps).mpr ok)
  simpa using b

def quotientPoint (d : Int) (p : Point) : Point := (p.1 / d,p.2 / d)

theorem quotient_dilate {d : Int} (hd : 0 < d) (p : Point) :
    quotientPoint d (dilate d p) = p := by
  simp [quotientPoint,dilate,Int.mul_ediv_cancel_left _ (Int.ne_of_gt hd)]

theorem fraction_rigidity {ps : List FractionCenter} (ok : fractionValid ps)
    (len : ps.length = 4) :
    ∃ decode : FractionCenter → Point, (ps.map decode).Perm corners ∧
      ∀ p ∈ ps, p.num = dilate p.den (decode p) := by
  let d := commonScale ps
  have hd : 0 < d := common_positive ps
  have perm : (ps.map (onGrid d)).Perm (corners.map (dilate d)) :=
    scaled_unique ((fraction_check_iff ps).mpr ok) (by simp [len])
  refine ⟨quotientPoint d ∘ onGrid d,?_,?_⟩
  · have eq : quotientPoint d ∘ dilate d = id := funext (quotient_dilate hd)
    simpa only [List.map_map,eq,List.map_id] using perm.map (quotientPoint d)
  · intro p hp
    obtain ⟨c,_,hc⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem hp))
    rw [Function.comp_apply,← hc,quotient_dilate hd]
    have exactGrid : dilate p.den (onGrid d p) = dilate d p.num := grid_exact (product_covers ps) hp
    rw [← hc,dilate_comp,Int.mul_comm p.den d,← dilate_comp] at exactGrid
    replace exactGrid := congrArg (quotientPoint d) exactGrid
    rw [quotient_dilate hd,quotient_dilate hd] at exactGrid
    exact exactGrid.symm

def mixedCorners : List FractionCenter :=
  [⟨(2,2),2,by decide⟩,⟨(9,3),3,by decide⟩,
   ⟨(5,15),5,by decide⟩,⟨(21,21),7,by decide⟩]

theorem mixed_optimal : fractionValid mixedCorners ∧ mixedCorners.length = 4 := by
  rw [← fraction_check_iff]
  decide

theorem interior_rejected :
    checkFraction [⟨(2,2),2,by decide⟩,⟨(8,3),3,by decide⟩] = false := by decide

def contentFactor (p : FractionCenter) : Int :=
  Int.gcd p.den (Int.gcd p.num.1 p.num.2 : Int)

theorem factor_den (p : FractionCenter) : contentFactor p ∣ p.den :=
  Int.gcd_dvd_left

theorem factor_coords (p : FractionCenter) :
    contentFactor p ∣ p.num.1 ∧ contentFactor p ∣ p.num.2 := by
  have h : contentFactor p ∣ (Int.gcd p.num.1 p.num.2 : Int) := Int.gcd_dvd_right
  exact ⟨Int.dvd_trans h Int.gcd_dvd_left,Int.dvd_trans h Int.gcd_dvd_right⟩

theorem factor_positive (p : FractionCenter) : 0 < contentFactor p := by
  have nn : 0 ≤ contentFactor p := by unfold contentFactor; omega
  obtain ⟨k,hk⟩ := factor_den p
  have pos := p.positive
  apply Classical.byContradiction
  intro h
  rw [show contentFactor p = 0 by omega,Int.zero_mul] at hk
  omega

def reduceCenter (p : FractionCenter) : FractionCenter where
  num := quotientPoint (contentFactor p) p.num
  den := p.den / contentFactor p
  positive := Int.ediv_pos_of_pos_of_dvd p.positive (Int.le_of_lt (factor_positive p)) (factor_den p)

theorem recover_den (p : FractionCenter) :
    (reduceCenter p).den * contentFactor p = p.den :=
  Int.ediv_mul_cancel (factor_den p)

theorem recover_coords (p : FractionCenter) :
    dilate (contentFactor p) (reduceCenter p).num = p.num := by
  obtain ⟨hx,hy⟩ := factor_coords p
  apply Prod.ext
  · change contentFactor p * (p.num.1 / contentFactor p) = p.num.1
    rw [Int.mul_comm,Int.ediv_mul_cancel hx]
  · change contentFactor p * (p.num.2 / contentFactor p) = p.num.2
    rw [Int.mul_comm,Int.ediv_mul_cancel hy]

theorem covers_reduce {ps : List FractionCenter} {d : Int} (h : CoversGrid ps d) :
    CoversGrid (ps.map reduceCenter) d := by
  refine ⟨h.1,?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨k,hk,eq⟩ := h.2 p hp
  exact ⟨contentFactor p*k,Int.mul_pos (factor_positive p) hk,by
    rw [← Int.mul_assoc,recover_den,eq]⟩

theorem reduce_on_grid {ps : List FractionCenter} {d : Int} (h : CoversGrid ps d)
    {p : FractionCenter} (hp : p ∈ ps) :
    onGrid d (reduceCenter p) = onGrid d p := by
  obtain ⟨k,_,eq⟩ := h.2 p hp
  have alt : d = (reduceCenter p).den * (contentFactor p * k) := by
    rw [← Int.mul_assoc,recover_den,eq]
  unfold onGrid
  rw [show d / (reduceCenter p).den = contentFactor p * k by
        rw [alt,Int.mul_ediv_cancel_left _ (Int.ne_of_gt (reduceCenter p).positive)],
      eq,Int.mul_ediv_cancel_left k (Int.ne_of_gt p.positive),
      Int.mul_comm (contentFactor p) k,← dilate_comp,recover_coords]

theorem reduce_check_at {ps : List FractionCenter} {d : Int} (h : CoversGrid ps d) :
    checkAt (ps.map reduceCenter) d = checkAt ps d := by
  unfold checkAt
  have e : ps.map (onGrid d ∘ reduceCenter) = ps.map (onGrid d) :=
    List.map_congr_left (fun _ hp => reduce_on_grid h hp)
  rw [List.map_map,e]

theorem reduce_valid (ps : List FractionCenter) :
    fractionValid (ps.map reduceCenter) ↔ fractionValid ps := by
  have h := least_covers ps
  rw [← checkAt_iff _ (covers_reduce h),reduce_check_at h,checkAt_iff _ h]

def reducedCheck (ps : List FractionCenter) := compactCheck (ps.map reduceCenter)

theorem reduced_eq (ps : List FractionCenter) :
    reducedCheck ps = checkFraction ps := by
  have eq : reducedCheck ps = true ↔ checkFraction ps = true := by
    rw [reducedCheck,compact_eq,fraction_check_iff,reduce_valid,fraction_check_iff]
  cases h : reducedCheck ps <;> cases g : checkFraction ps <;> simp_all

theorem reduced_scale_le (ps : List FractionCenter) :
    leastGrid (ps.map reduceCenter) ≤ leastGrid ps := by
  have := least_minimal (covers_reduce (least_covers ps))
  omega

theorem shared_reduced :
    leastGrid (sharedFactors.map reduceCenter) = 1 ∧ reducedCheck sharedFactors = true := by
  decide

theorem partial_reduction :
    let p : FractionCenter := ⟨(9,12),6,by decide⟩
    (reduceCenter p).den = 2 ∧ (reduceCenter p).num = (3,4) := by decide

def ExactScale (ps : List FractionCenter) (d : Int) : Prop :=
  0 < d ∧ ∀ p ∈ ps, ∃ x : Point, dilate p.den x = dilate d p.num

theorem reduced_realizes {ps : List FractionCenter} {d : Int}
    (h : CoversGrid (ps.map reduceCenter) d) : ExactScale ps d := by
  refine ⟨h.1,?_⟩
  intro p hp
  refine ⟨onGrid d (reduceCenter p),?_⟩
  have eq := grid_exact h (List.mem_map_of_mem hp)
  calc
    _ = dilate (contentFactor p) (dilate (reduceCenter p).den (onGrid d (reduceCenter p))) := by
      rw [dilate_comp,Int.mul_comm (contentFactor p),recover_den]
    _ = dilate d p.num := by
      rw [eq,dilate_comp,Int.mul_comm (contentFactor p),← dilate_comp,recover_coords]

theorem exact_factor {p : FractionCenter} {x : Point} {d : Int} (hd : 0 < d)
    (eq : dilate p.den x = dilate d p.num) :
    ∃ k : Int, 0 < k ∧ d = (reduceCenter p).den * k := by
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg Prod.snd eq
  change p.den * x.1 = d * p.num.1 at h1
  change p.den * x.2 = d * p.num.2 at h2
  have cross (a b : Int) (e : p.den*a = d*b) : p.den.natAbs ∣ d.natAbs*b.natAbs := by
    refine ⟨a.natAbs,?_⟩
    rw [← Int.natAbs_mul,← Int.natAbs_mul,e]
  have dvd := Nat.dvd_gcd (Nat.dvd_mul_left p.den.natAbs d.natAbs)
    (Nat.dvd_gcd (cross _ _ h1) (cross _ _ h2))
  rw [Nat.gcd_mul_left d.natAbs p.num.1.natAbs, Nat.gcd_mul_left] at dvd
  obtain ⟨k,hk⟩ := dvd
  have aux : d * contentFactor p = p.den * (k : Int) := by
    unfold contentFactor Int.gcd
    have castAbs (n : Nat) : (n : Int).natAbs = n := rfl
    simp only [castAbs]
    have e := congrArg (fun n : Nat => (n : Int)) hk
    have pos := p.positive
    simp only [Int.natCast_mul] at e
    rw [show (d.natAbs : Int) = d by omega,
      show (p.den.natAbs : Int) = p.den by omega] at e
    exact e
  have pos := factor_positive p
  have finalEq : d = (reduceCenter p).den * (k : Int) := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos)
    rw [Int.mul_comm _ d,aux,← Int.mul_assoc,Int.mul_comm (contentFactor p),recover_den]
  refine ⟨k,?_,finalEq⟩
  by_cases hk0 : k = 0
  · simp [hk0] at finalEq
    omega
  · omega

theorem exact_iff_reduced {ps : List FractionCenter} {d : Int} :
    ExactScale ps d ↔ CoversGrid (ps.map reduceCenter) d := by
  refine ⟨fun h => ⟨h.1,?_⟩,reduced_realizes⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨x,hx⟩ := h.2 p hp
  exact exact_factor h.1 hx

theorem smallest_exact_grid (ps : List FractionCenter) :
    ExactScale ps (leastGrid (ps.map reduceCenter) : Int) ∧
    ∀ d, ExactScale ps d → (leastGrid (ps.map reduceCenter) : Int) ≤ d :=
  ⟨reduced_realizes (least_covers _),fun _ h => least_minimal (exact_iff_reduced.mp h)⟩

def firstOverlap (p : FractionCenter) : List FractionCenter → Option FractionCenter
  | [] => none
  | q::qs =>
    if (2*(p.den*q.den))^2 ≤ sqDist (dilate q.den p.num) (dilate p.den q.num)
    then firstOverlap p qs else some q

theorem overlap_none_iff (p : FractionCenter) (qs : List FractionCenter) :
    firstOverlap p qs = none ↔ ∀ q ∈ qs, fractionSep p q := by
  induction qs with
  | nil => simp [firstOverlap]
  | cons q qs ih =>
    rw [firstOverlap,List.forall_mem_cons]
    unfold fractionSep separated at *
    split <;> simp_all <;> omega

theorem overlap_witness {p q : FractionCenter} {qs : List FractionCenter}
    (hit : firstOverlap p qs = some q) : q ∈ qs ∧ ¬fractionSep p q := by
  induction qs with
  | nil => simp [firstOverlap] at hit
  | cons a xs ih =>
    rw [firstOverlap] at hit
    split at hit
    · exact ⟨List.mem_cons_of_mem _ (ih hit).1,(ih hit).2⟩
    · rename_i h
      obtain rfl := Option.some.inj hit
      exact ⟨by simp,h⟩

def localConflict : List FractionCenter → Option (List FractionCenter)
  | [] => none
  | p::ps =>
    if inside (4*p.den) p.den p.num then
      match firstOverlap p ps with
      | some q => some [p,q]
      | none => localConflict ps
    else some [p]

theorem valid_cons_fraction (p : FractionCenter) (ps : List FractionCenter) :
    fractionValid (p::ps) ↔ inside (4*p.den) p.den p.num = true ∧
      (∀ q ∈ ps, fractionSep p q) ∧ fractionValid ps := by
  simp only [fractionValid,List.forall_mem_cons,List.pairwise_cons]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,c,b,d⟩,fun ⟨a,c,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem local_clear (ps : List FractionCenter) :
    localConflict ps = none ↔ fractionValid ps := by
  induction ps with
  | nil => simp [localConflict,fractionValid]
  | cons p ps ih =>
    rw [localConflict,valid_cons_fraction,← overlap_none_iff]
    cases h : inside (4*p.den) p.den p.num <;>
      cases e : firstOverlap p ps <;> simp [ih]

def SmallConflict (xs ps : List FractionCenter) : Prop :=
  xs.Sublist ps ∧ xs.length ≤ 2 ∧ ¬fractionValid xs

theorem local_witness {ps xs : List FractionCenter} (hit : localConflict ps = some xs) :
    SmallConflict xs ps := by
  induction ps with
  | nil => simp [localConflict] at hit
  | cons p ps ih =>
    rw [localConflict] at hit
    split at hit
    · cases e : firstOverlap p ps with
      | none =>
        rw [e] at hit
        obtain ⟨sub,sz,bad⟩ := ih hit
        exact ⟨.cons p sub,sz,bad⟩
      | some q =>
        rw [e] at hit
        obtain rfl := Option.some.inj hit
        obtain ⟨mem,bad⟩ := overlap_witness e
        refine ⟨.cons₂ p (List.singleton_sublist.mpr mem),by simp,?_⟩
        intro ok
        exact bad (((valid_cons_fraction _ _).mp ok).2.1 q (by simp))
    · rename_i out
      obtain rfl := Option.some.inj hit
      exact ⟨.cons₂ p (List.nil_sublist _),by simp,
        fun ok => out ((valid_cons_fraction _ _).mp ok).1⟩

theorem fraction_sublist {ps qs : List FractionCenter} (ok : fractionValid ps)
    (sub : qs.Sublist ps) : fractionValid qs :=
  ⟨fun p hp => ok.1 p (sub.subset hp),ok.2.sublist sub⟩

theorem five_prefix_iff (ps : List FractionCenter) :
    fractionValid (ps.take 5) ↔ fractionValid ps := by
  refine ⟨fun h => ?_,fun h => fraction_sublist h (List.take_sublist _ _)⟩
  have cap := fraction_upper h
  rw [List.length_take] at cap
  rwa [List.take_of_length_le (show ps.length ≤ 5 by omega)] at h

def diagnose (ps : List FractionCenter) := localConflict (ps.take 5)

theorem diagnose_iff (ps : List FractionCenter) :
    diagnose ps = none ↔ checkFraction ps = true := by
  rw [diagnose,local_clear,five_prefix_iff,fraction_check_iff]

theorem diagnose_sound {ps xs : List FractionCenter} (hit : diagnose ps = some xs) :
    SmallConflict xs ps := by
  obtain ⟨sub,sz,bad⟩ := local_witness (ps := ps.take 5) hit
  exact ⟨sub.trans (List.take_sublist _ _),sz,bad⟩

theorem conflict_complete {ps : List FractionCenter} (bad : ¬fractionValid ps) :
    ∃ xs, diagnose ps = some xs ∧ SmallConflict xs (ps.take 5) := by
  cases h : diagnose ps with
  | none => exact False.elim (bad ((fraction_check_iff _).mp ((diagnose_iff _).mp h)))
  | some xs => exact ⟨xs,rfl,local_witness h⟩

theorem prefix_sharp :
    ∃ ps : List FractionCenter, fractionValid (ps.take 4) ∧ ¬fractionValid ps := by
  let ps := mixedCorners ++ [⟨(1,1),1,by decide⟩]
  refine ⟨ps, mixed_optimal.1,fun ok => ?_⟩
  have h := fraction_upper ok
  have len : ps.length = 5 := rfl
  omega

def shrinkConflict : List FractionCenter → List FractionCenter
  | [p,q] =>
    if inside (4*p.den) p.den p.num then
      if inside (4*q.den) q.den q.num then [p,q] else [q]
    else [p]
  | xs => xs

def MinimalConflict (xs ps : List FractionCenter) : Prop :=
  SmallConflict xs ps ∧ ∀ ys : List FractionCenter, ys.Sublist xs →
    ys.length < xs.length → fractionValid ys

theorem single_minimal {p : FractionCenter} {ps : List FractionCenter}
    (mem : p ∈ ps) (out : ¬ inside (4*p.den) p.den p.num = true) :
    MinimalConflict [p] ps := by
  refine ⟨⟨List.singleton_sublist.mpr mem,by simp,
    fun h => out ((valid_cons_fraction _ _).mp h).1⟩,?_⟩
  intro ys _ short
  cases ys with
  | nil => simp [fractionValid]
  | cons => simp at short

theorem shrink_minimal {xs ps : List FractionCenter} (h : SmallConflict xs ps) :
    MinimalConflict (shrinkConflict xs) ps := by
  obtain ⟨sub,sz,bad⟩ := h
  match xs with
  | [] => exact False.elim (bad (by simp [fractionValid]))
  | [p] =>
    change MinimalConflict [p] ps
    apply single_minimal (List.singleton_sublist.mp sub)
    intro ok
    exact bad (by simp [fractionValid,ok])
  | [p,q] =>
    rw [shrinkConflict]
    split
    · rename_i hp
      split
      · rename_i hq
        refine ⟨⟨sub,sz,bad⟩,?_⟩
        intro ys sy lt
        cases ys with
        | nil => simp [fractionValid]
        | cons a rest =>
          have mem : a ∈ [p,q] := sy.subset (by simp)
          cases rest with
          | nil =>
            simp at mem
            rcases mem with rfl | rfl <;> simp [fractionValid,hp,hq]
          | cons => simp at lt; omega
      · exact single_minimal (sub.subset (by simp)) (by assumption)
    · exact single_minimal (sub.subset (by simp)) (by assumption)
  | _::_::_::_ => simp at sz

def minimalDiagnosis (ps : List FractionCenter) := (diagnose ps).map shrinkConflict

theorem minimal_diagnosis {ps xs : List FractionCenter}
    (hit : minimalDiagnosis ps = some xs) : MinimalConflict xs ps := by
  unfold minimalDiagnosis at hit
  cases e : diagnose ps with
  | none => simp [e] at hit
  | some ys =>
    rw [e] at hit
    obtain rfl := Option.some.inj hit
    exact shrink_minimal (diagnose_sound e)

theorem minimal_clear (ps : List FractionCenter) :
    minimalDiagnosis ps = none ↔ fractionValid ps := by
  rw [minimalDiagnosis,Option.map_eq_none',diagnose,local_clear,five_prefix_iff]

-- Enumerate pairs in input order, including distinct occurrences of equal values.
def forwardPairs {α : Type} : List α → List (α × α)
  | [] => []
  | a::xs => xs.map (fun b => (a,b)) ++ forwardPairs xs

theorem forward_mem {α : Type} (a b : α) (xs : List α) :
    (a,b) ∈ forwardPairs xs ↔ [a,b].Sublist xs := by
  induction xs with
  | nil => simp [forwardPairs]
  | cons c xs ih =>
    rw [forwardPairs,List.mem_append,ih,List.sublist_cons_iff]
    simp [List.singleton_sublist,eq_comm,or_comm,and_comm]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨x,⟨e,rfl⟩,mem⟩; exact ⟨e,mem⟩
    · rintro ⟨e,mem⟩; exact ⟨b,⟨e,rfl⟩,mem⟩

theorem forward_project {α β : Type} (f : α → β) (xs : List α) :
    forwardPairs (xs.map f) = (forwardPairs xs).map (fun ab => (f ab.1,f ab.2)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [forwardPairs,ih,List.map_map,Function.comp_def]

theorem forward_unique {α : Type} {xs : List α} (nd : xs.Nodup) :
    (forwardPairs xs).Nodup := by
  induction xs with
  | nil => simp [forwardPairs]
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [forwardPairs,List.Nodup,List.pairwise_append]
    refine ⟨?_,ih tail,?_⟩
    · rw [List.pairwise_map]
      exact tail.imp (fun ne eq => ne (congrArg Prod.snd eq))
    · intro u hu v hv eq
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
      subst v
      exact fresh (((forward_mem a b xs).mp hv).subset (by simp))

theorem forward_count {α : Type} (xs : List α) :
    2 * (forwardPairs xs).length = xs.length * (xs.length-1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [forwardPairs,List.length_append,List.length_map,List.length_cons,
      Nat.succ_sub_one,Nat.succ_mul xs.length xs.length,Nat.mul_add,ih,Nat.mul_sub,Nat.mul_one]
    have h : xs.length ≤ xs.length * xs.length := by
      cases xs with
      | nil => exact Nat.le_refl _
      | cons => exact Nat.le_mul_of_pos_right _ (by simp)
    omega

theorem positional_pairs (n : Nat) :
    (forwardPairs (List.range n)).Nodup ∧
      2 * (forwardPairs (List.range n)).length = n*(n-1) :=
  ⟨forward_unique List.nodup_range,by simpa using forward_count (List.range n)⟩

def inSquare (p : FractionCenter) := inside (4*p.den) p.den p.num

def badPair (pq : FractionCenter × FractionCenter) : Bool :=
  inSquare pq.1 && inSquare pq.2 &&
    decide (sqDist (dilate pq.2.den pq.1.num) (dilate pq.1.den pq.2.num) <
      (2*(pq.1.den*pq.2.den))^2)

theorem bad_pair_iff (p q : FractionCenter) :
    badPair (p,q) = true ↔ inSquare p = true ∧ inSquare q = true ∧ ¬fractionSep p q := by
  simp [badPair,fractionSep,separated,and_assoc]

def allConflicts (ps : List FractionCenter) : List (List FractionCenter) :=
  ((ps.filter (fun p => !inSquare p)).map (fun p => [p])) ++
  (((forwardPairs ps).filter badPair).map (fun pq => [pq.1,pq.2]))

theorem pair_minimal_iff (ps : List FractionCenter) (p q : FractionCenter) :
    MinimalConflict [p,q] ps ↔ [p,q].Sublist ps ∧ badPair (p,q) = true := by
  rw [bad_pair_iff]
  constructor
  · intro h
    have hp := h.2 [p] (List.singleton_sublist.mpr (by simp)) (by simp)
    have hq := h.2 [q] (List.singleton_sublist.mpr (by simp)) (by simp)
    have ip := ((valid_cons_fraction _ _).mp hp).1
    have iq := ((valid_cons_fraction _ _).mp hq).1
    refine ⟨h.1.1,ip,iq,fun sep => h.1.2.2 ?_⟩
    exact (valid_cons_fraction _ _).mpr ⟨ip,by simp [sep],hq⟩
  · rintro ⟨sub,ip,iq,ne⟩
    have bad : SmallConflict [p,q] ps := by
      refine ⟨sub,by simp,fun ok => ne ?_⟩
      exact ((valid_cons_fraction _ _).mp ok).2.1 q (by simp)
    unfold inSquare at ip iq
    simpa [shrinkConflict,ip,iq] using shrink_minimal bad

theorem all_sound {xs ps : List FractionCenter} (hit : xs ∈ allConflicts ps) :
    MinimalConflict xs ps := by
  rcases List.mem_append.mp hit with left | right
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
    obtain ⟨mem,out⟩ := List.mem_filter.mp hp
    exact single_minimal mem (by simpa [inSquare] using out)
  · obtain ⟨⟨p,q⟩,hp,rfl⟩ := List.mem_map.mp right
    obtain ⟨mem,bad⟩ := List.mem_filter.mp hp
    exact (pair_minimal_iff ps p q).mpr ⟨(forward_mem p q ps).mp mem,bad⟩

theorem all_complete {xs ps : List FractionCenter} (h : MinimalConflict xs ps) :
    xs ∈ allConflicts ps := by
  have sz := h.1.2.1
  have bad := h.1.2.2
  match xs with
  | [] => exact False.elim (bad (by simp [fractionValid]))
  | [p] =>
    have out : inSquare p = false := by
      cases e : inSquare p with
      | false => rfl
      | true => unfold inSquare at e; exact False.elim (bad (by simp [fractionValid,e]))
    apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr
      ⟨List.singleton_sublist.mp h.1.1,by simp [out]⟩,rfl⟩
  | [p,q] =>
    obtain ⟨sub,test⟩ := (pair_minimal_iff ps p q).mp h
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨(p,q),List.mem_filter.mpr
      ⟨(forward_mem p q ps).mpr sub,test⟩,rfl⟩
  | _::_::_::_ => simp at sz

theorem all_clear (ps : List FractionCenter) :
    allConflicts ps = [] ↔ fractionValid ps := by
  constructor
  · intro empty
    cases e : minimalDiagnosis ps with
    | none => exact (minimal_clear ps).mp e
    | some xs =>
      have mem := all_complete (minimal_diagnosis e)
      simp [empty] at mem
  · intro ok
    cases e : allConflicts ps with
    | nil => rfl
    | cons xs rest =>
      have h := all_sound (ps := ps) (xs := xs) (by simp [e])
      exact False.elim (h.1.2.2 (fraction_sublist ok h.1.1))

theorem repeated_conflicts :
    let p : FractionCenter := ⟨(1,1),1,by decide⟩
    (allConflicts [p,p,p]).length = 3 := by decide

def shortLists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | k+1, a::xs => shortLists (k+1) xs ++ (shortLists k xs).map (List.cons a)

theorem short_spec {α : Type} (k : Nat) (xs ys : List α) :
    ys ∈ shortLists k xs ↔ ys.Sublist xs ∧ ys.length ≤ k := by
  induction xs generalizing k ys with
  | nil => cases k <;> cases ys <;> simp [shortLists]
  | cons a xs ih =>
    cases k with
    | zero => cases ys <;> simp [shortLists,List.nil_sublist]
    | succ k =>
      rw [shortLists,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
      constructor
      · rintro (⟨sub,sz⟩ | ⟨zs,mem,rfl⟩)
        · exact ⟨Or.inl sub,sz⟩
        · obtain ⟨sub,sz⟩ := (ih k zs).mp mem
          exact ⟨Or.inr ⟨zs,rfl,sub⟩,Nat.succ_le_succ sz⟩
      · rintro ⟨sub | ⟨zs,rfl,sub⟩,sz⟩
        · exact Or.inl ⟨sub,sz⟩
        · exact Or.inr ⟨zs,(ih k zs).mpr ⟨sub,Nat.le_of_succ_le_succ sz⟩,rfl⟩

def feasibleRepairs (ps : List FractionCenter) :=
  (shortLists 4 ps).filter fun xs => (diagnose xs).isNone

theorem feasible_iff (xs ps : List FractionCenter) :
    xs ∈ feasibleRepairs ps ↔ xs.Sublist ps ∧ fractionValid xs := by
  have clear : (diagnose xs).isNone = true ↔ fractionValid xs := by
    rw [← fraction_check_iff,← diagnose_iff]
    cases diagnose xs <;> simp
  rw [feasibleRepairs,List.mem_filter,short_spec,clear]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fraction_upper h.2⟩,h.2⟩⟩

def longestChoice {α : Type} : List (List α) → List α
  | [] => []
  | x::xs =>
    let y := longestChoice xs
    if y.length < x.length then x else y

theorem longest_bound {α : Type} {x : List α} {xs : List (List α)} (mem : x ∈ xs) :
    x.length ≤ (longestChoice xs).length := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    simp only [longestChoice]
    rcases List.mem_cons.mp mem with rfl | tail
    · split <;> omega
    · specialize ih tail
      split <;> omega

theorem longest_member {α : Type} (xs : List (List α)) :
    longestChoice xs = [] ∨ longestChoice xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    simp only [longestChoice]
    split
    · exact Or.inr (by simp)
    · exact ih.imp_right (List.mem_cons_of_mem _)

def repairPacking (ps : List FractionCenter) := longestChoice (feasibleRepairs ps)

theorem repair_feasible (ps : List FractionCenter) :
    (repairPacking ps).Sublist ps ∧ fractionValid (repairPacking ps) := by
  apply (feasible_iff _ _).mp
  rcases longest_member (feasibleRepairs ps) with empty | mem
  · rw [repairPacking,empty,feasible_iff]
    exact ⟨List.nil_sublist _,by simp [fractionValid]⟩
  · exact mem

theorem repair_maximal {ps xs : List FractionCenter} (sub : xs.Sublist ps)
    (ok : fractionValid xs) : xs.length ≤ (repairPacking ps).length :=
  longest_bound ((feasible_iff xs ps).mpr ⟨sub,ok⟩)

def removalCost (ps : List FractionCenter) := ps.length - (repairPacking ps).length

theorem removal_optimal (ps : List FractionCenter) :
    (∃ xs, xs.Sublist ps ∧ fractionValid xs ∧ xs.length + removalCost ps = ps.length) ∧
    ∀ xs, xs.Sublist ps → fractionValid xs → removalCost ps ≤ ps.length - xs.length := by
  obtain ⟨sub,ok⟩ := repair_feasible ps
  refine ⟨⟨_,sub,ok,?_⟩,?_⟩
  · have := sub.length_le
    unfold removalCost
    omega
  · intro xs hx validXs
    have := repair_maximal hx validXs
    unfold removalCost
    omega

theorem repair_fixed (ps : List FractionCenter) :
    repairPacking ps = ps ↔ fractionValid ps := by
  constructor
  · intro e
    rw [← e]
    exact (repair_feasible ps).2
  · intro ok
    have sub := (repair_feasible ps).1
    have ge := repair_maximal (List.Sublist.refl ps) ok
    exact sub.eq_of_length (Nat.le_antisymm sub.length_le ge)

theorem cost_zero_iff (ps : List FractionCenter) :
    removalCost ps = 0 ↔ allConflicts ps = [] := by
  rw [all_clear,← repair_fixed,removalCost]
  constructor
  · intro zero
    have sub := (repair_feasible ps).1
    have := sub.length_le
    exact sub.eq_of_length (by omega)
  · intro eq
    simp [eq]

theorem four_retained_iff {ps : List FractionCenter} (n : 4 ≤ ps.length) :
    removalCost ps = ps.length - 4 ↔
    ∃ xs, xs.Sublist ps ∧ fractionValid xs ∧ xs.length = 4 := by
  obtain ⟨sub,ok⟩ := repair_feasible ps
  have := fraction_upper ok
  unfold removalCost
  constructor
  · intro eq
    exact ⟨_,sub,ok,by omega⟩
  · rintro ⟨xs,hx,vx,sz⟩
    have := repair_maximal hx vx
    omega

theorem repair_twice (ps : List FractionCenter) :
    repairPacking (repairPacking ps) = repairPacking ps :=
  (repair_fixed _).mpr (repair_feasible ps).2

theorem central_obstruction :
    let ps := (⟨(2,2),1,by decide⟩ : FractionCenter) :: mixedCorners
    (allConflicts ps).length = 4 ∧ removalCost ps = 1 ∧ (repairPacking ps).length = 4 := by
  decide

def tryRepair (xs best : List FractionCenter) : List FractionCenter :=
  if best.length < xs.length then
    if (diagnose xs).isNone then xs else best
  else best

theorem try_length (xs best : List FractionCenter) :
    best.length ≤ (tryRepair xs best).length := by
  unfold tryRepair
  split
  · split <;> omega
  · exact Nat.le_refl _

def foldRepairs (pre : List FractionCenter) (rows : List (List FractionCenter))
    (best : List FractionCenter) :=
  rows.foldr (fun ys acc => tryRepair (pre ++ ys) acc) best

theorem fold_reference (rows : List (List FractionCenter)) :
    foldRepairs [] rows [] = longestChoice (rows.filter (fun xs => (diagnose xs).isNone)) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    change tryRepair ([] ++ x) (foldRepairs [] xs []) = _
    rw [ih,List.nil_append]
    cases h : (diagnose x).isNone <;> simp [List.filter,h,longestChoice,tryRepair]

theorem fold_split (pre : List FractionCenter) (x : FractionCenter)
    (xs : List FractionCenter) (k : Nat) (best : List FractionCenter) :
    foldRepairs pre (shortLists (k+1) (x::xs)) best =
      foldRepairs pre (shortLists (k+1) xs)
        (foldRepairs (pre ++ [x]) (shortLists k xs) best) := by
  simp only [shortLists,foldRepairs,List.foldr_append,List.foldr_map,
    List.append_assoc,List.singleton_append]

theorem fold_keeps_length (pre : List FractionCenter) (rows : List (List FractionCenter))
    (best : List FractionCenter) :
    best.length ≤ (foldRepairs pre rows best).length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans ih (try_length (pre ++ x) (foldRepairs pre xs best))

theorem fold_skip (pre : List FractionCenter) (rows : List (List FractionCenter))
    (best : List FractionCenter)
    (blocked : ∀ ys ∈ rows, (pre ++ ys).length ≤ best.length ∨ ¬fractionValid (pre ++ ys)) :
    foldRepairs pre rows best = best := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    change tryRepair (pre ++ x) (foldRepairs pre xs best) = best
    rw [ih (fun ys hy => blocked ys (List.mem_cons_of_mem _ hy))]
    rcases blocked x (by simp) with small | invalid
    · exact if_neg (Nat.not_lt.mpr small)
    · have failed : (diagnose (pre ++ x)).isNone = false := by
        cases e : diagnose (pre ++ x) with
        | none => exact False.elim (invalid ((fraction_check_iff _).mp ((diagnose_iff _).mp e)))
        | some => rfl
      simp [tryRepair,failed]

theorem skip_bound (pre xs best : List FractionCenter) (k : Nat)
    (bound : pre.length + min k xs.length ≤ best.length) :
    foldRepairs pre (shortLists k xs) best = best := by
  apply fold_skip
  intro ys mem
  obtain ⟨sub,sz⟩ := (short_spec k xs ys).mp mem
  have := sub.length_le
  left
  rw [List.length_append]
  omega

theorem skip_invalid (pre xs best : List FractionCenter) (k : Nat)
    (bad : ¬ fractionValid pre) :
    foldRepairs pre (shortLists k xs) best = best := by
  apply fold_skip
  intro ys _
  exact Or.inr (fun ok => bad (fraction_sublist ok (List.sublist_append_left pre ys)))

-- Visit the include branch first because later candidates win ties.
def slotCount {α : Type} : Nat → List α → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, _::xs => slotCount k xs + 1

theorem slot_spec {α : Type} (k : Nat) (xs : List α) :
    slotCount k xs = min k xs.length := by
  induction k generalizing xs with
  | zero => simp [slotCount]
  | succ k ih =>
    cases xs with
    | nil => simp [slotCount]
    | cons x xs =>
      rw [slotCount,ih,List.length_cons]
      omega

def measuredRepair : Nat → List FractionCenter → List FractionCenter → List FractionCenter →
    List FractionCenter × Nat
  | 0, _, pre, best => (tryRepair pre best,1)
  | _+1, [], pre, best => (tryRepair pre best,1)
  | k+1, x::xs, pre, best =>
    if pre.length + slotCount (k+1) (x::xs) ≤ best.length then (best,1)
    else if (diagnose pre).isNone then
      let takeBranch := measuredRepair k xs (pre ++ [x]) best
      let skipBranch := measuredRepair (k+1) xs pre takeBranch.1
      (skipBranch.1,1 + takeBranch.2 + skipBranch.2)
    else (best,1)

def scanRepair (k : Nat) (xs pre best : List FractionCenter) :=
  (measuredRepair k xs pre best).1

theorem scan_step (k : Nat) (x : FractionCenter) (xs pre best : List FractionCenter) :
    scanRepair (k+1) (x::xs) pre best =
    if pre.length + min (k+1) (x::xs).length ≤ best.length then best
    else if (diagnose pre).isNone then
      scanRepair (k+1) xs pre (scanRepair k xs (pre ++ [x]) best)
    else best := by
  unfold scanRepair
  rw [measuredRepair,slot_spec]
  split <;> simp_all
  split <;> rfl

theorem scan_fold (k : Nat) (xs pre best : List FractionCenter) :
    scanRepair k xs pre best = foldRepairs pre (shortLists k xs) best := by
  induction xs generalizing k pre best with
  | nil => cases k <;> simp [scanRepair,measuredRepair,shortLists,foldRepairs]
  | cons x xs ih =>
    cases k with
    | zero => simp [scanRepair,measuredRepair,shortLists,foldRepairs]
    | succ k =>
      rw [scan_step]
      split
      · rename_i h
        exact (skip_bound _ _ _ _ h).symm
      · split
        · rw [fold_split]
          simp only [ih]
        · rename_i h
          apply Eq.symm
          apply skip_invalid
          intro ok
          have clear := (diagnose_iff pre).mpr ((fraction_check_iff _).mpr ok)
          simp [clear] at h

def streamedRepair (ps : List FractionCenter) := scanRepair 4 ps [] []

theorem streamed_exact (ps : List FractionCenter) :
    streamedRepair ps = repairPacking ps := by
  rw [streamedRepair,scan_fold,fold_reference]
  rfl

theorem incumbent_preserved (xs pre best : List FractionCenter) (k : Nat) :
    best.length ≤ (scanRepair k xs pre best).length := by
  rw [scan_fold]
  exact fold_keeps_length _ _ _

theorem stop_at_capacity (xs best : List FractionCenter) (full : best.length = 4) :
    scanRepair 4 xs [] best = best := by
  rw [scan_fold]
  apply skip_bound
  simp only [List.length_nil]
  omega

theorem streamed_tie :
    let a : FractionCenter := ⟨(1,1),1,by decide⟩
    let b : FractionCenter := ⟨(2,2),1,by decide⟩
    (streamedRepair [a,b]).map FractionCenter.num = [(1,1)] := by decide

def repairVisits (k : Nat) (xs pre best : List FractionCenter) :=
  (measuredRepair k xs pre best).2

theorem visit_step (k : Nat) (x : FractionCenter) (xs pre best : List FractionCenter) :
    repairVisits (k+1) (x::xs) pre best =
    if pre.length + slotCount (k+1) (x::xs) ≤ best.length then 1
    else if (diagnose pre).isNone then
      1 + repairVisits k xs (pre ++ [x]) best +
        repairVisits (k+1) xs pre (scanRepair k xs (pre ++ [x]) best)
    else 1 := by
  unfold repairVisits scanRepair
  rw [measuredRepair]
  split <;> simp_all
  split <;> rfl

theorem visit_invalid (k : Nat) (xs pre best : List FractionCenter)
    (bad : ¬fractionValid pre) : repairVisits k xs pre best = 1 := by
  have failed : (diagnose pre).isNone = false := by
    cases e : diagnose pre with
    | none => exact False.elim (bad ((fraction_check_iff _).mp ((diagnose_iff _).mp e)))
    | some => rfl
  cases k with
  | zero => simp [repairVisits,measuredRepair]
  | succ k =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [visit_step,failed]

theorem duplicate_invalid (p : FractionCenter) : ¬fractionValid [p,p] := by
  intro ok
  have h := ((valid_cons_fraction _ _).mp ok).2.1 p (by simp)
  have pos := Int.mul_pos (show (0:Int) < 2 by decide) (Int.mul_pos p.positive p.positive)
  have sq := Int.mul_pos pos pos
  simp [fractionSep,separated,sqDist,Int.pow_succ] at h
  omega

theorem visits_single_prefix (p : FractionCenter) (n k : Nat) (best : List FractionCenter) :
    repairVisits k (List.replicate n p) [p] best ≤ 2*n+1 := by
  induction n generalizing best with
  | zero => cases k <;> exact Nat.le_refl _
  | succ n ih =>
    cases k with
    | zero => change 1 ≤ _; omega
    | succ k =>
      rw [List.replicate_succ,visit_step]
      split
      · omega
      · split
        · rw [show [p] ++ [p] = [p,p] by rfl,visit_invalid _ _ _ _ (duplicate_invalid p)]
          have tail := ih (scanRepair k (List.replicate n p) [p,p] best)
          omega
        · omega

theorem visits_repeated (p : FractionCenter) (n k : Nat) (best : List FractionCenter) :
    repairVisits k (List.replicate n p) [] best ≤ n*n+n+1 := by
  induction n generalizing best with
  | zero => cases k <;> exact Nat.le_refl _
  | succ n ih =>
    cases k with
    | zero => change 1 ≤ _; omega
    | succ k =>
      rw [List.replicate_succ,visit_step,Nat.succ_mul,Nat.mul_succ]
      split
      · omega
      · split
        · rw [List.nil_append]
          have head := visits_single_prefix p n k best
          have tail := ih (scanRepair k (List.replicate n p) [p] best)
          omega
        · omega

theorem visits_candidates (xs pre best : List FractionCenter) (k : Nat) :
    repairVisits k xs pre best + 1 ≤ 2 * (shortLists k xs).length := by
  induction xs generalizing k pre best with
  | nil => cases k <;> exact Nat.le_refl _
  | cons x xs ih =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      have a := ih (pre ++ [x]) best k
      have b := ih pre (scanRepair k xs (pre ++ [x]) best) (k+1)
      rw [visit_step,shortLists,List.length_append,List.length_map]
      split
      · omega
      · split <;> omega

theorem visits_full (xs best : List FractionCenter) (full : best.length = 4) :
    repairVisits 4 xs [] best = 1 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [visit_step,slot_spec,if_pos (by simp [full]; omega)]

theorem repeated_eight_visits :
    repairVisits 4 (List.replicate 8 ⟨(1,1),1,by decide⟩) [] [] = 71 := by decide

deriving instance DecidableEq for FractionCenter

theorem fold_dominates (pre best : List FractionCenter) (rows : List (List FractionCenter))
    {ys : List FractionCenter} (mem : ys ∈ rows) (ok : fractionValid (pre ++ ys)) :
    (pre ++ ys).length ≤ (foldRepairs pre rows best).length := by
  induction rows with
  | nil => simp at mem
  | cons x xs ih =>
    change _ ≤ (tryRepair (pre ++ x) (foldRepairs pre xs best)).length
    rcases List.mem_cons.mp mem with rfl | tail
    · have h := (diagnose_iff _).mpr ((fraction_check_iff _).mpr ok)
      unfold tryRepair
      rw [h]
      simp only [Option.isNone_none,if_true]
      split <;> omega
    · exact Nat.le_trans (ih tail) (try_length _ _)

theorem fold_idempotent (pre best : List FractionCenter) (rows : List (List FractionCenter)) :
    foldRepairs pre rows (foldRepairs pre rows best) = foldRepairs pre rows best := by
  apply fold_skip
  intro ys mem
  by_cases ok : fractionValid (pre ++ ys)
  · exact Or.inl (fold_dominates pre best rows mem ok)
  · exact Or.inr ok

theorem duplicate_prefix_bad (pre : List FractionCenter) (p : FractionCenter) :
    ¬ fractionValid ((pre ++ [p]) ++ [p]) := by
  rw [List.append_assoc]
  intro ok
  exact duplicate_invalid p (fraction_sublist ok (List.sublist_append_right pre [p,p]))

theorem skip_second_copy (pre xs best : List FractionCenter) (p : FractionCenter) (k : Nat) :
    foldRepairs (pre ++ [p]) (shortLists k (p::xs)) best =
      foldRepairs (pre ++ [p]) (shortLists k xs) best := by
  cases k with
  | zero => simp [shortLists]
  | succ k =>
    rw [fold_split,skip_invalid _ _ _ _ (duplicate_prefix_bad pre p)]

theorem collapse_adjacent (pre xs best : List FractionCenter) (p : FractionCenter) (k : Nat) :
    foldRepairs pre (shortLists k (p::p::xs)) best =
      foldRepairs pre (shortLists k (p::xs)) best := by
  cases k with
  | zero => simp [shortLists]
  | succ k =>
    rw [fold_split,skip_second_copy,fold_split,fold_idempotent,fold_split pre p xs k best]

def packRuns : List FractionCenter → List FractionCenter
  | [] => []
  | [p] => [p]
  | p::q::xs => if p = q then packRuns (q::xs) else p :: packRuns (q::xs)

theorem runs_subset (xs : List FractionCenter) : (packRuns xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons p xs ih =>
    cases xs with
    | nil => exact List.Sublist.refl _
    | cons q qs =>
      rw [packRuns]
      split
      · exact .cons p ih
      · exact .cons₂ p ih

theorem runs_fold (xs pre best : List FractionCenter) (k : Nat) :
    foldRepairs pre (shortLists k (packRuns xs)) best =
      foldRepairs pre (shortLists k xs) best := by
  induction xs generalizing pre best k with
  | nil => rfl
  | cons p xs ih =>
    cases xs with
    | nil => rfl
    | cons q qs =>
      rw [packRuns]
      split
      · rename_i eq
        subst p
        rw [ih,collapse_adjacent]
      · cases k with
        | zero => simp [shortLists]
        | succ k =>
          rw [fold_split,fold_split pre p (q::qs) k best,ih,ih]

theorem runs_exact (xs : List FractionCenter) :
    streamedRepair (packRuns xs) = streamedRepair xs := by
  rw [streamedRepair,streamedRepair,scan_fold,scan_fold,runs_fold]

theorem runs_cost (xs : List FractionCenter) :
    removalCost xs = (xs.length - (packRuns xs).length) + removalCost (packRuns xs) := by
  have eq := runs_exact xs
  rw [streamed_exact,streamed_exact] at eq
  have a := (runs_subset xs).length_le
  have b := (repair_feasible (packRuns xs)).1.length_le
  unfold removalCost
  rw [eq] at b ⊢
  omega

theorem runs_replicate (p : FractionCenter) (n : Nat) :
    packRuns (List.replicate (n+1) p) = [p] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,packRuns,if_pos rfl]
    rw [List.replicate_succ] at ih
    exact ih

theorem runs_three_calls (p : FractionCenter) (n : Nat) :
    repairVisits 4 (packRuns (List.replicate (n+1) p)) [] [] = 3 := by
  rw [runs_replicate,visit_step]
  rfl

theorem fraction_reorder {xs ys : List FractionCenter} (ok : fractionValid xs)
    (perm : xs.Perm ys) : fractionValid ys := by
  refine ⟨fun p hp => ok.1 p (perm.mem_iff.mpr hp),?_⟩
  apply perm.pairwise ok.2
  intro p q sep
  unfold fractionSep separated
  rw [Int.mul_comm q.den p.den,sqDist_comm]
  exact sep

section
variable (key : FractionCenter → FractionCenter)

def DominatedCopies (p : FractionCenter) (xs pre best : List FractionCenter) (k : Nat) : Prop :=
  ∀ ys, ys.Sublist xs → ys.length ≤ k → key p ∈ ys.map key → fractionValid (pre ++ ys) →
    (pre ++ ys).length ≤ best.length

theorem drop_dominated (p : FractionCenter) (xs pre best : List FractionCenter) (k : Nat)
    (h : DominatedCopies key p xs pre best k) :
    foldRepairs pre (shortLists k (xs.filter (fun x => decide (key x ≠ key p)))) best =
      foldRepairs pre (shortLists k xs) best := by
  induction xs generalizing pre best k with
  | nil => rfl
  | cons a xs ih =>
    cases k with
    | zero => simp [shortLists]
    | succ k =>
      have tail : DominatedCopies key p xs pre best (k+1) :=
        fun ys sub => h ys (.cons a sub)
      rw [fold_split pre a xs k best]
      by_cases eq : key a = key p
      · have skip : foldRepairs (pre ++ [a]) (shortLists k xs) best = best := by
          apply fold_skip
          intro ys mem
          obtain ⟨sub,sz⟩ := (short_spec k xs ys).mp mem
          rw [List.append_assoc,List.singleton_append]
          by_cases ok : fractionValid (pre ++ a::ys)
          · exact Or.inl (h (a::ys) (.cons₂ a sub) (Nat.succ_le_succ sz) (by simp [eq]) ok)
          · exact Or.inr ok
        rw [skip,List.filter_cons,if_neg (by simp [eq])]
        exact ih pre best (k+1) tail
      · have take : DominatedCopies key p xs (pre ++ [a]) best k := by
          intro ys sub sz mem ok
          rw [List.append_assoc,List.singleton_append] at ok ⊢
          exact h (a::ys) (.cons₂ a sub) (Nat.succ_le_succ sz) (by simp [mem]) ok
        rw [List.filter_cons,if_pos (by simp [eq]),fold_split,ih _ _ _ take]
        apply ih
        intro ys sub sz mem ok
        exact Nat.le_trans (tail ys sub sz mem ok) (fold_keeps_length _ _ _)

variable (preserves : ∀ zs, fractionValid (zs.map key) ↔ fractionValid zs)
include preserves in
theorem included_blocks_later (p : FractionCenter) (xs pre best : List FractionCenter)
    (k : Nat) : DominatedCopies key p xs (pre ++ [p]) best k := by
  intro ys _ _ mem ok
  have sub : [key p].Sublist (ys.map key) := List.singleton_sublist.mpr mem
  rw [List.append_assoc,List.singleton_append] at ok
  have mapped := (preserves _).mpr ok
  rw [List.map_append,List.map_cons] at mapped
  have pair : [key p,key p].Sublist (pre.map key ++ key p::ys.map key) :=
    (List.Sublist.cons₂ (key p) sub).trans (List.sublist_append_right _ _)
  exact False.elim (duplicate_invalid (key p) (fraction_sublist mapped pair))

include preserves in
theorem earlier_dominates (p : FractionCenter) (xs pre best : List FractionCenter)
    (k : Nat) : DominatedCopies key p xs pre
      (foldRepairs (pre ++ [p]) (shortLists k xs) best) (k+1) := by
  intro ys sub sz mem ok
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  have perm := (List.perm_cons_erase hq).append_left pre
  have validMoved := fraction_reorder ok perm
  have candidate : ys.erase q ∈ shortLists k xs := by
    apply (short_spec _ _ _).mpr
    exact ⟨(List.erase_sublist (a := q) (l := ys)).trans sub,by
      rw [List.length_erase_of_mem hq]; omega⟩
  have bound := fold_dominates (pre ++ [p]) best (shortLists k xs) candidate
    (by
      apply (preserves _).mp
      have moved := (preserves _).mpr validMoved
      simpa only [List.append_assoc,List.singleton_append,List.map_append,List.map_cons,eq] using moved)
  rw [List.append_assoc,List.singleton_append] at bound
  rw [perm.length_eq,List.length_append,List.length_cons]
  rw [List.length_append,List.length_cons] at bound
  exact bound

def firstBy (f : FractionCenter → FractionCenter) : List FractionCenter → List FractionCenter
  | [] => []
  | p::xs => p :: (firstBy f xs).filter (fun x => decide (f x ≠ f p))

theorem firstBy_subset (xs : List FractionCenter) : (firstBy key xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a xs ih =>
    rw [firstBy]
    exact .cons₂ a (List.filter_sublist.trans ih)

theorem firstBy_keys (xs : List FractionCenter) :
    (firstBy key xs).map key = firstBy id (xs.map key) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [firstBy,List.map_cons,List.map_cons,firstBy,← ih]
    simp only [id_eq,List.filter_map,Function.comp_def]

include preserves in
theorem firstBy_fold (xs pre best : List FractionCenter) (k : Nat) :
    foldRepairs pre (shortLists k (firstBy key xs)) best =
      foldRepairs pre (shortLists k xs) best := by
  induction xs generalizing pre best k with
  | nil => rfl
  | cons p xs ih =>
    cases k with
    | zero => simp [shortLists]
    | succ k =>
      rw [firstBy,fold_split,drop_dominated key p _ _ _ _
        (included_blocks_later key preserves p (firstBy key xs) pre best k),
        drop_dominated key p _ _ _ _ (earlier_dominates key preserves p (firstBy key xs) pre best k),
        fold_split pre p xs k best,ih,ih]

end

def firstCenters := firstBy id

theorem first_subset (xs : List FractionCenter) : (firstCenters xs).Sublist xs :=
  firstBy_subset id xs

theorem first_mem (p : FractionCenter) (xs : List FractionCenter) :
    p ∈ firstCenters xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [firstCenters,firstBy]
  | cons a xs ih =>
    unfold firstCenters at ih
    by_cases h : p = a <;> simp [firstCenters,firstBy,ih,h]

theorem first_unique (xs : List FractionCenter) : (firstCenters xs).Nodup := by
  induction xs with
  | nil => simp [firstCenters,firstBy]
  | cons a xs ih =>
    rw [firstCenters,firstBy,List.nodup_cons]
    exact ⟨by simp,ih.sublist List.filter_sublist⟩

theorem first_fold (xs pre best : List FractionCenter) (k : Nat) :
    foldRepairs pre (shortLists k (firstCenters xs)) best =
      foldRepairs pre (shortLists k xs) best :=
  firstBy_fold id (by simp) xs pre best k

theorem first_exact (xs : List FractionCenter) :
    streamedRepair (firstCenters xs) = streamedRepair xs := by
  rw [streamedRepair,streamedRepair,scan_fold,scan_fold,first_fold]

theorem first_cost (xs : List FractionCenter) :
    removalCost xs = (xs.length - (firstCenters xs).length) + removalCost (firstCenters xs) := by
  have eq := first_exact xs
  rw [streamed_exact,streamed_exact] at eq
  have a := (first_subset xs).length_le
  have b := (repair_feasible (firstCenters xs)).1.length_le
  unfold removalCost
  rw [eq] at b ⊢
  omega

theorem last_copy_changes_order :
    let a : FractionCenter := ⟨(1,1),1,by decide⟩
    let b : FractionCenter := ⟨(3,3),1,by decide⟩
    (streamedRepair [a,b,a]).map FractionCenter.num = [(1,1),(3,3)] ∧
    (streamedRepair [b,a]).map FractionCenter.num = [(3,3),(1,1)] := by decide

def SameLocation (p q : FractionCenter) : Prop :=
  dilate p.den q.num = dilate q.den p.num

theorem location_symm {p q : FractionCenter} (h : SameLocation p q) :
    SameLocation q p := Eq.symm h

theorem dilation_cancel {d : Int} (hd : 0 < d) {x y : Point}
    (h : dilate d x = dilate d y) : x = y := by
  have eq := congrArg (quotientPoint d) h
  simpa only [quotient_dilate hd] using eq

theorem location_trans {p q r : FractionCenter} (h : SameLocation p q)
    (g : SameLocation q r) : SameLocation p r := by
  unfold SameLocation
  apply dilation_cancel q.positive
  unfold SameLocation at h g
  rw [dilate_comp,Int.mul_comm q.den p.den,← dilate_comp,g,
    dilate_comp,Int.mul_comm p.den r.den,← dilate_comp,h,
    dilate_comp,dilate_comp,Int.mul_comm r.den q.den]

theorem reduce_location (p : FractionCenter) : SameLocation p (reduceCenter p) := by
  unfold SameLocation
  calc
    _ = dilate ((reduceCenter p).den * contentFactor p) (reduceCenter p).num := by
      rw [recover_den]
    _ = _ := by rw [← dilate_comp,recover_coords]

theorem reduced_den_le {p q : FractionCenter} (eq : SameLocation p q) :
    (reduceCenter p).den ≤ (reduceCenter q).den := by
  obtain ⟨k,hk,h⟩ := exact_factor (reduceCenter q).positive
    (location_trans eq (reduce_location q))
  have b := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
    (Int.le_of_lt (reduceCenter p).positive)
  rw [Int.mul_one,← h] at b
  exact b

theorem reduced_key_iff (p q : FractionCenter) :
    reduceCenter p = reduceCenter q ↔ SameLocation p q := by
  constructor
  · intro eq
    have h := reduce_location p
    rw [eq] at h
    exact location_trans h (location_symm (reduce_location q))
  · intro h
    have den := Int.le_antisymm (reduced_den_le h) (reduced_den_le (location_symm h))
    have same := location_trans (location_symm (reduce_location p))
      (location_trans h (reduce_location q))
    unfold SameLocation at same
    rw [← den] at same
    have num := (dilation_cancel (reduceCenter p).positive same).symm
    suffices ∀ x y : FractionCenter, x.den = y.den → x.num = y.num → x = y from
      this _ _ den num
    rintro ⟨x,a,ha⟩ ⟨y,b,hb⟩
    simp
    exact fun h k => ⟨k,h⟩

def firstLocations := firstBy reduceCenter

theorem locations_unique (xs : List FractionCenter) :
    ((firstLocations xs).map reduceCenter).Nodup := by
  rw [firstLocations,firstBy_keys]
  exact first_unique _

theorem locations_cover (p : FractionCenter) (xs : List FractionCenter) :
    (∃ q ∈ firstLocations xs, SameLocation q p) ↔ ∃ q ∈ xs, SameLocation q p := by
  simp only [← reduced_key_iff]
  rw [← List.mem_map,← List.mem_map,firstLocations,firstBy_keys]
  exact first_mem _ _

theorem locations_exact (xs : List FractionCenter) :
    streamedRepair (firstLocations xs) = streamedRepair xs := by
  rw [streamedRepair,streamedRepair,scan_fold,scan_fold,firstLocations,
    firstBy_fold reduceCenter reduce_valid]

theorem locations_cost (xs : List FractionCenter) :
    removalCost xs = (xs.length - (firstLocations xs).length) + removalCost (firstLocations xs) := by
  have eq := locations_exact xs
  rw [streamed_exact,streamed_exact] at eq
  have a : (firstLocations xs).length ≤ xs.length := (firstBy_subset reduceCenter xs).length_le
  have b := (repair_feasible (firstLocations xs)).1.length_le
  unfold removalCost
  rw [eq] at b ⊢
  omega

theorem different_denominators :
    let a : FractionCenter := ⟨(2,2),2,by decide⟩
    let b : FractionCenter := ⟨(3,3),1,by decide⟩
    let c : FractionCenter := ⟨(5,5),5,by decide⟩
    firstLocations [a,b,c] = [a,b] ∧ streamedRepair [a,b,c] = [a,b] := by decide

abbrev PrizeDisk := FractionCenter × Nat

def prizeValid (xs : List PrizeDisk) := fractionValid (xs.map Prod.fst)

def prize (xs : List PrizeDisk) := totalWeight xs Prod.snd

theorem prize_cons (a : PrizeDisk) (xs : List PrizeDisk) :
    prize (a::xs) = a.2 + prize xs := rfl

theorem prize_move {xs ys : List PrizeDisk} (perm : xs.Perm ys) :
    prize xs = prize ys := weight_perm perm _

theorem prize_reorder {xs ys : List PrizeDisk} (perm : xs.Perm ys) (ok : prizeValid xs) :
    prizeValid ys := fraction_reorder ok (perm.map Prod.fst)

def prizeChoices (ps : List PrizeDisk) :=
  (shortLists 4 ps).filter fun xs => (diagnose (xs.map Prod.fst)).isNone

theorem prize_choices (xs ps : List PrizeDisk) :
    xs ∈ prizeChoices ps ↔ xs.Sublist ps ∧ prizeValid xs := by
  have clear : (diagnose (xs.map Prod.fst)).isNone = true ↔ prizeValid xs := by
    rw [prizeValid,← fraction_check_iff,← diagnose_iff]
    cases diagnose (xs.map Prod.fst) <;> simp
  rw [prizeChoices,List.mem_filter,short_spec,clear]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  simpa using fraction_upper h.2

def richest : List (List PrizeDisk) → List PrizeDisk
  | [] => []
  | x::xs =>
    let y := richest xs
    if prize y < prize x then x else y

theorem richest_spec (rows : List (List PrizeDisk)) :
    (richest rows = [] ∨ richest rows ∈ rows) ∧
    ∀ x ∈ rows, prize x ≤ prize (richest rows) := by
  induction rows with
  | nil => simp [richest]
  | cons a xs ih =>
    simp only [richest,List.forall_mem_cons]
    split
    · rename_i gt
      exact ⟨Or.inr (by simp),Nat.le_refl _,fun x hx =>
        Nat.le_trans (ih.2 x hx) (Nat.le_of_lt gt)⟩
    · rename_i le
      exact ⟨ih.1.imp_right (List.mem_cons_of_mem _),Nat.le_of_not_gt le,ih.2⟩

def prizeRepair (ps : List PrizeDisk) := richest (prizeChoices ps)

theorem prize_feasible (ps : List PrizeDisk) :
    (prizeRepair ps).Sublist ps ∧ prizeValid (prizeRepair ps) := by
  unfold prizeRepair
  rcases (richest_spec (prizeChoices ps)).1 with h | h
  · rw [h]
    exact ⟨List.nil_sublist _,by simp [prizeValid,fractionValid]⟩
  · exact (prize_choices _ _).mp h

theorem prize_optimal {xs ps : List PrizeDisk} (sub : xs.Sublist ps) (ok : prizeValid xs) :
    prize xs ≤ prize (prizeRepair ps) :=
  (richest_spec (prizeChoices ps)).2 xs ((prize_choices _ _).mpr ⟨sub,ok⟩)

theorem prize_under_permutation {ps qs : List PrizeDisk} (perm : ps.Perm qs) :
    prize (prizeRepair ps) ≤ prize (prizeRepair qs) := by
  obtain ⟨sub,ok⟩ := prize_feasible ps
  obtain ⟨ys,e,s⟩ := List.exists_perm_sublist sub perm
  rw [← prize_move e]
  exact prize_optimal s (prize_reorder e.symm ok)

theorem prize_invariant {ps qs : List PrizeDisk} (perm : ps.Perm qs) :
    prize (prizeRepair ps) = prize (prizeRepair qs) :=
  Nat.le_antisymm (prize_under_permutation perm) (prize_under_permutation perm.symm)

theorem prize_replace {a b : PrizeDisk} {xs : List PrizeDisk} (same : SameLocation a.1 b.1)
    (ok : prizeValid (a::xs)) : prizeValid (b::xs) := by
  unfold prizeValid at *
  apply (reduce_valid _).mp
  have mapped := (reduce_valid _).mpr ok
  simpa only [List.map_cons,(reduced_key_iff _ _).mpr same] using mapped

theorem prize_no_second {a b : PrizeDisk} {xs : List PrizeDisk} (same : SameLocation a.1 b.1)
    (ok : prizeValid (a::xs)) : b ∉ xs := by
  intro mem
  have h := prize_replace same ok
  have sub : [b,b].Sublist (b::xs) := .cons₂ b (List.singleton_sublist.mpr mem)
  exact duplicate_invalid b.1 (fraction_sublist h (sub.map Prod.fst))

theorem expose_member {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    ∃ ys, xs.Perm (a::ys) ∧ ys.Sublist xs :=
  ⟨_,List.perm_cons_erase h,List.erase_sublist⟩

theorem expose_available {α : Type} [DecidableEq α] {a : α} {xs ys : List α}
    (mem : a ∈ xs) (sub : ys.Sublist xs) (absent : a ∉ ys) :
    ∃ zs, xs.Perm (a::zs) ∧ (a::ys).Sublist (a::zs) := by
  have e := List.Sublist.erase a sub
  rw [List.erase_of_not_mem absent] at e
  exact ⟨_,List.perm_cons_erase mem,.cons₂ a e⟩

theorem prize_heaviest {ps : List PrizeDisk} {a b : PrizeDisk}
    (chosen : a ∈ prizeRepair ps) (available : b ∈ ps) (same : SameLocation a.1 b.1) :
    b.2 ≤ a.2 := by
  obtain ⟨sub,ok⟩ := prize_feasible ps
  obtain ⟨ys,moved,rest⟩ := expose_member chosen
  have front := prize_reorder moved ok
  have absent := prize_no_second same front
  obtain ⟨zs,perm,candidate⟩ := expose_available available (rest.trans sub) absent
  have bound := prize_optimal candidate (prize_replace same front)
  rw [← prize_invariant perm,prize_move moved,prize_cons,prize_cons] at bound
  omega

theorem later_heavier :
    let a : FractionCenter := ⟨(2,2),2,by decide⟩
    let b : FractionCenter := ⟨(5,5),5,by decide⟩
    prizeRepair [(a,2),(b,9)] = [(b,9)] := by decide

theorem weight_beats_count :
    let c : FractionCenter := ⟨(2,2),1,by decide⟩
    let ps := (c,5) :: mixedCorners.map (fun p => (p,1))
    prizeRepair ps = [(c,5)] ∧ (repairPacking (ps.map Prod.fst)).length = 4 := by decide

def diskKey (a : PrizeDisk) := reduceCenter a.1

def RewardCover (xs ys : List PrizeDisk) : Prop :=
  ∀ a ∈ xs, ∃ b ∈ ys, diskKey b = diskKey a ∧ a.2 ≤ b.2

theorem prize_keys (xs : List PrizeDisk) :
    fractionValid (xs.map diskKey) ↔ prizeValid xs := by
  simpa only [List.map_map,Function.comp_def,diskKey,prizeValid] using
    reduce_valid (xs.map Prod.fst)

theorem reward_lift {xs ys : List PrizeDisk} (cover : RewardCover xs ys) :
    ∃ zs, zs ⊆ ys ∧ zs.map diskKey = xs.map diskKey ∧ prize xs ≤ prize zs := by
  induction xs with
  | nil => exact ⟨[],by simp,rfl,Nat.le_refl _⟩
  | cons a xs ih =>
    obtain ⟨b,hb,eq,le⟩ := cover a (by simp)
    obtain ⟨zs,sub,keys,score⟩ := ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    refine ⟨b::zs,?_,by simp [eq,keys],?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact hb
      · exact sub mem
    · rw [prize_cons,prize_cons]
      omega

theorem prize_nodup {xs : List PrizeDisk} (ok : prizeValid xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    apply List.nodup_cons.mpr
    refine ⟨prize_no_second (a := a) (b := a) rfl ok,ih ?_⟩
    exact fraction_sublist ok ((List.sublist_cons_self a xs).map Prod.fst)

theorem subset_reorder {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) :
    ∃ zs : List α, zs.Sublist ys ∧ zs.Perm xs := by
  induction xs generalizing ys with
  | nil => exact ⟨[],List.nil_sublist _,List.Perm.refl _⟩
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ws,perm,_⟩ := expose_member (sub (show a ∈ a::xs by simp))
    have rest : xs ⊆ ws := by
      intro x hx
      have ne : x ≠ a := by intro e; exact fresh (e ▸ hx)
      exact (List.mem_cons.mp (perm.mem_iff.mp (sub (List.mem_cons_of_mem _ hx)))).resolve_left ne
    obtain ⟨zs,hz,e⟩ := ih tail rest
    obtain ⟨us,f,hu⟩ := List.exists_perm_sublist (List.Sublist.cons₂ a hz) perm.symm
    exact ⟨us,hu,f.trans (e.cons a)⟩

theorem reward_monotone {ps qs : List PrizeDisk} (cover : RewardCover ps qs) :
    prize (prizeRepair ps) ≤ prize (prizeRepair qs) := by
  obtain ⟨sub,ok⟩ := prize_feasible ps
  have c : RewardCover (prizeRepair ps) qs := fun a ha => cover a (sub.subset ha)
  obtain ⟨zs,subset,eq,le⟩ := reward_lift c
  have validZ : prizeValid zs := (prize_keys _).mp (by rw [eq]; exact (prize_keys _).mpr ok)
  obtain ⟨us,hu,f⟩ := subset_reorder (prize_nodup validZ) subset
  rw [← prize_move f] at le
  exact Nat.le_trans le (prize_optimal hu (prize_reorder f.symm validZ))

def beatsRecord (a b : PrizeDisk) : Bool :=
  decide (diskKey b = diskKey a ∧ a.2 < b.2)

def topRecords : List PrizeDisk → List PrizeDisk
  | [] => []
  | a::xs =>
    let tail := topRecords xs
    if tail.any (beatsRecord a) then tail
    else a :: tail.filter (fun b => decide (diskKey b ≠ diskKey a))

theorem top_sublist (xs : List PrizeDisk) : (topRecords xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a xs ih =>
    simp only [topRecords]
    split
    · exact .cons a ih
    · exact .cons₂ a (List.filter_sublist.trans ih)

theorem top_unique (xs : List PrizeDisk) : ((topRecords xs).map diskKey).Nodup := by
  induction xs with
  | nil => simp [topRecords]
  | cons a xs ih =>
    simp only [topRecords]
    split
    · exact ih
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih.sublist (List.filter_sublist.map diskKey)⟩
      intro mem
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
      exact (of_decide_eq_true (List.mem_filter.mp hb).2) eq

theorem top_cover (xs : List PrizeDisk) : RewardCover xs (topRecords xs) := by
  induction xs with
  | nil => intro a h; simp at h
  | cons a xs ih =>
    intro x hx
    simp only [topRecords]
    split
    · rename_i hit
      rcases List.mem_cons.mp hx with rfl | mem
      · obtain ⟨b,hb,h⟩ := List.any_eq_true.mp hit
        unfold beatsRecord at h
        obtain ⟨eq,lt⟩ := of_decide_eq_true h
        exact ⟨b,hb,eq,Nat.le_of_lt lt⟩
      · exact ih x mem
    · rename_i miss
      rcases List.mem_cons.mp hx with rfl | mem
      · exact ⟨x,by simp,rfl,Nat.le_refl _⟩
      obtain ⟨b,hb,eq,le⟩ := ih x mem
      by_cases same : diskKey b = diskKey a
      · have bound : b.2 ≤ a.2 := by
          apply Nat.le_of_not_gt
          intro lt
          exact miss (List.any_eq_true.mpr ⟨b,hb,decide_eq_true ⟨same,lt⟩⟩)
        exact ⟨a,by simp,same.symm.trans eq,Nat.le_trans le bound⟩
      · exact ⟨b,List.mem_cons_of_mem _ (List.mem_filter.mpr
          ⟨hb,decide_eq_true same⟩),eq,le⟩

theorem top_optimum (xs : List PrizeDisk) :
    prize (prizeRepair (topRecords xs)) = prize (prizeRepair xs) := by
  apply Nat.le_antisymm
  · apply reward_monotone
    exact fun a ha => ⟨a,(top_sublist xs).subset ha,rfl,Nat.le_refl _⟩
  · exact reward_monotone (top_cover xs)

theorem top_repair_original (xs : List PrizeDisk) :
    (prizeRepair (topRecords xs)).Sublist xs ∧ prizeValid (prizeRepair (topRecords xs)) ∧
    ∀ ys, ys.Sublist xs → prizeValid ys → prize ys ≤ prize (prizeRepair (topRecords xs)) := by
  obtain ⟨sub,ok⟩ := prize_feasible (topRecords xs)
  refine ⟨sub.trans (top_sublist xs),ok,?_⟩
  rw [top_optimum]
  exact fun _ h v => prize_optimal h v

theorem top_tie_example :
    let a : FractionCenter := ⟨(2,2),2,by decide⟩
    let b : FractionCenter := ⟨(3,3),1,by decide⟩
    let c : FractionCenter := ⟨(5,5),5,by decide⟩
    topRecords [(a,7),(b,3),(c,7)] = [(a,7),(b,3)] ∧
    topRecords [(a,7),(b,3),(c,8)] = [(b,3),(c,8)] := by decide

def bonus (d : Nat) (a : PrizeDisk) : PrizeDisk := (a.1,a.2+d)

def bonusValue (xs : List PrizeDisk) (d : Nat) :=
  prize (prizeRepair (xs.map (bonus d)))

theorem bonus_zero (xs : List PrizeDisk) : bonusValue xs 0 = prize (prizeRepair xs) := by
  have eq : bonus 0 = id := by funext a; rfl
  simp [bonusValue,eq]

theorem bonus_feasible (xs : List PrizeDisk) (d : Nat) :
    prizeValid (xs.map (bonus d)) ↔ prizeValid xs := by
  simp [prizeValid,List.map_map,Function.comp_def,bonus]

theorem bonus_sum (xs : List PrizeDisk) (d : Nat) :
    prize (xs.map (bonus d)) = prize xs + xs.length*d := by
  induction xs with
  | nil => simp [prize,totalWeight]
  | cons a xs ih =>
    rw [List.map_cons,prize_cons,prize_cons,ih,List.length_cons,Nat.succ_mul]
    change a.2 + d + _ = _
    omega

theorem bonus_lower {ys xs : List PrizeDisk} (sub : ys.Sublist xs)
    (ok : prizeValid ys) (d : Nat) :
    prize ys + ys.length*d ≤ bonusValue xs d := by
  rw [← bonus_sum]
  exact prize_optimal (sub.map (bonus d)) ((bonus_feasible _ _).mpr ok)

theorem bonus_witness (xs : List PrizeDisk) (d : Nat) :
    ∃ ys : List PrizeDisk, ys.Sublist xs ∧ prizeValid ys ∧ ys.length ≤ 4 ∧
      bonusValue xs d = prize ys + ys.length*d := by
  obtain ⟨sub,ok⟩ := prize_feasible (xs.map (bonus d))
  obtain ⟨ys,hy,eq⟩ := List.sublist_map_iff.mp sub
  rw [eq,bonus_feasible] at ok
  have cap := fraction_upper ok
  rw [List.length_map] at cap
  exact ⟨ys,hy,ok,cap,by rw [bonusValue,eq,bonus_sum]⟩

theorem bonus_increment (xs : List PrizeDisk) (d t : Nat) :
    bonusValue xs d ≤ bonusValue xs (d+t) ∧
    bonusValue xs (d+t) ≤ bonusValue xs d + 4*t := by
  obtain ⟨a,sa,va,_,ea⟩ := bonus_witness xs d
  obtain ⟨b,sb,vb,cb,eb⟩ := bonus_witness xs (d+t)
  have lo := bonus_lower sa va (d+t)
  have hi := bonus_lower sb vb d
  have bound := Nat.mul_le_mul_right t cb
  rw [Nat.mul_add] at lo eb
  omega

theorem bonus_convex (xs : List PrizeDisk) (d t : Nat) :
    2 * bonusValue xs (d+t) ≤ bonusValue xs d + bonusValue xs (d+t+t) := by
  obtain ⟨ys,sub,ok,_,eq⟩ := bonus_witness xs (d+t)
  have left := bonus_lower sub ok d
  have right := bonus_lower sub ok (d+t+t)
  simp only [Nat.mul_add] at eq right
  omega

theorem bonus_size_mono {xs a b : List PrizeDisk} {d e : Nat} (lt : d < e)
    (sa : a.Sublist xs) (va : prizeValid a) (sb : b.Sublist xs) (vb : prizeValid b)
    (ea : bonusValue xs d = prize a + a.length*d)
    (eb : bonusValue xs e = prize b + b.length*e) : a.length ≤ b.length := by
  have l := bonus_lower sa va e
  have r := bonus_lower sb vb d
  apply Nat.le_of_mul_le_mul_right _ (show 0 < e-d by omega)
  rw [Nat.mul_sub,Nat.mul_sub]
  have ha := Nat.mul_le_mul_left a.length (Nat.le_of_lt lt)
  have hb := Nat.mul_le_mul_left b.length (Nat.le_of_lt lt)
  omega

def ApproxCover (d : Nat) (xs ys : List PrizeDisk) : Prop :=
  ∀ a ∈ xs, ∃ b ∈ ys, diskKey b = diskKey a ∧ a.2 ≤ b.2 + d

theorem approx_bound {xs ys : List PrizeDisk} {d : Nat} (h : ApproxCover d xs ys) :
    prize (prizeRepair xs) ≤ prize (prizeRepair ys) + 4*d := by
  have cover : RewardCover xs (ys.map (bonus d)) := by
    intro a ha
    obtain ⟨b,hb,eq,le⟩ := h a ha
    exact ⟨bonus d b,List.mem_map_of_mem hb,eq,le⟩
  have bound := (bonus_increment ys 0 d).2
  rw [Nat.zero_add,bonus_zero] at bound
  exact Nat.le_trans (reward_monotone cover) bound

theorem approx_compose {xs ys zs : List PrizeDisk} {d e : Nat}
    (h : ApproxCover d xs ys) (g : ApproxCover e ys zs) : ApproxCover (d+e) xs zs := by
  intro a ha
  obtain ⟨b,hb,kb,lb⟩ := h a ha
  obtain ⟨c,hc,kc,lc⟩ := g b hb
  exact ⟨c,hc,kc.trans kb,by omega⟩

theorem reward_stability {xs ys : List PrizeDisk} {d : Nat}
    (h : ApproxCover d xs ys) (g : ApproxCover d ys xs) :
    (prize (prizeRepair xs) - prize (prizeRepair ys)) +
      (prize (prizeRepair ys) - prize (prizeRepair xs)) ≤ 4*d := by
  have := approx_bound h
  have := approx_bound g
  omega

def uniformCorners (w : Nat) : List PrizeDisk := mixedCorners.map fun p => (p,w)

theorem uniform_value (w : Nat) : prize (prizeRepair (uniformCorners w)) = 4*w := by
  have ok : prizeValid (uniformCorners w) := by
    simpa [prizeValid,uniformCorners,List.map_map,Function.comp_def] using mixed_optimal.1
  have lower := prize_optimal (List.Sublist.refl _) ok
  have value : prize (uniformCorners w) = 4*w := by
    simp [uniformCorners,mixedCorners,prize,totalWeight]
    omega
  have upper := (bonus_increment (uniformCorners 0) 0 w).2
  rw [Nat.zero_add,bonus_zero] at upper
  have eq : (uniformCorners 0).map (bonus w) = uniformCorners w := by
    simp [uniformCorners,List.map_map,Function.comp_def,bonus]
  have zero : prize (prizeRepair (uniformCorners 0)) = 0 := by decide
  rw [bonusValue,eq,zero] at upper
  omega

theorem sharp_reward_change (w d : Nat) :
    ApproxCover d (uniformCorners (w+d)) (uniformCorners w) ∧
    ApproxCover d (uniformCorners w) (uniformCorners (w+d)) ∧
    prize (prizeRepair (uniformCorners (w+d))) = prize (prizeRepair (uniformCorners w)) + 4*d := by
  refine ⟨?_,?_,by rw [uniform_value,uniform_value,Nat.mul_add]⟩
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact ⟨(p,w),List.mem_map_of_mem hp,rfl,Nat.le_refl _⟩
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact ⟨(p,w+d),List.mem_map_of_mem hp,rfl,by change w ≤ w+d+d; omega⟩

def maxCount (xs : List PrizeDisk) := (longestChoice (prizeChoices xs)).length

def fullChoices (xs : List PrizeDisk) :=
  (prizeChoices xs).filter (fun ys => decide (ys.length = maxCount xs))

def fullReward (xs : List PrizeDisk) := prize (richest (fullChoices xs))

theorem count_attained (xs : List PrizeDisk) :
    longestChoice (prizeChoices xs) ∈ prizeChoices xs := by
  rcases longest_member (prizeChoices xs) with h | h
  · rw [h,prize_choices]
    exact ⟨List.nil_sublist _,by simp [prizeValid,fractionValid]⟩
  · exact h

theorem full_attained (xs : List PrizeDisk) :
    ∃ ys ∈ prizeChoices xs, ys.length = maxCount xs ∧ prize ys = fullReward xs := by
  have mem : longestChoice (prizeChoices xs) ∈ fullChoices xs :=
    List.mem_filter.mpr ⟨count_attained xs,decide_eq_true rfl⟩
  obtain ⟨either,bound⟩ := richest_spec (fullChoices xs)
  rcases either with empty | won
  · refine ⟨_,count_attained xs,rfl,?_⟩
    have le := bound _ mem
    unfold fullReward
    rw [empty] at le ⊢
    exact Nat.le_antisymm le (Nat.zero_le _)
  · obtain ⟨m,e⟩ := List.mem_filter.mp won
    exact ⟨_,m,of_decide_eq_true e,rfl⟩

theorem full_bound {xs ys : List PrizeDisk} (mem : ys ∈ prizeChoices xs)
    (len : ys.length = maxCount xs) : prize ys ≤ fullReward xs :=
  (richest_spec (fullChoices xs)).2 ys (List.mem_filter.mpr ⟨mem,decide_eq_true len⟩)

def neededBonus (n w : Nat) (ys : List PrizeDisk) :=
  if ys.length < n ∧ w ≤ prize ys then (prize ys - w) / (n - ys.length) + 1 else 0

theorem needed_iff (n w d : Nat) (ys : List PrizeDisk) :
    neededBonus n w ys ≤ d ↔
      (ys.length < n → prize ys + ys.length*d < w + n*d) := by
  unfold neededBonus
  by_cases lt : ys.length < n
  · have mul := Nat.mul_le_mul_right d (Nat.le_of_lt lt)
    by_cases le : w ≤ prize ys
    · rw [if_pos ⟨lt,le⟩,show ∀ z : Nat, z + 1 ≤ d ↔ z < d from fun _ => Iff.rfl,Nat.div_lt_iff_lt_mul (by omega),
        Nat.mul_comm d (n-ys.length),Nat.sub_mul]
      omega
    · rw [if_neg (by omega)]
      omega
  · rw [if_neg (by omega)]
    omega

def bonusThreshold (xs : List PrizeDisk) :=
  (prizeChoices xs).foldr (fun ys t => max (neededBonus (maxCount xs) (fullReward xs) ys) t) 0

theorem max_fold_iff {α : Type} (f : α → Nat) (rows : List α) (d : Nat) :
    rows.foldr (fun x t => max (f x) t) 0 ≤ d ↔ ∀ x ∈ rows, f x ≤ d := by
  induction rows with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons,List.forall_mem_cons,← ih]
    omega

theorem threshold_iff (xs : List PrizeDisk) (d : Nat) :
    bonusThreshold xs ≤ d ↔ ∀ ys ∈ prizeChoices xs, ys.length < maxCount xs →
      prize ys + ys.length*d < fullReward xs + maxCount xs*d := by
  unfold bonusThreshold
  rw [max_fold_iff (neededBonus (maxCount xs) (fullReward xs))]
  simp only [needed_iff]

theorem full_lower (xs : List PrizeDisk) (d : Nat) :
    fullReward xs + maxCount xs*d ≤ bonusValue xs d := by
  obtain ⟨ys,mem,sz,val⟩ := full_attained xs
  obtain ⟨sub,ok⟩ := (prize_choices _ _).mp mem
  rw [← val,← sz]
  exact bonus_lower sub ok d

def ForcesFull (xs : List PrizeDisk) (d : Nat) : Prop :=
  ∀ ys ∈ prizeChoices xs, prize ys + ys.length*d = bonusValue xs d →
    ys.length = maxCount xs

theorem forces_exact (xs : List PrizeDisk) (d : Nat) :
    ForcesFull xs d ↔ bonusThreshold xs ≤ d := by
  rw [threshold_iff]
  constructor
  · intro force ys mem lt
    obtain ⟨zs,sub,ok,_,eq⟩ := bonus_witness xs d
    have mz := (prize_choices _ _).mpr ⟨sub,ok⟩
    have sz := force zs mz eq.symm
    have upper := full_bound mz sz
    obtain ⟨sy,vy⟩ := (prize_choices _ _).mp mem
    have le := bonus_lower sy vy d
    have ne : prize ys + ys.length*d ≠ bonusValue xs d :=
      fun tie => Nat.ne_of_lt lt (force ys mem tie)
    rw [sz] at eq
    omega
  · intro strict ys mem eq
    have le : ys.length ≤ maxCount xs := longest_bound mem
    by_cases lt : ys.length < maxCount xs
    · have h := strict ys mem lt
      have := full_lower xs d
      omega
    · omega

theorem bonus_linear {xs : List PrizeDisk} {d : Nat} (h : bonusThreshold xs ≤ d) :
    bonusValue xs d = fullReward xs + maxCount xs*d := by
  obtain ⟨ys,sub,ok,_,eq⟩ := bonus_witness xs d
  have mem := (prize_choices _ _).mpr ⟨sub,ok⟩
  have sz := (forces_exact xs d).mpr h ys mem eq.symm
  have upper := full_bound mem sz
  have lower := full_lower xs d
  rw [sz] at eq
  omega

theorem threshold_upper (xs : List PrizeDisk) :
    bonusThreshold xs ≤ prize (prizeRepair xs) - fullReward xs + 1 := by
  apply (threshold_iff _ _).mpr
  intro ys mem lt
  obtain ⟨sub,ok⟩ := (prize_choices _ _).mp mem
  have := prize_optimal sub ok
  have bound := Nat.mul_le_mul_right (prize (prizeRepair xs) - fullReward xs + 1) lt
  rw [Nat.succ_mul] at bound
  omega

theorem bonus_tie_boundary :
    let xs := ((⟨(2,2),1,by decide⟩,10) : PrizeDisk) :: uniformCorners 1
    bonusThreshold xs = 3 ∧ bonusValue xs 2 = 12 ∧ bonusValue xs 3 = 16 := by
  decide

def levelReward (rows : List (List PrizeDisk)) (k : Nat) :=
  prize (richest (rows.filter (fun ys => decide (ys.length = k))))

theorem level_upper {xs ys : List PrizeDisk} (mem : ys ∈ prizeChoices xs) :
    prize ys ≤ levelReward (prizeChoices xs) ys.length :=
  (richest_spec _).2 ys (List.mem_filter.mpr ⟨mem,decide_eq_true rfl⟩)

theorem level_witness (xs : List PrizeDisk) (k : Nat) (le : k ≤ maxCount xs) :
    ∃ ys ∈ prizeChoices xs, ys.length = k ∧ prize ys = levelReward (prizeChoices xs) k := by
  let rows := (prizeChoices xs).filter (fun ys => decide (ys.length = k))
  have witness : ∃ ys ∈ rows, ys.length = k := by
    obtain ⟨zs,mem,sz,_⟩ := full_attained xs
    obtain ⟨sub,ok⟩ := (prize_choices _ _).mp mem
    have len : (zs.take k).length = k := by rw [List.length_take,sz,Nat.min_eq_left le]
    have take : (zs.take k).Sublist zs := List.take_sublist _ _
    have good := (prize_choices _ _).mpr
      ⟨take.trans sub,fraction_sublist ok (take.map Prod.fst)⟩
    exact ⟨_,List.mem_filter.mpr ⟨good,decide_eq_true len⟩,len⟩
  obtain ⟨either,bound⟩ := richest_spec rows
  rcases either with empty | won
  · obtain ⟨ys,hy,sz⟩ := witness
    refine ⟨ys,(List.mem_filter.mp hy).1,sz,?_⟩
    have h := bound ys hy
    change prize ys = prize (richest rows)
    rw [empty] at h ⊢
    exact Nat.le_antisymm h (Nat.zero_le _)
  · obtain ⟨mem,h⟩ := List.mem_filter.mp won
    exact ⟨_,mem,of_decide_eq_true h,rfl⟩

abbrev RewardTable := List (Nat × Nat)

def rewardTable (xs : List PrizeDisk) : RewardTable :=
  let rows := prizeChoices xs
  (List.range ((longestChoice rows).length + 1)).reverse.map
    (fun k => (k,levelReward rows k))

theorem table_size (xs : List PrizeDisk) :
    (rewardTable xs).length = maxCount xs + 1 ∧ (rewardTable xs).length ≤ 5 := by
  have cap := (prize_choices _ _).mp (count_attained xs)
  have bound := fraction_upper cap.2
  rw [List.length_map] at bound
  have sz : (rewardTable xs).length = maxCount xs + 1 := by simp [rewardTable,maxCount]
  exact ⟨sz,by rw [sz]; exact Nat.succ_le_succ bound⟩

theorem table_head (xs : List PrizeDisk) :
    (rewardTable xs).headD (0,0) = (maxCount xs,fullReward xs) := by
  simp only [rewardTable,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.map_cons]
  rfl

theorem table_member {xs : List PrizeDisk} {k w : Nat} :
    (k,w) ∈ rewardTable xs ↔ k ≤ maxCount xs ∧ w = levelReward (prizeChoices xs) k := by
  simp [rewardTable,maxCount,eq_comm,Nat.lt_succ_iff]
  constructor
  · rintro ⟨a,le,rfl,eq⟩; exact ⟨le,eq⟩
  · rintro ⟨le,eq⟩; exact ⟨k,le,rfl,eq⟩

theorem table_realized {xs : List PrizeDisk} {k w : Nat} (h : (k,w) ∈ rewardTable xs) :
    ∃ ys ∈ prizeChoices xs, ys.length = k ∧ prize ys = w := by
  obtain ⟨le,rfl⟩ := table_member.mp h
  exact level_witness xs k le

theorem table_covers {xs ys : List PrizeDisk} (h : ys ∈ prizeChoices xs) :
    ∃ w, (ys.length,w) ∈ rewardTable xs ∧ prize ys ≤ w :=
  ⟨_,table_member.mpr ⟨longest_bound h,rfl⟩,level_upper h⟩

def tableValue (t : RewardTable) (d : Nat) :=
  t.foldr (fun r v => max (r.2 + r.1*d) v) 0

theorem table_value_exact (xs : List PrizeDisk) (d : Nat) :
    tableValue (rewardTable xs) d = bonusValue xs d := by
  have spec := max_fold_iff (fun r : Nat × Nat => r.2 + r.1*d) (rewardTable xs)
  apply Nat.le_antisymm
  · apply (spec _).mpr
    rintro ⟨k,w⟩ mem
    obtain ⟨ys,hy,rfl,rfl⟩ := table_realized mem
    obtain ⟨sub,ok⟩ := (prize_choices _ _).mp hy
    exact bonus_lower sub ok d
  · obtain ⟨ys,sub,ok,_,eq⟩ := bonus_witness xs d
    obtain ⟨w,mem,le⟩ := table_covers ((prize_choices _ _).mpr ⟨sub,ok⟩)
    have h := (spec (tableValue (rewardTable xs) d)).mp (Nat.le_refl _) _ mem
    rw [eq]
    exact Nat.le_trans (Nat.add_le_add_right le _) h

def levelBonus (head row : Nat × Nat) :=
  if row.1 < head.1 ∧ head.2 ≤ row.2 then (row.2-head.2)/(head.1-row.1)+1 else 0

def tableThreshold (t : RewardTable) :=
  let head := t.headD (0,0)
  t.foldr (fun r v => max (levelBonus head r) v) 0

theorem table_threshold_exact (xs : List PrizeDisk) :
    tableThreshold (rewardTable xs) = bonusThreshold xs := by
  unfold tableThreshold
  rw [table_head]
  have spec := max_fold_iff (levelBonus (maxCount xs,fullReward xs)) (rewardTable xs)
  apply Nat.le_antisymm
  · apply (spec _).mpr
    rintro ⟨k,w⟩ mem
    obtain ⟨ys,hy,rfl,rfl⟩ := table_realized mem
    exact (needed_iff _ _ _ ys).mpr ((threshold_iff xs _).mp (Nat.le_refl _) ys hy)
  · apply (threshold_iff xs _).mpr
    intro ys mem lt
    obtain ⟨w,hw,le⟩ := table_covers mem
    obtain ⟨zs,hz,sz,val⟩ := table_realized hw
    have bound := (spec _).mp (Nat.le_refl _) _ hw
    rw [← sz,← val] at bound
    have strict := (needed_iff (maxCount xs) (fullReward xs) _ zs).mp bound (by omega)
    rw [sz,val] at strict
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right le _) strict

theorem table_tie_example :
    let xs := ((⟨(2,2),1,by decide⟩,10) : PrizeDisk) :: uniformCorners 1
    rewardTable xs = [(4,4),(3,3),(2,2),(1,10),(0,0)] ∧
    tableThreshold (rewardTable xs) = 3 := by decide

def foldShort {α β : Type} (step : List α → β → β) :
    Nat → List α → List α → β → β
  | 0, _, pre, acc => step pre acc
  | _+1, [], pre, acc => step pre acc
  | k+1, x::xs, pre, acc =>
    let included := foldShort step k xs (pre ++ [x]) acc
    foldShort step (k+1) xs pre included

theorem fold_short_exact {α β : Type} (step : List α → β → β)
    (k : Nat) (xs pre : List α) (acc : β) :
    foldShort step k xs pre acc =
      (shortLists k xs).foldr (fun ys z => step (pre ++ ys) z) acc := by
  induction xs generalizing k pre acc with
  | nil => cases k <;> simp [foldShort,shortLists]
  | cons x xs ih =>
    cases k with
    | zero => simp [foldShort,shortLists]
    | succ k =>
      rw [foldShort,shortLists,List.foldr_append,List.foldr_map]
      simp only [ih,List.append_assoc,List.singleton_append]

abbrev RewardState := Nat × RewardTable

def recordPrize (ys : List PrizeDisk) (s : RewardState) : RewardState :=
  (max ys.length s.1, s.2.map fun row =>
    (row.1,if ys.length = row.1 then max (prize ys) row.2 else row.2))

def inspectPrize (ys : List PrizeDisk) (s : RewardState) : RewardState :=
  if (diagnose (ys.map Prod.fst)).isNone then recordPrize ys s else s

def initialRewards : RewardState := (0,(List.range 5).map fun k => (k,0))

def summarizeRows (rows : List (List PrizeDisk)) : RewardState :=
  ((longestChoice rows).length,(List.range 5).map fun k => (k,levelReward rows k))

theorem longest_cons_length {α : Type} (x : List α) (rows : List (List α)) :
    (longestChoice (x::rows)).length = max x.length (longestChoice rows).length := by
  simp only [longestChoice]
  split <;> omega

theorem richest_cons_prize (x : List PrizeDisk) (rows : List (List PrizeDisk)) :
    prize (richest (x::rows)) = max (prize x) (prize (richest rows)) := by
  simp only [richest]
  split <;> omega

theorem level_insert (ys : List PrizeDisk) (rows : List (List PrizeDisk)) (k : Nat) :
    levelReward (ys::rows) k =
      if ys.length = k then max (prize ys) (levelReward rows k) else levelReward rows k := by
  by_cases eq : ys.length = k <;> simp [levelReward,List.filter,eq,richest_cons_prize]

theorem record_summary (ys : List PrizeDisk) (rows : List (List PrizeDisk)) :
    recordPrize ys (summarizeRows rows) = summarizeRows (ys::rows) := by
  simp only [recordPrize,summarizeRows,longest_cons_length,List.map_map,Function.comp_def,
    level_insert]

theorem inspect_summary (rows : List (List PrizeDisk)) :
    rows.foldr inspectPrize initialRewards =
      summarizeRows (rows.filter fun ys => (diagnose (ys.map Prod.fst)).isNone) := by
  induction rows with
  | nil => rfl
  | cons ys rows ih =>
    rw [List.foldr_cons,ih]
    cases h : (diagnose (ys.map Prod.fst)).isNone <;>
      simp [inspectPrize,List.filter,h,record_summary]

def streamedState (xs : List PrizeDisk) :=
  foldShort inspectPrize 4 xs [] initialRewards

theorem streamed_summary (xs : List PrizeDisk) :
    streamedState xs = summarizeRows (prizeChoices xs) := by
  rw [streamedState,fold_short_exact]
  simp only [List.nil_append]
  exact inspect_summary _

theorem streamed_slots (xs : List PrizeDisk) :
    (streamedState xs).2.length = 5 ∧ (streamedState xs).1 = maxCount xs := by
  rw [streamed_summary]
  simp [summarizeRows,maxCount]

def streamedTable (xs : List PrizeDisk) : RewardTable :=
  let s := streamedState xs
  (s.2.take (s.1+1)).reverse

theorem take_initial_range {m n : Nat} (h : m ≤ n) :
    (List.range n).take m = List.range m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

theorem streamed_table_exact (xs : List PrizeDisk) :
    streamedTable xs = rewardTable xs := by
  have cap := (table_size xs).2
  rw [(table_size xs).1] at cap
  unfold maxCount at cap
  simp only [streamedTable,streamed_summary,summarizeRows,rewardTable,← List.map_take,
    take_initial_range cap,List.map_reverse]

theorem streamed_value (xs : List PrizeDisk) (d : Nat) :
    tableValue (streamedTable xs) d = bonusValue xs d := by
  rw [streamed_table_exact,table_value_exact]

theorem streamed_threshold (xs : List PrizeDisk) :
    tableThreshold (streamedTable xs) = bonusThreshold xs := by
  rw [streamed_table_exact,table_threshold_exact]

theorem zero_weight_rows :
    streamedTable (uniformCorners 0) = [(4,0),(3,0),(2,0),(1,0),(0,0)] ∧
    streamedTable [] = [(0,0)] := by decide

def canExtend (pre : List PrizeDisk) (x : PrizeDisk) : Bool :=
  inSquare x.1 && (firstOverlap x.1 (pre.map Prod.fst)).isNone

theorem extend_iff {pre : List PrizeDisk} (ok : prizeValid pre) (x : PrizeDisk) :
    canExtend pre x = true ↔ prizeValid (pre ++ [x]) := by
  have perm : (x::pre).Perm (pre ++ [x]) := List.perm_append_comm (l₁ := [x]) (l₂ := pre)
  have eq : prizeValid (pre ++ [x]) ↔ prizeValid (x::pre) :=
    ⟨prize_reorder perm.symm,prize_reorder perm⟩
  rw [eq]
  unfold prizeValid at ok ⊢
  simp only [canExtend,inSquare,Bool.and_eq_true,List.map_cons,valid_cons_fraction,
    ok,and_true,← overlap_none_iff]
  cases firstOverlap x.1 (pre.map Prod.fst) <;> simp

def passesPacking (xs : List PrizeDisk) := (diagnose (xs.map Prod.fst)).isNone

theorem passes_iff (xs : List PrizeDisk) : passesPacking xs = true ↔ prizeValid xs := by
  rw [prizeValid,← fraction_check_iff,← diagnose_iff,passesPacking]
  cases diagnose (xs.map Prod.fst) <;> simp

def guardedStep {β : Type} (step : List PrizeDisk → β → β) (xs : List PrizeDisk) (acc : β) :=
  if passesPacking xs then step xs acc else acc

theorem failed_prefix {β : Type} (step : List PrizeDisk → β → β)
    (xs pre : List PrizeDisk) (k : Nat) (acc : β) (bad : ¬prizeValid pre) :
    foldShort (guardedStep step) k xs pre acc = acc := by
  rw [fold_short_exact]
  generalize shortLists k xs = rows
  induction rows with
  | nil => rfl
  | cons ys rows ih =>
    rw [List.foldr_cons,ih,guardedStep,if_neg]
    intro h
    exact bad (fraction_sublist ((passes_iff _).mp h)
      ((List.sublist_append_left pre ys).map Prod.fst))

def foldCompatible {β : Type} (step : List PrizeDisk → β → β) :
    Nat → List PrizeDisk → List PrizeDisk → β → β
  | 0, _, pre, acc => step pre acc
  | _+1, [], pre, acc => step pre acc
  | k+1, x::xs, pre, acc =>
    let included := if canExtend pre x then
      foldCompatible step k xs (pre ++ [x]) acc else acc
    foldCompatible step (k+1) xs pre included

theorem compatible_exact {β : Type} (step : List PrizeDisk → β → β)
    (k : Nat) (xs pre : List PrizeDisk) (acc : β) (ok : prizeValid pre) :
    foldCompatible step k xs pre acc = foldShort (guardedStep step) k xs pre acc := by
  induction xs generalizing k pre acc with
  | nil => cases k <;> simp [foldCompatible,foldShort,guardedStep,(passes_iff _).mpr ok]
  | cons x xs ih =>
    cases k with
    | zero => simp [foldCompatible,foldShort,guardedStep,(passes_iff _).mpr ok]
    | succ k =>
      rw [foldCompatible,foldShort]
      have inside :
          (if canExtend pre x then foldCompatible step k xs (pre ++ [x]) acc else acc) =
            foldShort (guardedStep step) k xs (pre ++ [x]) acc := by
        split
        · rename_i h
          have validNext := (extend_iff ok x).mp h
          exact ih k _ _ validNext
        · rename_i h
          exact (failed_prefix _ _ _ _ _ (fun v => h ((extend_iff ok x).mpr v))).symm
      rw [inside]
      exact ih _ _ _ ok

theorem guarded_filter {β : Type} (step : List PrizeDisk → β → β)
    (rows : List (List PrizeDisk)) (acc : β) :
    rows.foldr (guardedStep step) acc = (rows.filter passesPacking).foldr step acc := by
  induction rows with
  | nil => rfl
  | cons ys rows ih =>
    rw [List.foldr_cons,ih]
    cases h : passesPacking ys <;> simp [List.filter,guardedStep,h]

theorem compatible_choices {β : Type} (step : List PrizeDisk → β → β)
    (xs : List PrizeDisk) (acc : β) :
    foldCompatible step 4 xs [] acc = (prizeChoices xs).foldr step acc := by
  rw [compatible_exact _ _ _ _ _ (by simp [prizeValid,fractionValid]),fold_short_exact]
  simp only [List.nil_append]
  exact guarded_filter _ _ _

def prunedTable (xs : List PrizeDisk) : RewardTable :=
  let s := foldCompatible recordPrize 4 xs [] initialRewards
  (s.2.take (s.1+1)).reverse

theorem pruned_table_exact (xs : List PrizeDisk) : prunedTable xs = rewardTable xs := by
  rw [← streamed_table_exact]
  have eq : foldCompatible recordPrize 4 xs [] initialRewards = streamedState xs :=
    compatible_exact _ _ _ _ _ (by simp [prizeValid,fractionValid])
  simp only [prunedTable,streamedTable,eq]

def compatibleLeaves (xs : List PrizeDisk) :=
  foldCompatible (fun _ n => n+1) 4 xs [] (0 : Nat)

theorem compatible_leaves (xs : List PrizeDisk) :
    compatibleLeaves xs = (prizeChoices xs).length := by
  rw [compatibleLeaves,compatible_choices]
  generalize prizeChoices xs = rows
  induction rows with
  | nil => rfl
  | cons a rows ih => simp [ih]

theorem leaf_bound (xs : List PrizeDisk) :
    compatibleLeaves xs ≤ (shortLists 4 xs).length := by
  rw [compatible_leaves,prizeChoices]
  exact List.filter_sublist.length_le

theorem central_pruning :
    let xs := ((⟨(2,2),1,by decide⟩,10) : PrizeDisk) :: uniformCorners 1
    compatibleLeaves xs = 17 ∧ (shortLists 4 xs).length = 31 ∧
    prunedTable xs = [(4,4),(3,3),(2,2),(1,10),(0,0)] := by decide

abbrev PrizeTally := Nat × Nat

def addScore (v : Nat) (s : PrizeTally) : PrizeTally :=
  if s.1 < v then (v,1) else if v = s.1 then (v,s.2+1) else s

def winningRows (rows : List (List PrizeDisk)) :=
  rows.filter (fun ys => decide (prize ys = prize (richest rows)))

def winnerTally (rows : List (List PrizeDisk)) : PrizeTally :=
  (prize (richest rows),(winningRows rows).length)

theorem no_above_best (rows : List (List PrizeDisk)) (v : Nat)
    (gt : prize (richest rows) < v) :
    rows.filter (fun ys => decide (prize ys = v)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro ys mem
  have h := (richest_spec rows).2 ys mem
  simp [show prize ys ≠ v by omega]

theorem tally_cons (ys : List PrizeDisk) (rows : List (List PrizeDisk)) :
    winnerTally (ys::rows) = addScore (prize ys) (winnerTally rows) := by
  by_cases gt : prize (richest rows) < prize ys
  · have empty := no_above_best rows (prize ys) gt
    simp [winnerTally,winningRows,richest_cons_prize,Nat.max_eq_left (Nat.le_of_lt gt),
      addScore,gt,List.filter,empty]
  · have le := Nat.le_of_not_gt gt
    by_cases eq : prize ys = prize (richest rows)
    · simp [winnerTally,winningRows,richest_cons_prize,addScore,eq,List.filter]
    · simp [winnerTally,winningRows,richest_cons_prize,Nat.max_eq_right le,
        addScore,gt,eq,List.filter]

def sizeTally (rows : List (List PrizeDisk)) (k : Nat) :=
  winnerTally (rows.filter (fun ys => decide (ys.length = k)))

theorem size_tally_cons (ys : List PrizeDisk) (rows : List (List PrizeDisk)) (k : Nat) :
    sizeTally (ys::rows) k =
      if ys.length = k then addScore (prize ys) (sizeTally rows k) else sizeTally rows k := by
  by_cases eq : ys.length = k <;> simp [sizeTally,List.filter,eq,tally_cons]

abbrev TallyTable := List (Nat × PrizeTally)

def tallyStep (ys : List PrizeDisk) (t : TallyTable) : TallyTable :=
  t.map fun row => (row.1,if ys.length = row.1 then addScore (prize ys) row.2 else row.2)

def tallyRows (rows : List (List PrizeDisk)) : TallyTable :=
  (List.range 5).map fun k => (k,sizeTally rows k)

theorem tally_fold (rows : List (List PrizeDisk)) :
    rows.foldr tallyStep (tallyRows []) = tallyRows rows := by
  induction rows with
  | nil => rfl
  | cons ys rows ih =>
    rw [List.foldr_cons,ih]
    simp only [tallyStep,tallyRows,List.map_map,Function.comp_def,size_tally_cons]

def countWinners (xs : List PrizeDisk) :=
  foldCompatible tallyStep 4 xs [] (tallyRows [])

theorem count_exact (xs : List PrizeDisk) :
    countWinners xs = tallyRows (prizeChoices xs) := by
  rw [countWinners,compatible_choices,tally_fold]

theorem count_member {xs : List PrizeDisk} {k w n : Nat} :
    (k,w,n) ∈ countWinners xs ↔ k < 5 ∧ w = levelReward (prizeChoices xs) k ∧
      n = (winningRows ((prizeChoices xs).filter (fun ys => decide (ys.length = k)))).length := by
  rw [count_exact,tallyRows,List.mem_map]
  constructor
  · rintro ⟨i,hi,eq⟩
    have e : i = k := congrArg Prod.fst eq
    subst i
    exact ⟨List.mem_range.mp hi,(congrArg (fun r : Nat × PrizeTally => r.2.1) eq).symm,
      (congrArg (fun r : Nat × PrizeTally => r.2.2) eq).symm⟩
  · rintro ⟨lt,rfl,rfl⟩
    exact ⟨k,List.mem_range.mpr lt,rfl⟩

theorem count_positive_iff {xs : List PrizeDisk} {k w n : Nat}
    (mem : (k,w,n) ∈ countWinners xs) : 0 < n ↔ k ≤ maxCount xs := by
  obtain ⟨_,_,eq⟩ := count_member.mp mem
  have nonempty (l : List (List PrizeDisk)) : l ≠ [] ↔ ∃ x, x ∈ l := by
    cases l with
    | nil => simp
    | cons x xs => exact ⟨fun _ => ⟨x,by simp⟩,fun _ => by simp⟩
  rw [eq,List.length_pos_iff,nonempty]
  constructor
  · rintro ⟨ys,hy⟩
    obtain ⟨choice,len⟩ := List.mem_filter.mp (List.mem_filter.mp hy).1
    rw [← of_decide_eq_true len]
    exact longest_bound choice
  · intro le
    obtain ⟨ys,hy,sz,val⟩ := level_witness xs k le
    exact ⟨ys,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hy,decide_eq_true sz⟩,
      decide_eq_true val⟩⟩

theorem count_projection (xs : List PrizeDisk) :
    (((countWinners xs).take (maxCount xs + 1)).map
      (fun r => (r.1,r.2.1))).reverse = rewardTable xs := by
  have cap := (table_size xs).2
  rw [(table_size xs).1] at cap
  rw [count_exact,tallyRows,← List.map_take,take_initial_range cap,List.map_map]
  unfold rewardTable
  simp only [List.map_reverse,Function.comp_def]
  rfl

theorem count_corner_ties :
    countWinners (uniformCorners 0) =
      [(0,0,1),(1,0,4),(2,0,6),(3,0,4),(4,0,1)] := by decide

theorem count_equal_copies :
    let a : FractionCenter := ⟨(2,2),2,by decide⟩
    let b : FractionCenter := ⟨(5,5),5,by decide⟩
    countWinners [(a,7),(b,7),(a,5)] =
      [(0,0,1),(1,7,2),(2,0,0),(3,0,0),(4,0,0)] := by decide

def activeScore (d : Nat) (r : Nat × PrizeTally) : Nat :=
  if 0 < r.2.2 then r.2.1 + r.1*d else 0

def bestFromCounts (t : TallyTable) (d : Nat) :=
  t.foldr (fun r z => max (activeScore d r) z) 0

theorem best_from_counts (xs : List PrizeDisk) (d : Nat) :
    bestFromCounts (countWinners xs) d = bonusValue xs d := by
  have spec := max_fold_iff (activeScore d) (countWinners xs)
  apply Nat.le_antisymm
  · apply (spec _).mpr
    rintro ⟨k,w,n⟩ mem
    change (if 0 < n then w + k*d else 0) ≤ _
    split
    · rename_i pos
      obtain ⟨ys,hy,sz,val⟩ := level_witness xs k ((count_positive_iff mem).mp pos)
      obtain ⟨sub,ok⟩ := (prize_choices _ _).mp hy
      rw [(count_member.mp mem).2.1,← val,← sz]
      exact bonus_lower sub ok d
    · exact Nat.zero_le _
  · obtain ⟨ys,sub,ok,cap,eq⟩ := bonus_witness xs d
    have hy := (prize_choices _ _).mpr ⟨sub,ok⟩
    have mem : (ys.length,sizeTally (prizeChoices xs) ys.length) ∈ countWinners xs := by
      rw [count_exact,tallyRows]
      exact List.mem_map.mpr ⟨ys.length,List.mem_range.mpr (by omega),rfl⟩
    have pos := (count_positive_iff mem).mpr (longest_bound hy)
    have bound := (spec (bestFromCounts (countWinners xs) d)).mp (Nat.le_refl _) _ mem
    rw [activeScore,if_pos (by exact pos)] at bound
    rw [eq]
    exact Nat.le_trans (Nat.add_le_add_right (level_upper hy) _) bound

def winnersAt (xs : List PrizeDisk) (d : Nat) :=
  (prizeChoices xs).filter fun ys => decide (prize ys + ys.length*d = bonusValue xs d)

def contribution (d v : Nat) (r : Nat × PrizeTally) :=
  if r.2.1 + r.1*d = v then r.2.2 else 0

theorem contribution_exact (xs : List PrizeDisk) (d k : Nat) :
    contribution d (bonusValue xs d) (k,sizeTally (prizeChoices xs) k) =
    ((winnersAt xs d).filter fun ys => decide (ys.length = k)).length := by
  let rows := (prizeChoices xs).filter (fun ys => decide (ys.length = k))
  let w := prize (richest rows)
  have rearrange : (winnersAt xs d).filter (fun ys => decide (ys.length = k)) =
      rows.filter (fun ys => decide (prize ys + k*d = bonusValue xs d)) := by
    unfold winnersAt rows
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro ys _
    apply Bool.eq_iff_iff.mpr
    by_cases h : ys.length = k <;> simp [h]
  rw [rearrange]
  change (if w + k*d = bonusValue xs d then (winningRows rows).length else 0) = _
  split
  · rename_i tie
    unfold winningRows
    rw [← tie]
    simp [w]
  · rename_i miss
    symm
    rw [List.filter_eq_nil_iff.mpr (by
      intro ys mem
      obtain ⟨hy,sz⟩ := List.mem_filter.mp mem
      have len := of_decide_eq_true sz
      have below : prize ys ≤ w := (richest_spec rows).2 ys mem
      have ne : prize ys + k*d ≠ bonusValue xs d := by
        intro hit
        by_cases le : k ≤ maxCount xs
        · obtain ⟨zs,hz,lz,vz⟩ := level_witness xs k le
          obtain ⟨sub,ok⟩ := (prize_choices _ _).mp hz
          have b := bonus_lower sub ok d
          change prize zs = w at vz
          rw [lz,vz] at b
          omega
        · exact le (len ▸ (show ys.length ≤ maxCount xs from longest_bound hy))
      simp [ne])]
    rfl

theorem sum_sizes {α : Type} (rows : List (List α)) (n : Nat) :
    totalWeight (List.range n) (fun k =>
      (rows.filter fun ys => decide (ys.length = k)).length) =
    (rows.filter fun ys => decide (ys.length < n)).length := by
  induction n with
  | zero =>
    rw [List.filter_eq_nil_iff.mpr (by intro ys _; simp)]
    rfl
  | succ n ih =>
    rw [List.range_succ,weight_append,ih]
    simp only [totalWeight,List.foldr_cons,List.foldr_nil,Nat.add_zero]
    clear ih
    induction rows with
    | nil => rfl
    | cons a rows step =>
      by_cases lt : a.length < n
      · simp [List.filter,lt,show a.length ≠ n by omega,show a.length < n+1 by omega]
        omega
      · by_cases eq : a.length = n
        · simp [List.filter,eq]; omega
        · simp [List.filter,lt,eq,show ¬a.length < n+1 by omega,step]

def bonusWinners (t : TallyTable) (d : Nat) :=
  totalWeight t (contribution d (bestFromCounts t d))

theorem bonus_winners_exact (xs : List PrizeDisk) (d : Nat) :
    bonusWinners (countWinners xs) d = (winnersAt xs d).length := by
  rw [bonusWinners,best_from_counts,count_exact,tallyRows,weight_map]
  have e := sum_sizes (winnersAt xs d) 5
  have all : (winnersAt xs d).filter (fun ys => decide (ys.length < 5)) = winnersAt xs d := by
    apply List.filter_eq_self.mpr
    intro ys h
    have ok := ((prize_choices _ _).mp (List.mem_filter.mp h).1).2
    have cap := fraction_upper ok
    rw [List.length_map] at cap
    exact decide_eq_true (by omega)
  rw [all] at e
  rw [← e]
  apply weight_congr
  intro k _
  exact contribution_exact xs d k

theorem cross_size_tie :
    let t := countWinners (((⟨(2,2),1,by decide⟩,10) : PrizeDisk) :: uniformCorners 1)
    bonusWinners t 1 = 1 ∧ bonusWinners t 2 = 2 ∧ bonusWinners t 3 = 1 := by decide

theorem all_zero_tie :
    let t := countWinners (uniformCorners 0)
    bonusWinners t 0 = 16 ∧ bonusWinners t 1 = 1 := by decide

def WinningSize (xs : List PrizeDisk) (d k : Nat) : Prop :=
  ∃ ys ∈ prizeChoices xs, ys.length = k ∧ prize ys + k*d = bonusValue xs d

def SizeTie (xs : List PrizeDisk) (d : Nat) : Prop :=
  ∃ i j : Nat, i < j ∧ WinningSize xs d i ∧ WinningSize xs d j

theorem winning_size_table (xs : List PrizeDisk) (d k : Nat) :
    WinningSize xs d k ↔ ∃ w, (k,w) ∈ rewardTable xs ∧
      w + k*d = tableValue (rewardTable xs) d := by
  rw [table_value_exact]
  constructor
  · rintro ⟨ys,hy,rfl,eq⟩
    obtain ⟨w,mem,le⟩ := table_covers hy
    obtain ⟨zs,hz,sz,val⟩ := table_realized mem
    obtain ⟨sub,ok⟩ := (prize_choices _ _).mp hz
    have ub := bonus_lower sub ok d
    rw [val,sz] at ub
    exact ⟨w,mem,by omega⟩
  · rintro ⟨w,mem,eq⟩
    obtain ⟨ys,hy,sz,val⟩ := table_realized mem
    exact ⟨ys,hy,sz,by rw [val,eq]⟩

theorem winning_size_mono {xs : List PrizeDisk} {d e i j : Nat}
    (lt : d < e) (a : WinningSize xs d i) (b : WinningSize xs e j) : i ≤ j := by
  obtain ⟨ys,hy,rfl,ey⟩ := a
  obtain ⟨zs,hz,rfl,ez⟩ := b
  obtain ⟨sy,vy⟩ := (prize_choices _ _).mp hy
  obtain ⟨sz,vz⟩ := (prize_choices _ _).mp hz
  exact bonus_size_mono lt sy vy sz vz ey.symm ez.symm

theorem winning_size_cap {xs : List PrizeDisk} {d k : Nat}
    (h : WinningSize xs d k) : k ≤ 4 := by
  obtain ⟨ys,hy,rfl,_⟩ := h
  have cap := fraction_upper ((prize_choices _ _).mp hy).2
  simpa using cap

theorem tie_changes_size {xs : List PrizeDisk} {d e i j : Nat}
    (lt : i < j) (a : WinningSize xs d i) (b : WinningSize xs d j)
    (c : WinningSize xs e i) (f : WinningSize xs e j) : d = e := by
  rcases Nat.lt_trichotomy d e with h | h | h
  · exact False.elim (Nat.not_le_of_lt lt (winning_size_mono h b c))
  · exact h
  · exact False.elim (Nat.not_le_of_lt lt (winning_size_mono h f a))

theorem tie_below_threshold {xs : List PrizeDisk} {d : Nat}
    (tie : SizeTie xs d) : d < bonusThreshold xs := by
  obtain ⟨i,j,lt,⟨a,ma,rfl,ea⟩,⟨b,mb,rfl,eb⟩⟩ := tie
  apply Nat.lt_of_not_ge
  intro le
  have force := (forces_exact xs d).mpr le
  have := force a ma ea
  have := force b mb eb
  omega

theorem positive_winning_size {xs : List PrizeDisk} {d k : Nat}
    (pos : 0 < prize (prizeRepair xs)) (win : WinningSize xs d k) : 1 ≤ k := by
  have h := (bonus_increment xs 0 d).1
  rw [bonus_zero,Nat.zero_add] at h
  obtain ⟨ys,_,rfl,eq⟩ := win
  cases ys with
  | nil =>
    change 0 + 0*d = _ at eq
    omega
  | cons => simp

theorem tie_length_bound (xs : List PrizeDisk) (ds : List Nat) (m : Nat)
    (ordered : ds.Pairwise (· < ·)) (ties : ∀ d ∈ ds, SizeTie xs d)
    (floorSize : ∀ d ∈ ds, ∀ k, WinningSize xs d k → m ≤ k) :
    ds.length + m ≤ max 4 m := by
  induction ds generalizing m with
  | nil => simp; omega
  | cons d ds ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ordered
    obtain ⟨i,j,lt,a,b⟩ := ties d (by simp)
    have low := floorSize d (by simp) i a
    have cap := winning_size_cap b
    have tail := ih j rest (fun e he => ties e (List.mem_cons_of_mem _ he))
      (fun e he _ win => winning_size_mono (before e he) b win)
    rw [List.length_cons]
    omega

theorem at_most_three_ties (xs : List PrizeDisk) (ds : List Nat)
    (ordered : ds.Pairwise (· < ·)) (ties : ∀ d ∈ ds, SizeTie xs d) : ds.length ≤ 3 := by
  by_cases pos : 0 < prize (prizeRepair xs)
  · have := tie_length_bound xs ds 1 ordered ties (fun _ _ _ => positive_winning_size pos)
    omega
  · have onlyZero : ∀ d ∈ ds, d = 0 := by
      intro d hd
      have := tie_below_threshold (ties d hd)
      have := threshold_upper xs
      omega
    match ds with
    | [] => decide
    | [_] => simp
    | d::e::rest =>
      have lt := (List.pairwise_cons.mp ordered).1 e (by simp)
      have := onlyZero d (by simp)
      have := onlyZero e (by simp)
      omega

def threeBreaks : List PrizeDisk :=
  (⟨(2,2),1,by decide⟩,6) :: (⟨(2,1),1,by decide⟩,3) ::
  (⟨(2,3),1,by decide⟩,2) :: uniformCorners 0

set_option maxRecDepth 8192 in
theorem three_break_rows :
    rewardTable threeBreaks = [(4,0),(3,3),(2,5),(1,6),(0,0)] := by
  rw [← pruned_table_exact]
  decide

theorem three_ties_attained :
    [1,2,3].Pairwise (· < ·) ∧ ∀ d ∈ [1,2,3], SizeTie threeBreaks d := by
  refine ⟨by decide,?_⟩
  intro d hd
  simp at hd
  rcases hd with rfl | rfl | rfl
  · refine ⟨1,2,by decide,?_,?_⟩
    · rw [winning_size_table,three_break_rows]; exact ⟨6,by decide⟩
    · rw [winning_size_table,three_break_rows]; exact ⟨5,by decide⟩
  · refine ⟨2,3,by decide,?_,?_⟩
    · rw [winning_size_table,three_break_rows]; exact ⟨5,by decide⟩
    · rw [winning_size_table,three_break_rows]; exact ⟨3,by decide⟩
  · refine ⟨3,4,by decide,?_,?_⟩
    · rw [winning_size_table,three_break_rows]; exact ⟨3,by decide⟩
    · rw [winning_size_table,three_break_rows]; exact ⟨0,by decide⟩

def scorePairs (xs : List PrizeDisk) : RewardTable :=
  (prizeChoices xs).map fun ys => (ys.length,prize ys)

theorem score_pairs_fold (xs : List PrizeDisk) :
    scorePairs xs = foldCompatible (fun ys rows => (ys.length,prize ys)::rows) 4 xs [] [] := by
  rw [compatible_choices,scorePairs]
  generalize prizeChoices xs = rows
  induction rows with
  | nil => rfl
  | cons a rows ih => rw [List.map_cons,List.foldr_cons,ih]

theorem score_wins {xs : List PrizeDisk} {k w d : Nat}
    (mem : (k,w) ∈ scorePairs xs)
    (bound : ∀ r ∈ scorePairs xs, r.2 + r.1*d ≤ w + k*d) :
    WinningSize xs d k := by
  obtain ⟨ys,hy,e⟩ := List.mem_map.mp mem
  change (ys.length,prize ys) = (k,w) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨ys,hy,rfl,Nat.le_antisymm ?_ ?_⟩
  · obtain ⟨sub,ok⟩ := (prize_choices _ _).mp hy
    exact bonus_lower sub ok d
  · obtain ⟨zs,sub,ok,_,eq⟩ := bonus_witness xs d
    rw [eq]
    exact bound (zs.length,prize zs) (List.mem_map.mpr
      ⟨zs,(prize_choices _ _).mpr ⟨sub,ok⟩,rfl⟩)

def prescribedDisks (a b c : Nat) : List PrizeDisk :=
  (⟨(2,2),1,by decide⟩,a+b+c) :: (⟨(2,1),1,by decide⟩,c) ::
  (⟨(2,3),1,by decide⟩,b) :: uniformCorners 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem prescribed_scores (a b c : Nat) :
    scorePairs (prescribedDisks a b c) =
      [(0,0),(1,0),(1,0),(2,0),(1,0),(2,0),(2,0),(3,0),
       (1,0),(2,0),(2,0),(3,0),(2,0),(3,0),(3,0),(4,0),
       (1,b),(2,b),(2,b),(3,b),(1,c),(2,c),(2,c),(3,c),(2,c+b),(1,a+b+c)] := by
  rw [score_pairs_fold]
  rfl

theorem prescribed_bound {a b c d t : Nat} (bc : b ≤ c)
    (one : a+b+c+d ≤ t) (two : c+b+2*d ≤ t)
    (three : c+3*d ≤ t) (four : 4*d ≤ t) :
    ∀ r ∈ scorePairs (prescribedDisks a b c), r.2 + r.1*d ≤ t := by
  rw [prescribed_scores]
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals omega

theorem prescribed_winners {a b c : Nat} (ab : a < b) (bc : b < c) :
    let xs := prescribedDisks a b c
    (WinningSize xs a 1 ∧ WinningSize xs a 2) ∧
    (WinningSize xs b 2 ∧ WinningSize xs b 3) ∧
    (WinningSize xs c 3 ∧ WinningSize xs c 4) := by
  have one : (1,a+b+c) ∈ scorePairs (prescribedDisks a b c) := by
    rw [prescribed_scores]; simp
  have two : (2,c+b) ∈ scorePairs (prescribedDisks a b c) := by
    rw [prescribed_scores]; simp
  have three : (3,c) ∈ scorePairs (prescribedDisks a b c) := by
    rw [prescribed_scores]; simp
  have four : (4,0) ∈ scorePairs (prescribedDisks a b c) := by
    rw [prescribed_scores]; simp
  refine ⟨⟨score_wins one ?_,score_wins two ?_⟩,
    ⟨score_wins two ?_,score_wins three ?_⟩,score_wins three ?_,score_wins four ?_⟩
  all_goals apply prescribed_bound (Nat.le_of_lt bc) <;> omega

theorem prescribed_ties {a b c : Nat} (pa : 0 < a) (ab : a < b) (bc : b < c) (d : Nat) :
    SizeTie (prescribedDisks a b c) d ↔ d = a ∨ d = b ∨ d = c := by
  obtain ⟨⟨a1,a2⟩,⟨b2,b3⟩,c3,c4⟩ := prescribed_winners ab bc
  constructor
  · rintro ⟨i,j,lt,wi,wj⟩
    have cap := winning_size_cap wj
    have pos : 0 < prize (prizeRepair (prescribedDisks a b c)) := by
      have sub : [(⟨(2,2),1,by decide⟩,a+b+c)].Sublist (prescribedDisks a b c) :=
        List.singleton_sublist.mpr (by simp [prescribedDisks])
      have ok : prizeValid [(⟨(2,2),1,by decide⟩,a+b+c)] := by
        change fractionValid [⟨(2,2),1,by decide⟩]
        rw [← fraction_check_iff]
        decide
      have h := prize_optimal sub ok
      change a+b+c+0 ≤ _ at h
      omega
    have floorI := positive_winning_size pos wi
    by_cases da : d < a
    · have := winning_size_mono da wj a1
      omega
    by_cases cd : c < d
    · have := winning_size_mono cd c4 wi
      omega
    by_cases db : d < b
    · have up := winning_size_mono db wj b2
      by_cases ad : a < d
      · have := winning_size_mono ad a2 wi
        omega
      · omega
    by_cases bd : b < d
    · have low := winning_size_mono bd b3 wi
      by_cases dc : d < c
      · have := winning_size_mono dc wj c3
        omega
      · omega
    · omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1,2,by decide,a1,a2⟩
    · exact ⟨2,3,by decide,b2,b3⟩
    · exact ⟨3,4,by decide,c3,c4⟩

def BestAt (xs ys : List PrizeDisk) (d : Nat) : Prop :=
  ys ∈ prizeChoices xs ∧ prize ys + ys.length*d = bonusValue xs d

theorem prize_subset_le {a b : List PrizeDisk} (nd : a.Nodup) (sub : a ⊆ b) :
    prize a ≤ prize b := by
  obtain ⟨zs,hz,perm⟩ := subset_reorder nd sub
  rw [← prize_move perm]
  clear perm sub nd
  induction hz with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [prize_cons]; omega
  | cons₂ x _ ih => rw [prize_cons,prize_cons]; omega

theorem best_escapes {xs a b : List PrizeDisk} {d : Nat} (pos : 0 < d)
    (best : BestAt xs a d) (mem : b ∈ prizeChoices xs) (lt : a.length < b.length) :
    ∃ p ∈ a, p ∉ b := by
  apply Classical.byContradiction
  intro no
  have sub : a ⊆ b := by
    intro x hx
    by_cases h : x ∈ b
    · exact h
    · exact False.elim (no ⟨x,hx,h⟩)
  have le := prize_subset_le (prize_nodup ((prize_choices _ _).mp best.1).2) sub
  obtain ⟨sb,vb⟩ := (prize_choices _ _).mp mem
  have bound := bonus_lower sb vb d
  have gain := Nat.mul_lt_mul_of_pos_right lt pos
  have eq := best.2
  omega

theorem pair_from_selection {xs : List PrizeDisk} {a b : PrizeDisk}
    (ok : prizeValid xs) (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) :
    fractionSep a.1 b.1 := by
  have sub : [a,b] ⊆ xs := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨zs,s,e⟩ := subset_reorder (by simp [ne]) sub
  have validPair := prize_reorder e (fraction_sublist ok (s.map Prod.fst))
  exact ((valid_cons_fraction _ _).mp validPair).2.1 b.1 (by simp)

theorem winning_pair_blocked {xs pair : List PrizeDisk} {p q y : PrizeDisk} {d : Nat}
    (pos : 0 < d) (best : BestAt xs pair d) (perm : pair.Perm [p,q])
    (hy : y ∈ xs) (py : fractionSep p.1 y.1) (qy : fractionSep q.1 y.1)
    (insideY : inside (4*y.1.den) y.1.den y.1.num = true) : False := by
  obtain ⟨sub,ok⟩ := (prize_choices _ _).mp best.1
  have pairOk := prize_reorder perm ok
  have triple : prizeValid [p,q,y] := by
    obtain ⟨hp,sep,rest⟩ := (valid_cons_fraction _ _).mp pairOk
    have pq := sep q.1 (by simp)
    have hq := ((valid_cons_fraction _ _).mp rest).1
    change fractionValid [p.1,q.1,y.1]
    simp [fractionValid,hp,hq,insideY,pq,py,qy]
  have both : [p,q] ⊆ xs := fun _ h => sub.subset (perm.mem_iff.mpr h)
  have all : [p,q,y] ⊆ xs := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl | rfl
    · exact both (by simp)
    · exact both (by simp)
    · exact hy
  obtain ⟨zs,sz,ez⟩ := subset_reorder (prize_nodup triple) all
  have mem := (prize_choices _ _).mpr ⟨sz,prize_reorder ez.symm triple⟩
  have lt : pair.length < zs.length := by simp [perm.length_eq,ez.length_eq]
  obtain ⟨x,hx,out⟩ := best_escapes pos best mem lt
  exact out (ez.mem_iff.mpr (by
    have h := perm.mem_iff.mp hx
    simp at h ⊢
    rcases h with h | h <;> simp [h]))

theorem seven_needed {xs pair tri quad : List PrizeDisk} {a : PrizeDisk} {d e f : Nat}
    (pd : 0 < d) (pe : 0 < e) (pf : 0 < f)
    (one : BestAt xs [a] d) (two : BestAt xs pair e)
    (three : BestAt xs tri f) (four : quad ∈ prizeChoices xs)
    (l2 : pair.length = 2) (l3 : tri.length = 3) (l4 : quad.length = 4) :
    7 ≤ xs.length := by
  have out (ys : List PrizeDisk) (h : ys ∈ prizeChoices xs) (l : 1 < ys.length) : a ∉ ys := by
    obtain ⟨x,hx,ne⟩ := best_escapes pd one h l
    exact List.mem_singleton.mp hx ▸ ne
  have a2 := out pair two.1 (by omega)
  have a3 := out tri three.1 (by omega)
  have a4 := out quad four (by omega)
  obtain ⟨p,hp,p4⟩ := best_escapes pe two four (by omega)
  obtain ⟨s2,v2⟩ := (prize_choices _ _).mp two.1
  obtain ⟨s3,v3⟩ := (prize_choices _ _).mp three.1
  obtain ⟨s4,v4⟩ := (prize_choices _ _).mp four
  have ax : a ∈ xs := ((prize_choices _ _).mp one.1).1.subset (by simp)
  have key : (a::p::quad).Nodup := by
    have ne : a ≠ p := fun eq => a2 (eq ▸ hp)
    simp [ne,a4,p4,prize_nodup v4]
  have sub : (a::p::quad) ⊆ xs := by
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact ax
    rcases List.mem_cons.mp h with rfl | h
    · exact s2.subset hp
    · exact s4.subset h
  rcases capacity_cases key xs sub with lt | perm
  · simp only [List.length_cons] at lt
    omega
  have splitMem (x : PrizeDisk) (hx : x ∈ xs) (ne : x ≠ a) : x = p ∨ x ∈ quad := by
    exact List.mem_cons.mp ((List.mem_cons.mp (perm.mem_iff.mpr hx)).resolve_left ne)
  obtain ⟨z,hz,no⟩ := best_escapes pf three four (by omega)
  have zp := (splitMem z (s3.subset hz) (fun h => a3 (h ▸ hz))).resolve_right no
  subst z
  obtain ⟨tail,moved,_⟩ := expose_member hp
  have len := moved.length_eq
  match tail with
  | [] => simp [l2] at len
  | q::r::rs => simp [l2] at len
  | [q] =>
    have hq : q ∈ pair := moved.mem_iff.mpr (by simp)
    have pq : p ≠ q := by
      have nd := prize_nodup (prize_reorder moved v2)
      simpa using nd
    have q4 := (splitMem q (s2.subset hq) (fun h => a2 (h ▸ hq))).resolve_left (Ne.symm pq)
    have extra : ∃ y ∈ tri, y ∉ pair := by
      apply Classical.byContradiction
      intro none
      have st : tri ⊆ pair := fun x hx => Classical.byContradiction (fun h => none ⟨x,hx,h⟩)
      obtain ⟨us,su,pu⟩ := subset_reorder (prize_nodup v3) st
      have := su.length_le
      rw [pu.length_eq] at this
      omega
    obtain ⟨y,hy,np⟩ := extra
    have yp : y ≠ p := fun h => np (h ▸ hp)
    have yq : y ≠ q := fun h => np (h ▸ hq)
    have y4 := (splitMem y (s3.subset hy) (fun h => a3 (h ▸ hy))).resolve_left yp
    exact False.elim (winning_pair_blocked pe two moved (s3.subset hy)
      (pair_from_selection v3 hz hy (Ne.symm yp))
      (pair_from_selection v4 q4 y4 (Ne.symm yq))
      (v3.1 _ (List.mem_map_of_mem hy)))

theorem three_ties_minimum {xs : List PrizeDisk} {d e f : Nat}
    (pd : 0 < d) (de : d < e) (ef : e < f)
    (td : SizeTie xs d) (te : SizeTie xs e) (tf : SizeTie xs f) : 7 ≤ xs.length := by
  have pos : 0 < prize (prizeRepair xs) := by
    have := tie_below_threshold tf
    have := threshold_upper xs
    omega
  obtain ⟨i,j,ij,a,b⟩ := td
  obtain ⟨k,l,kl,c,g⟩ := te
  obtain ⟨m,n,mn,h,z⟩ := tf
  have := positive_winning_size pos a
  have := winning_size_mono de b c
  have := winning_size_mono ef g h
  have := winning_size_cap z
  obtain ⟨one,o,lo,eo⟩ := a
  obtain ⟨two,t,lt,et⟩ := b
  obtain ⟨three,r,lr,er⟩ := g
  obtain ⟨four,s,ls,_⟩ := z
  have len : one.length = 1 := by omega
  match one with
  | [] => simp at len
  | _::_::_ => simp at len
  | [p] =>
    rw [← lo] at eo
    rw [← lt] at et
    rw [← lr] at er
    exact seven_needed pd pd (by omega : 0 < e) (a := p) (pair := two) (tri := three)
      ⟨o,eo⟩ ⟨t,et⟩ ⟨r,er⟩ s (by omega) (by omega) (by omega)

def usableDisks (xs : List PrizeDisk) := xs.filter (fun a => inSquare a.1)

def representatives (xs : List PrizeDisk) := topRecords (usableDisks xs)

theorem representatives_sublist (xs : List PrizeDisk) :
    (representatives xs).Sublist xs :=
  (top_sublist _).trans List.filter_sublist

theorem representatives_distinct (xs : List PrizeDisk) :
    ((representatives xs).map diskKey).Nodup := top_unique _

theorem representative_locations (xs : List PrizeDisk) (p : FractionCenter) :
    reduceCenter p ∈ (representatives xs).map diskKey ↔
      ∃ a ∈ xs, inSquare a.1 = true ∧ SameLocation a.1 p := by
  constructor
  · intro mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    obtain ⟨h,ok⟩ := List.mem_filter.mp ((top_sublist (usableDisks xs)).subset ha)
    exact ⟨a,h,ok,(reduced_key_iff _ _).mp eq⟩
  · rintro ⟨a,ha,ok,loc⟩
    obtain ⟨b,hb,eq,_⟩ := top_cover (usableDisks xs) a (List.mem_filter.mpr ⟨ha,ok⟩)
    exact List.mem_map.mpr ⟨b,hb,eq.trans ((reduced_key_iff _ _).mpr loc)⟩

def MatchesChoices (xs ys : List PrizeDisk) : Prop :=
  ∀ a ∈ prizeChoices xs, ∃ b ∈ prizeChoices ys, b.length = a.length ∧ prize a ≤ prize b

theorem choices_from_sublist {xs ys : List PrizeDisk} (sub : xs.Sublist ys) :
    MatchesChoices xs ys := by
  intro a ha
  obtain ⟨s,v⟩ := (prize_choices _ _).mp ha
  exact ⟨a,(prize_choices _ _).mpr ⟨s.trans sub,v⟩,rfl,Nat.le_refl _⟩

theorem representatives_match (xs : List PrizeDisk) :
    MatchesChoices xs (representatives xs) := by
  intro a ha
  obtain ⟨sub,ok⟩ := (prize_choices _ _).mp ha
  have cov : RewardCover a (representatives xs) := by
    intro x hx
    have insideX := ok.1 x.1 (List.mem_map_of_mem hx)
    exact top_cover (usableDisks xs) x (List.mem_filter.mpr ⟨sub.subset hx,insideX⟩)
  obtain ⟨b,subset,keys,le⟩ := reward_lift cov
  have vb := (prize_keys b).mp (by rw [keys]; exact (prize_keys a).mpr ok)
  obtain ⟨c,sc,perm⟩ := subset_reorder (prize_nodup vb) subset
  have len := congrArg List.length keys
  rw [List.length_map,List.length_map] at len
  exact ⟨c,(prize_choices _ _).mpr ⟨sc,prize_reorder perm.symm vb⟩,
    perm.length_eq.trans len,by rw [prize_move perm]; exact le⟩

theorem matched_bonus_le {xs ys : List PrizeDisk} (h : MatchesChoices xs ys) (d : Nat) :
    bonusValue xs d ≤ bonusValue ys d := by
  obtain ⟨a,sub,ok,_,eq⟩ := bonus_witness xs d
  obtain ⟨b,hb,len,le⟩ := h a ((prize_choices _ _).mpr ⟨sub,ok⟩)
  obtain ⟨sb,vb⟩ := (prize_choices _ _).mp hb
  have bound := bonus_lower sb vb d
  rw [len] at bound
  omega

theorem matched_winner {xs ys : List PrizeDisk} (h : MatchesChoices xs ys)
    (g : MatchesChoices ys xs) {d k : Nat} (win : WinningSize xs d k) :
    WinningSize ys d k := by
  obtain ⟨a,ha,rfl,eq⟩ := win
  obtain ⟨b,hb,len,le⟩ := h a ha
  have upper := matched_bonus_le g d
  obtain ⟨sub,ok⟩ := (prize_choices _ _).mp hb
  have lower := bonus_lower sub ok d
  rw [len] at lower
  exact ⟨b,hb,len,by omega⟩

theorem matched_size_tie {xs ys : List PrizeDisk} (h : MatchesChoices xs ys)
    (g : MatchesChoices ys xs) (d : Nat) : SizeTie xs d ↔ SizeTie ys d := by
  constructor
  · rintro ⟨i,j,lt,a,b⟩
    exact ⟨i,j,lt,matched_winner h g a,matched_winner h g b⟩
  · rintro ⟨i,j,lt,a,b⟩
    exact ⟨i,j,lt,matched_winner g h a,matched_winner g h b⟩

theorem representative_ties (xs : List PrizeDisk) (d : Nat) :
    SizeTie xs d ↔ SizeTie (representatives xs) d :=
  matched_size_tie (representatives_match xs)
    (choices_from_sublist (representatives_sublist xs)) d

theorem seven_locations {xs : List PrizeDisk} {d e f : Nat}
    (pd : 0 < d) (de : d < e) (ef : e < f)
    (td : SizeTie xs d) (te : SizeTie xs e) (tf : SizeTie xs f) :
    7 ≤ ((representatives xs).map diskKey).length := by
  rw [List.length_map]
  exact three_ties_minimum pd de ef ((representative_ties xs d).mp td)
    ((representative_ties xs e).mp te) ((representative_ties xs f).mp tf)

theorem seven_locations_sharp {a b c : Nat} (pa : 0 < a) (ab : a < b) (bc : b < c) :
    let xs := prescribedDisks a b c
    ((representatives xs).map diskKey).length = 7 ∧
      ∀ d, SizeTie xs d ↔ d = a ∨ d = b ∨ d = c := by
  have ties := prescribed_ties pa ab bc
  have lo := seven_locations pa ab bc ((ties a).mpr (by simp))
    ((ties b).mpr (by simp)) ((ties c).mpr (by simp))
  have hi := (representatives_sublist (prescribedDisks a b c)).length_le
  have len : (prescribedDisks a b c).length = 7 := rfl
  refine ⟨Nat.le_antisymm ?_ lo,ties⟩
  rw [List.length_map]
  exact Nat.le_trans hi (Nat.le_of_eq len)

theorem duplicate_tally_change :
    let xs : List PrizeDisk := [(⟨(2,2),2,by decide⟩,7),(⟨(5,5),5,by decide⟩,7)]
    bonusWinners (countWinners xs) 0 = 2 ∧
      bonusWinners (countWinners (representatives xs)) 0 = 1 := by decide

abbrev DiskBlock := PrizeDisk × Nat

def expandBlocks (bs : List DiskBlock) :=
  bs.flatMap (fun b => List.replicate b.2 b.1)

def blockSupport (bs : List DiskBlock) :=
  (bs.filter (fun b => decide (0 < b.2))).map Prod.fst

theorem support_exact (a : PrizeDisk) (bs : List DiskBlock) :
    a ∈ blockSupport bs ↔ a ∈ expandBlocks bs := by
  induction bs with
  | nil => simp [blockSupport,expandBlocks]
  | cons b bs ih =>
    unfold blockSupport expandBlocks at *
    cases b with
    | mk x n =>
      cases n with
      | zero => simp [ih]
      | succ n => simp [List.mem_replicate,ih]

theorem support_value (bs : List DiskBlock) (d : Nat) :
    bonusValue (blockSupport bs) d = bonusValue (expandBlocks bs) d := by
  have monotone (xs ys : List PrizeDisk) (sub : xs ⊆ ys) :
      bonusValue xs d ≤ bonusValue ys d := by
    apply reward_monotone
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ⟨bonus d x,List.mem_map_of_mem (sub hx),rfl,Nat.le_refl _⟩
  exact Nat.le_antisymm (monotone _ _ (fun a h => (support_exact a bs).mp h))
    (monotone _ _ (fun a h => (support_exact a bs).mpr h))

def selectionSum (w : List PrizeDisk → Nat) (k : Nat) (xs pre : List PrizeDisk) :=
  foldCompatible (fun ys n => w ys + n) k xs pre 0

theorem sum_offset (w : List PrizeDisk → Nat) (k : Nat) (xs pre : List PrizeDisk) (n : Nat) :
    foldCompatible (fun ys m => w ys + m) k xs pre n = selectionSum w k xs pre + n := by
  unfold selectionSum
  induction xs generalizing k pre n with
  | nil => cases k <;> simp [foldCompatible]
  | cons x xs ih =>
    cases k with
    | zero => simp [foldCompatible]
    | succ k =>
      rw [foldCompatible,foldCompatible]
      split
      · rw [ih (k+1),ih (k+1) pre (foldCompatible _ k xs (pre ++ [x]) 0),
          ih k _ n,Nat.add_assoc]
      · exact ih _ _ _

theorem sum_cons_step (w : List PrizeDisk → Nat) (k : Nat) (x : PrizeDisk)
    (xs pre : List PrizeDisk) :
    selectionSum w (k+1) (x::xs) pre = selectionSum w (k+1) xs pre +
      (if canExtend pre x then selectionSum w k xs (pre ++ [x]) else 0) := by
  unfold selectionSum
  rw [foldCompatible]
  split
  · exact sum_offset _ _ _ _ _
  · simp

theorem reject_copy (pre : List PrizeDisk) (x : PrizeDisk) (ok : prizeValid (pre ++ [x])) :
    canExtend (pre ++ [x]) x = false := by
  cases h : canExtend (pre ++ [x]) x with
  | false => rfl
  | true =>
    have invalid := duplicate_prefix_bad (pre.map Prod.fst) x.1
    have valid := (extend_iff ok x).mp h
    unfold prizeValid at valid
    exact False.elim (invalid (by simpa only [List.map_append,List.map_cons,List.map_nil] using valid))

theorem skip_copies (w : List PrizeDisk → Nat) (k n : Nat) (x : PrizeDisk)
    (xs pre : List PrizeDisk) (blocked : canExtend pre x = false) :
    selectionSum w k (List.replicate n x ++ xs) pre = selectionSum w k xs pre := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp [selectionSum,foldCompatible]
    | succ k =>
      rw [List.replicate_succ,List.cons_append,sum_cons_step,ih]
      simp [blocked]

theorem sum_block_step (w : List PrizeDisk → Nat) (k n : Nat) (x : PrizeDisk)
    (xs pre : List PrizeDisk) (ok : prizeValid pre) :
    selectionSum w (k+1) (List.replicate n x ++ xs) pre =
      selectionSum w (k+1) xs pre +
        (if canExtend pre x then n * selectionSum w k xs (pre ++ [x]) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,sum_cons_step,ih]
    cases h : canExtend pre x with
    | false => simp
    | true =>
      have blocked := reject_copy pre x ((extend_iff ok x).mp h)
      simp [skip_copies w k n x xs _ blocked,Nat.succ_mul,Nat.add_assoc]

def blockSum (w : List PrizeDisk → Nat) : Nat → List DiskBlock → List PrizeDisk → Nat
  | 0, _, pre => w pre
  | _+1, [], pre => w pre
  | k+1, b::bs, pre =>
    blockSum w (k+1) bs pre +
      if b.2 = 0 then 0 else if canExtend pre b.1 then
        b.2 * blockSum w k bs (pre ++ [b.1]) else 0

theorem block_sum_exact (w : List PrizeDisk → Nat) (k : Nat) (bs : List DiskBlock)
    (pre : List PrizeDisk) (ok : prizeValid pre) :
    blockSum w k bs pre = selectionSum w k (expandBlocks bs) pre := by
  induction bs generalizing k pre with
  | nil => cases k <;> simp [selectionSum,blockSum,expandBlocks,foldCompatible]
  | cons b bs ih =>
    cases k with
    | zero => simp [selectionSum,blockSum,foldCompatible]
    | succ k =>
      change _ = selectionSum w (k+1) (List.replicate b.2 b.1 ++ expandBlocks bs) pre
      rw [blockSum,sum_block_step _ _ _ _ _ _ ok,ih _ _ ok]
      cases h : canExtend pre b.1 with
      | false => simp
      | true =>
        rw [ih _ _ ((extend_iff ok b.1).mp h)]
        by_cases z : b.2 = 0 <;> simp [z]

theorem block_weight (w : List PrizeDisk → Nat) (bs : List DiskBlock) :
    blockSum w 4 bs [] = totalWeight (prizeChoices (expandBlocks bs)) w := by
  rw [block_sum_exact _ _ _ _ (by simp [prizeValid,fractionValid]),selectionSum,
    compatible_choices]
  rfl

def blockWinners (bs : List DiskBlock) (d : Nat) :=
  let v := bonusValue (blockSupport bs) d
  blockSum (fun ys => if prize ys + ys.length*d = v then 1 else 0) 4 bs []

theorem block_winners_exact (bs : List DiskBlock) (d : Nat) :
    blockWinners bs d = (winnersAt (expandBlocks bs) d).length := by
  simp only [blockWinners,support_value,block_weight,winnersAt]
  generalize bonusValue (expandBlocks bs) d = v
  generalize prizeChoices (expandBlocks bs) = rows
  induction rows with
  | nil => rfl
  | cons ys rows ih =>
    unfold totalWeight at *
    by_cases h : prize ys + ys.length*d = v <;> simp [List.filter,h,ih] <;> omega

theorem million_copies :
    let a : PrizeDisk := (⟨(1,1),1,by decide⟩,3)
    let b : PrizeDisk := (⟨(3,3),1,by decide⟩,5)
    blockWinners [(a,1000000),(b,1000000)] 0 = 1000000000000 := by decide

def pushRun (x : PrizeDisk) (n : Nat) (bs : List DiskBlock) : List DiskBlock :=
  if n = 0 then bs else
    match bs with
    | [] => [(x,n)]
    | (y,m)::tail =>
      if x = y then (x,n+m)::tail else (x,n)::(y,m)::tail

def compactRuns : List DiskBlock → List DiskBlock
  | [] => []
  | (x,n)::bs => pushRun x n (compactRuns bs)

theorem run_append {α : Type} (x : α) (n m : Nat) :
    List.replicate (n+m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.succ_add,List.replicate_succ,List.cons_append,ih]

theorem pushRun_expand (x : PrizeDisk) (n : Nat) (bs : List DiskBlock) :
    expandBlocks (pushRun x n bs) = List.replicate n x ++ expandBlocks bs := by
  by_cases z : n = 0
  · simp [pushRun,z]
  cases bs with
  | nil => simp [pushRun,z,expandBlocks]
  | cons b bs =>
    obtain ⟨y,m⟩ := b
    by_cases h : x = y
    · subst y
      rw [show pushRun x n ((x,m)::bs) = (x,n+m)::bs by simp [pushRun,z]]
      change List.replicate (n+m) x ++ expandBlocks bs =
        List.replicate n x ++ (List.replicate m x ++ expandBlocks bs)
      rw [run_append x n m,List.append_assoc]
    · simp [pushRun,z,h,expandBlocks]

theorem compact_expand (bs : List DiskBlock) :
    expandBlocks (compactRuns bs) = expandBlocks bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨x,n⟩ := b
    rw [compactRuns,pushRun_expand,ih]
    simp [expandBlocks]

theorem pushRun_add (x : PrizeDisk) (n m : Nat) (bs : List DiskBlock) :
    pushRun x n (pushRun x m bs) = pushRun x (n+m) bs := by
  by_cases a : n = 0
  · simp [pushRun,a]
  by_cases b : m = 0
  · simp [pushRun,b]
  have c : n+m ≠ 0 := by omega
  cases bs with
  | nil => simp [pushRun,a,b,c]
  | cons p ps =>
    obtain ⟨y,k⟩ := p
    by_cases h : x = y <;> simp [pushRun,a,b,c,h,Nat.add_assoc]

def encodeRuns (xs : List PrizeDisk) :=
  xs.foldr (fun x bs => pushRun x 1 bs) []

theorem encode_prefix (x : PrizeDisk) (n : Nat) (xs : List PrizeDisk) :
    encodeRuns (List.replicate n x ++ xs) = pushRun x n (encodeRuns xs) := by
  induction n with
  | zero => simp [pushRun]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change pushRun x 1 (encodeRuns (List.replicate n x ++ xs)) = _
    rw [ih,pushRun_add,Nat.add_comm 1]

theorem encode_expansion (bs : List DiskBlock) :
    encodeRuns (expandBlocks bs) = compactRuns bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨x,n⟩ := b
    change encodeRuns (List.replicate n x ++ expandBlocks bs) = _
    rw [encode_prefix,ih,compactRuns]

theorem compact_canonical (as_ bs : List DiskBlock) :
    compactRuns as_ = compactRuns bs ↔ expandBlocks as_ = expandBlocks bs := by
  constructor
  · intro h
    simpa only [compact_expand] using congrArg expandBlocks h
  · intro h
    rw [← encode_expansion,← encode_expansion,h]

theorem compact_idempotent (bs : List DiskBlock) :
    compactRuns (compactRuns bs) = compactRuns bs :=
  (compact_canonical _ _).mpr (compact_expand bs)

theorem compact_length (bs : List DiskBlock) :
    (compactRuns bs).length ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    obtain ⟨x,n⟩ := b
    rw [compactRuns,List.length_cons]
    generalize compactRuns bs = cs at *
    cases cs with
    | nil => simp [pushRun]; split <;> simp
    | cons p ps =>
      obtain ⟨y,k⟩ := p
      simp only [List.length_cons] at ih
      unfold pushRun
      split <;> simp only [List.length_cons]
      · omega
      · split <;> simp only [List.length_cons] <;> omega

theorem compact_winners (bs : List DiskBlock) (d : Nat) :
    blockWinners (compactRuns bs) d = blockWinners bs d := by
  rw [block_winners_exact,compact_expand,block_winners_exact]

abbrev Runs := List DiskBlock

def feedRuns (xs acc : Runs) : Runs :=
  xs.foldr (fun b tail => pushRun b.1 b.2 tail) acc

theorem feed_compact (xs ys : Runs) :
    feedRuns xs (compactRuns ys) = compactRuns (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨x,n⟩ := b
    change pushRun x n (feedRuns xs (compactRuns ys)) = _
    rw [ih,List.cons_append,compactRuns]

theorem expand_append (xs ys : Runs) :
    expandBlocks (xs ++ ys) = expandBlocks xs ++ expandBlocks ys := by
  simp [expandBlocks]

theorem replace_segments (xs ys : Runs) :
    compactRuns (compactRuns xs ++ compactRuns ys) = compactRuns (xs ++ ys) := by
  apply (compact_canonical _ _).mpr
  rw [expand_append,expand_append,compact_expand,compact_expand]

structure Segment where
  blocks : Runs
  normal : compactRuns blocks = blocks

def segment (xs : Runs) : Segment :=
  ⟨compactRuns xs, compact_idempotent xs⟩

theorem segment_ext {a b : Segment} (h : a.blocks = b.blocks) : a = b := by
  cases a
  cases b
  simp_all

theorem feed_normal (a b : Segment) :
    feedRuns a.blocks b.blocks = compactRuns (a.blocks ++ b.blocks) := by
  exact (congrArg (feedRuns a.blocks) b.normal.symm).trans (feed_compact _ _)

def stitch (a b : Segment) : Segment :=
  ⟨feedRuns a.blocks b.blocks, by rw [feed_normal,compact_idempotent]⟩

theorem stitch_segments (xs ys : Runs) :
    stitch (segment xs) (segment ys) = segment (xs ++ ys) := by
  apply segment_ext
  change feedRuns (segment xs).blocks (segment ys).blocks = _
  rw [feed_normal]
  exact replace_segments xs ys

def decodeSegment (a : Segment) := expandBlocks a.blocks

theorem decode_segment (xs : Runs) :
    decodeSegment (segment xs) = expandBlocks xs := compact_expand xs

theorem decode_injective {a b : Segment} (h : decodeSegment a = decodeSegment b) :
    a = b := by
  apply segment_ext
  exact a.normal.symm.trans (((compact_canonical _ _).mpr h).trans b.normal)

theorem decode_stitch (a b : Segment) :
    decodeSegment (stitch a b) = decodeSegment a ++ decodeSegment b := by
  change expandBlocks (feedRuns a.blocks b.blocks) = _
  rw [feed_normal,compact_expand,expand_append]
  rfl

theorem stitch_assoc (a b c : Segment) :
    stitch (stitch a b) c = stitch a (stitch b c) := by
  apply decode_injective
  simp only [decode_stitch,List.append_assoc]

theorem stitch_empty (a : Segment) :
    stitch (segment []) a = a ∧ stitch a (segment []) = a := by
  constructor <;> apply decode_injective <;> simp [decode_stitch,decode_segment,expandBlocks]

theorem stitch_cancel_left (a b c : Segment) (h : stitch a b = stitch a c) :
    b = c := by
  apply decode_injective
  have e := congrArg decodeSegment h
  rw [decode_stitch,decode_stitch] at e
  exact List.append_cancel_left e

theorem stitch_cancel_right (a b c : Segment) (h : stitch a c = stitch b c) :
    a = b := by
  apply decode_injective
  have e := congrArg decodeSegment h
  rw [decode_stitch,decode_stitch] at e
  exact List.append_cancel_right e

theorem stitch_size (a b : Segment) :
    (stitch a b).blocks.length ≤ a.blocks.length + b.blocks.length := by
  change (feedRuns a.blocks b.blocks).length ≤ _
  rw [feed_normal,← List.length_append]
  exact compact_length _

inductive RunTree where
  | chunk (xs : Runs)
  | fork (left right : RunTree)

def RunTree.input : RunTree → Runs
  | .chunk xs => xs
  | .fork l r => l.input ++ r.input

def RunTree.reduce : RunTree → Segment
  | .chunk xs => segment xs
  | .fork l r => stitch l.reduce r.reduce

theorem RunTree.correct (t : RunTree) : t.reduce = segment t.input := by
  induction t with
  | chunk => rfl
  | fork l r hl hr => rw [reduce,hl,hr,stitch_segments,input]

theorem tree_equivalent (s t : RunTree) :
    s.reduce = t.reduce ↔ expandBlocks s.input = expandBlocks t.input := by
  constructor
  · intro h
    have e := congrArg decodeSegment h
    rwa [s.correct,t.correct,decode_segment,decode_segment] at e
  · intro h
    apply decode_injective
    rw [s.correct,t.correct,decode_segment,decode_segment,h]

theorem tree_winners (t : RunTree) (d : Nat) :
    blockWinners t.reduce.blocks d = blockWinners t.input d := by
  rw [t.correct]
  exact compact_winners _ _

def checkedSum (w : List PrizeDisk → Nat) (k : Nat) (xs pre : List PrizeDisk) :=
  if passesPacking pre then selectionSum w k xs pre else 0

theorem checked_valid (w : List PrizeDisk → Nat) (k : Nat) (xs pre : List PrizeDisk)
    (ok : prizeValid pre) : checkedSum w k xs pre = selectionSum w k xs pre := by
  simp [checkedSum,(passes_iff pre).mpr ok]

theorem checked_cons (w : List PrizeDisk → Nat) (k : Nat) (x : PrizeDisk)
    (xs pre : List PrizeDisk) :
    checkedSum w (k+1) (x::xs) pre =
      checkedSum w (k+1) xs pre + checkedSum w k xs (pre ++ [x]) := by
  by_cases ok : prizeValid pre
  · rw [checked_valid _ _ _ _ ok,checked_valid _ _ _ _ ok,sum_cons_step]
    have e : canExtend pre x = passesPacking (pre ++ [x]) :=
      Bool.eq_iff_iff.mpr ((extend_iff ok x).trans (passes_iff _).symm)
    rw [e,checkedSum]
  · have bad : ¬ prizeValid (pre ++ [x]) := fun h =>
      ok (fraction_sublist h ((List.sublist_append_left pre [x]).map Prod.fst))
    simp [checkedSum,passes_iff,ok,bad]

def SymmetricScore (w : List PrizeDisk → Nat) :=
  ∀ {a b : List PrizeDisk}, a.Perm b → w a = w b

theorem checked_prefix {w : List PrizeDisk → Nat} (symm : SymmetricScore w)
    (k : Nat) (xs : List PrizeDisk) {a b : List PrizeDisk} (p : a.Perm b) :
    checkedSum w k xs a = checkedSum w k xs b := by
  have eq : prizeValid a ↔ prizeValid b := ⟨prize_reorder p,prize_reorder p.symm⟩
  induction xs generalizing k a b with
  | nil => cases k <;> simp [checkedSum,selectionSum,foldCompatible,symm p,
      show passesPacking a = passesPacking b from Bool.eq_iff_iff.mpr
        ((passes_iff a).trans (eq.trans (passes_iff b).symm))]
  | cons x xs ih =>
    cases k with
    | zero => simp [checkedSum,selectionSum,foldCompatible,symm p,
      show passesPacking a = passesPacking b from Bool.eq_iff_iff.mpr
        ((passes_iff a).trans (eq.trans (passes_iff b).symm))]
    | succ k =>
      rw [checked_cons,checked_cons,ih _ p eq]
      have q := p.append_right [x]
      exact congrArg (_ + ·) (ih k q ⟨prize_reorder q,prize_reorder q.symm⟩)

theorem checked_swap {w : List PrizeDisk → Nat} (symm : SymmetricScore w)
    (k : Nat) (x y : PrizeDisk) (xs pre : List PrizeDisk) :
    checkedSum w k (y::x::xs) pre = checkedSum w k (x::y::xs) pre := by
  cases k with
  | zero => simp [checkedSum,selectionSum,foldCompatible]
  | succ k =>
    cases k with
    | zero =>
      simp only [checked_cons]
      simp only [checkedSum,selectionSum,foldCompatible]
      omega
    | succ k =>
      have q : ((pre ++ [y]) ++ [x]).Perm ((pre ++ [x]) ++ [y]) := by
        simp only [List.append_assoc,List.cons_append,List.nil_append]
        exact (List.Perm.swap x y []).append_left pre
      simp only [checked_cons]
      rw [checked_prefix symm k xs q]
      omega

theorem checked_permutation {w : List PrizeDisk → Nat} (symm : SymmetricScore w)
    {xs ys : List PrizeDisk} (p : xs.Perm ys) (k : Nat) (pre : List PrizeDisk) :
    checkedSum w k xs pre = checkedSum w k ys pre := by
  induction p generalizing k pre with
  | nil => rfl
  | cons x p ih =>
    cases k with
    | zero => simp [checkedSum,selectionSum,foldCompatible]
    | succ k => rw [checked_cons,checked_cons,ih,ih k]
  | swap x y xs => exact checked_swap symm _ _ _ _ _
  | trans p q ih jh => exact (ih k pre).trans (jh k pre)

theorem block_sum_permutation {w : List PrizeDisk → Nat} (symm : SymmetricScore w)
    {a b : Runs} (p : (expandBlocks a).Perm (expandBlocks b)) (k : Nat)
    (pre : List PrizeDisk) (ok : prizeValid pre) :
    blockSum w k a pre = blockSum w k b pre := by
  rw [block_sum_exact _ _ _ _ ok,block_sum_exact _ _ _ _ ok,
    ← checked_valid _ _ _ _ ok,← checked_valid _ _ _ _ ok]
  exact checked_permutation symm p k pre

theorem winners_permutation {a b : Runs} (p : (expandBlocks a).Perm (expandBlocks b))
    (d : Nat) : blockWinners a d = blockWinners b d := by
  have eq : bonusValue (expandBlocks a) d = bonusValue (expandBlocks b) d :=
    prize_invariant (p.map (bonus d))
  unfold blockWinners
  simp only [support_value,eq]
  apply block_sum_permutation _ p
  · simp [prizeValid,fractionValid]
  · intro xs ys h
    simp only [prize_move h,h.length_eq]

theorem block_reordering {a b : Runs} (p : a.Perm b) (d : Nat) :
    blockWinners a d = blockWinners b d := by
  apply winners_permutation
  induction p with
  | nil => exact List.Perm.refl _
  | cons x p ih => exact ih.append_left (List.replicate x.2 x.1)
  | swap x y xs =>
    let u := List.replicate y.2 y.1
    let v := List.replicate x.2 x.1
    change (u ++ (v ++ expandBlocks xs)).Perm (v ++ (u ++ expandBlocks xs))
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans p q ih jh => exact ih.trans jh

def unbeaten (xs : List PrizeDisk) (a : PrizeDisk) :=
  xs.all fun b => decide (diskKey b = diskKey a → b.2 ≤ a.2)

def elite (xs : List PrizeDisk) := xs.filter (unbeaten xs)

theorem best_unbeaten {xs ys : List PrizeDisk} {d : Nat} (best : BestAt xs ys d)
    {a : PrizeDisk} (ha : a ∈ ys) : unbeaten xs a = true := by
  obtain ⟨sub,ok⟩ := (prize_choices _ _).mp best.1
  obtain ⟨tail,p,small⟩ := expose_member ha
  simp only [unbeaten,List.all_eq_true,decide_eq_true_eq]
  intro b hb key
  have same : SameLocation a.1 b.1 := (reduced_key_iff _ _).mp key.symm
  have feasible : prizeValid (b::tail) := prize_replace same (prize_reorder p ok)
  have incl : b::tail ⊆ xs := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hb
    · exact sub.subset (small.subset h)
  obtain ⟨zs,hz,q⟩ := subset_reorder (prize_nodup feasible) incl
  have bound := bonus_lower hz (prize_reorder q.symm feasible) d
  have hit := best.2
  rw [prize_move q,q.length_eq,prize_cons,List.length_cons] at bound
  rw [prize_move p,p.length_eq,prize_cons,List.length_cons] at hit
  omega

theorem short_filter {α : Type} (f : α → Bool) (k : Nat) (xs : List α) :
    shortLists k (xs.filter f) = (shortLists k xs).filter (fun ys => ys.all f) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [shortLists]
  | cons a xs ih =>
    cases k with
    | zero => simp [shortLists]
    | succ k =>
      have step (rows : List (List α)) :
          (rows.map (List.cons a)).filter (fun ys => ys.all f) =
          if f a then (rows.filter (fun ys => ys.all f)).map (List.cons a) else [] := by
        induction rows with
        | nil => simp
        | cons r rs hr =>
          cases h : f a <;> cases g : r.all f <;>
            simp [List.filter,h,g] at hr ⊢ <;> simp [hr]
      rw [shortLists,List.filter_append,step]
      cases h : f a <;> simp [List.filter,h,shortLists,ih]

theorem choices_filter (f : PrizeDisk → Bool) (xs : List PrizeDisk) :
    prizeChoices (xs.filter f) = (prizeChoices xs).filter (fun ys => ys.all f) := by
  unfold prizeChoices
  rw [short_filter,List.filter_filter,List.filter_filter]
  simp only [Bool.and_comm]

theorem elite_value (xs : List PrizeDisk) (d : Nat) :
    bonusValue (elite xs) d = bonusValue xs d := by
  apply Nat.le_antisymm
  · obtain ⟨ys,sub,ok,_,hit⟩ := bonus_witness (elite xs) d
    rw [hit]
    exact bonus_lower (sub.trans List.filter_sublist) ok d
  · obtain ⟨ys,sub,ok,_,hit⟩ := bonus_witness xs d
    have best : BestAt xs ys d := ⟨(prize_choices _ _).mpr ⟨sub,ok⟩,hit.symm⟩
    have mem : ys ∈ prizeChoices (elite xs) := by
      rw [elite,choices_filter,List.mem_filter]
      exact ⟨best.1,List.all_eq_true.mpr (fun _ ha => best_unbeaten best ha)⟩
    rw [hit]
    exact bonus_lower ((prize_choices _ _).mp mem).1 ok d

theorem elite_winners (xs : List PrizeDisk) (d : Nat) :
    winnersAt (elite xs) d = winnersAt xs d := by
  unfold winnersAt
  rw [elite_value,elite,choices_filter,List.filter_filter]
  have keep (ys : List PrizeDisk) (hy : ys ∈ prizeChoices xs)
      (h : prize ys + ys.length*d = bonusValue xs d) : ys.all (unbeaten xs) = true :=
    List.all_eq_true.mpr (fun _ ha => best_unbeaten (show BestAt xs ys d from ⟨hy,h⟩) ha)
  generalize prizeChoices xs = rows at *
  induction rows with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih (fun z hz => keep z (List.mem_cons_of_mem _ hz))
    by_cases h : prize y + y.length*d = bonusValue xs d
    · have good := keep y (by simp) h
      simp [List.filter,h,good,tail]
    · simp [List.filter,h,tail]

theorem elite_ties :
    let p : FractionCenter := ⟨(1,1),1,by decide⟩
    let q : FractionCenter := ⟨(2,2),2,by decide⟩
    let xs : List PrizeDisk := [(p,2),(q,5),(p,5)]
    elite xs = [(q,5),(p,5)] ∧ (winnersAt (elite xs) 0).length = 2 := by decide

theorem unbeaten_support (bs : Runs) (a : PrizeDisk) :
    unbeaten (blockSupport bs) a = unbeaten (expandBlocks bs) a := by
  apply Bool.eq_iff_iff.mpr
  simp only [unbeaten,List.all_eq_true,support_exact]

def retainBlocks (f : PrizeDisk → Bool) (bs : Runs) :=
  bs.filter fun b => decide (0 < b.2) && f b.1

theorem filter_copies (f : PrizeDisk → Bool) (a : PrizeDisk) (n : Nat) :
    (List.replicate n a).filter f = if f a then List.replicate n a else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases h : f a <;> simp [List.replicate_succ,List.filter,h,ih]

theorem retain_expansion (f : PrizeDisk → Bool) (bs : Runs) :
    expandBlocks (retainBlocks f bs) = (expandBlocks bs).filter f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨a,n⟩ := b
    unfold retainBlocks expandBlocks at *
    cases n with
    | zero => simp [List.filter,ih]
    | succ n =>
      cases h : f a <;> simp [List.filter,h,List.filter_append,filter_copies,ih]

def eliteBlocks (bs : Runs) := retainBlocks (unbeaten (blockSupport bs)) bs

theorem elite_expansion (bs : Runs) :
    expandBlocks (eliteBlocks bs) = elite (expandBlocks bs) := by
  rw [eliteBlocks,retain_expansion,elite]
  exact congrArg (fun f => (expandBlocks bs).filter f) (funext (unbeaten_support bs))

theorem elite_blocks_mem (b : DiskBlock) (bs : Runs) :
    b ∈ eliteBlocks bs ↔ b ∈ bs ∧ 0 < b.2 ∧ unbeaten (expandBlocks bs) b.1 = true := by
  simp [eliteBlocks,retainBlocks,unbeaten_support]

theorem unbeaten_subset {xs ys : List PrizeDisk} (sub : xs ⊆ ys) {a : PrizeDisk}
    (h : unbeaten ys a = true) : unbeaten xs a = true := by
  simp only [unbeaten,List.all_eq_true] at *
  exact fun b hb => h b (sub hb)

theorem elite_blocks_fixed (bs : Runs) :
    eliteBlocks (eliteBlocks bs) = eliteBlocks bs := by
  change (eliteBlocks bs).filter _ = _
  apply List.filter_eq_self.mpr
  intro b hb
  obtain ⟨_,pos,good⟩ := (elite_blocks_mem _ _).mp hb
  have sub : expandBlocks (eliteBlocks bs) ⊆ expandBlocks bs := by
    rw [elite_expansion,elite]
    exact List.filter_sublist.subset
  simp only [Bool.and_eq_true,decide_eq_true_eq,unbeaten_support]
  exact ⟨pos,unbeaten_subset sub good⟩

def prepareRuns (bs : Runs) := compactRuns (eliteBlocks bs)

theorem prepare_expansion (bs : Runs) :
    expandBlocks (prepareRuns bs) = elite (expandBlocks bs) := by
  rw [prepareRuns,compact_expand,elite_expansion]

theorem prepare_size (bs : Runs) : (prepareRuns bs).length ≤ bs.length :=
  Nat.le_trans (compact_length _) List.filter_sublist.length_le

theorem prepare_fixed (bs : Runs) : prepareRuns (prepareRuns bs) = prepareRuns bs := by
  unfold prepareRuns
  apply (compact_canonical _ _).mpr
  rw [elite_expansion,compact_expand,← elite_expansion,elite_blocks_fixed]

theorem prepare_value (bs : Runs) (d : Nat) :
    bonusValue (blockSupport (prepareRuns bs)) d = bonusValue (blockSupport bs) d := by
  rw [support_value,support_value,prepare_expansion,elite_value]

theorem prepare_winners (bs : Runs) (d : Nat) :
    blockWinners (prepareRuns bs) d = blockWinners bs d := by
  rw [block_winners_exact,block_winners_exact,prepare_expansion,elite_winners]

theorem empty_reward_guard :
    let p : FractionCenter := ⟨(1,1),1,by decide⟩
    let a : PrizeDisk := (p,7)
    let bs : Runs := [(a,400000),((p,99),0),((p,6),900000),(a,600000)]
    prepareRuns bs = [(a,1000000)] ∧ blockWinners (prepareRuns bs) 0 = 1000000 := by
  decide

theorem unbeaten_spec (xs : List PrizeDisk) (a : PrizeDisk) :
    unbeaten xs a = true ↔ ∀ b ∈ xs, diskKey b = diskKey a → b.2 ≤ a.2 := by
  simp only [unbeaten,List.all_eq_true,decide_eq_true_eq]

theorem elite_cover (xs : List PrizeDisk) : RewardCover xs (elite xs) := by
  induction xs with
  | nil => intro a h; simp at h
  | cons x xs ih =>
    intro a ha
    by_cases keep : unbeaten (x::xs) a = true
    · exact ⟨a,List.mem_filter.mpr ⟨ha,keep⟩,rfl,Nat.le_refl _⟩
    have tail : ∃ t ∈ xs, diskKey t = diskKey a ∧ a.2 ≤ t.2 := by
      rcases List.mem_cons.mp ha with hx | h
      · subst a
        apply Classical.byContradiction
        intro no
        apply keep
        apply (unbeaten_spec _ _).mpr
        intro b hb key
        rcases List.mem_cons.mp hb with rfl | m
        · exact Nat.le_refl _
        · exact Nat.le_of_not_gt (fun lt => no ⟨b,m,key,Nat.le_of_lt lt⟩)
      · exact ⟨a,h,rfl,Nat.le_refl _⟩
    obtain ⟨t,ht,kt,le⟩ := tail
    obtain ⟨b,hb,kb,lt⟩ := ih t ht
    obtain ⟨mem,good⟩ := List.mem_filter.mp hb
    have localMax := (unbeaten_spec xs b).mp good
    have key := kb.trans kt
    have bound := Nat.le_trans le lt
    by_cases better : diskKey x = diskKey b ∧ b.2 < x.2
    · refine ⟨x,List.mem_filter.mpr ⟨by simp,?_⟩,better.1.trans key,
        Nat.le_trans bound (Nat.le_of_lt better.2)⟩
      apply (unbeaten_spec _ _).mpr
      intro c hc kc
      rcases List.mem_cons.mp hc with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans (localMax c m (kc.trans better.1)) (Nat.le_of_lt better.2)
    · refine ⟨b,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ mem,?_⟩,key,bound⟩
      apply (unbeaten_spec _ _).mpr
      intro c hc kc
      rcases List.mem_cons.mp hc with rfl | m
      · exact Nat.le_of_not_gt (fun h => better ⟨kc,h⟩)
      · exact localMax c m kc

theorem unbeaten_cover {xs ys : List PrizeDisk} (cov : RewardCover xs ys)
    {a : PrizeDisk} (h : unbeaten ys a = true) : unbeaten xs a = true := by
  apply (unbeaten_spec _ _).mpr
  intro b hb key
  obtain ⟨c,hc,k,le⟩ := cov b hb
  exact Nat.le_trans le ((unbeaten_spec _ _).mp h c hc (k.trans key))

theorem unbeaten_elite (xs : List PrizeDisk) (a : PrizeDisk) :
    unbeaten (elite xs) a = unbeaten xs a := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨unbeaten_cover (elite_cover xs),unbeaten_subset List.filter_sublist.subset⟩

theorem unbeaten_append (xs ys : List PrizeDisk) (a : PrizeDisk) :
    unbeaten (xs ++ ys) a = (unbeaten xs a && unbeaten ys a) := by
  simp [unbeaten,List.all_append]

theorem elite_partitions (xs ys : List PrizeDisk) :
    elite (elite xs ++ elite ys) = elite (xs ++ ys) := by
  have eq : unbeaten (elite xs ++ elite ys) = unbeaten (xs ++ ys) := by
    funext a
    simp only [unbeaten_append,unbeaten_elite]
  unfold elite at *
  rw [eq,List.filter_append,List.filter_append,List.filter_filter,List.filter_filter]
  have left : (fun a => unbeaten (xs ++ ys) a && unbeaten xs a) = unbeaten (xs ++ ys) := by
    funext a
    rw [unbeaten_append]
    cases unbeaten xs a <;> simp
  have right : (fun a => unbeaten (xs ++ ys) a && unbeaten ys a) = unbeaten (xs ++ ys) := by
    funext a
    rw [unbeaten_append]
    cases unbeaten ys a <;> simp
  rw [left,right]

theorem prepare_partitions (xs ys : Runs) :
    prepareRuns (prepareRuns xs ++ prepareRuns ys) = prepareRuns (xs ++ ys) := by
  apply (compact_canonical _ _).mpr
  rw [elite_expansion,elite_expansion,expand_append,expand_append,
    prepare_expansion,prepare_expansion,elite_partitions]

def RunTree.prune : RunTree → Runs
  | .chunk xs => prepareRuns xs
  | .fork l r => prepareRuns (l.prune ++ r.prune)

theorem RunTree.prune_correct (t : RunTree) : t.prune = prepareRuns t.input := by
  induction t with
  | chunk => rfl
  | fork l r hl hr => rw [prune,hl,hr,prepare_partitions,input]

theorem RunTree.prune_size (t : RunTree) : t.prune.length ≤ t.input.length := by
  rw [t.prune_correct]
  exact prepare_size _

theorem RunTree.prune_value (t : RunTree) (d : Nat) :
    bonusValue (blockSupport t.prune) d = bonusValue (blockSupport t.input) d := by
  rw [t.prune_correct,prepare_value]

theorem RunTree.prune_winners (t : RunTree) (d : Nat) :
    blockWinners t.prune d = blockWinners t.input d := by
  rw [t.prune_correct,prepare_winners]

def OneCenter (xs : List PrizeDisk) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, diskKey a = diskKey b

def ApartCenters (xs ys : List PrizeDisk) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ ys, diskKey a ≠ diskKey b

def CenterGroups : List (List PrizeDisk) → Prop
  | [] => True
  | xs::gs => OneCenter xs ∧ ApartCenters xs gs.flatten ∧ CenterGroups gs

def peakScan : List PrizeDisk → Nat × Nat
  | [] => (0,0)
  | a::xs =>
    let r := peakScan xs
    (max a.2 r.1,r.2+1)

def tieScan (v : Nat) : List PrizeDisk → List PrizeDisk × Nat
  | [] => ([],0)
  | a::xs =>
    let r := tieScan v xs
    (if v ≤ a.2 then a::r.1 else r.1,r.2+1)

theorem peakScan_spec (xs : List PrizeDisk) (v : Nat) :
    (peakScan xs).1 ≤ v ↔ ∀ a ∈ xs, a.2 ≤ v := by
  induction xs with
  | nil => simp [peakScan]
  | cons a xs ih => simp [peakScan,Nat.max_le,ih]

theorem peakScan_cost (xs : List PrizeDisk) : (peakScan xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [peakScan,ih]

theorem tieScan_spec (v : Nat) (xs : List PrizeDisk) :
    (tieScan v xs).1 = xs.filter (fun a => decide (v ≤ a.2)) ∧
    (tieScan v xs).2 = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    by_cases h : v ≤ a.2 <;> simp [tieScan,List.filter,h,ih.1,ih.2]

theorem filter_agree {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ a ∈ xs, f a = g a) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.filter,h a (by simp),tail]

theorem center_scan_exact (xs : List PrizeDisk) (same : OneCenter xs) :
    (tieScan (peakScan xs).1 xs).1 = elite xs := by
  rw [(tieScan_spec _ _).1,elite]
  apply filter_agree
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,peakScan_spec,unbeaten_spec]
  exact ⟨fun h b hb _ => h b hb,fun h b hb => h b hb (same b hb a ha)⟩

theorem elite_apart (xs ys : List PrizeDisk) (apart : ApartCenters xs ys) :
    elite (xs ++ ys) = elite xs ++ elite ys := by
  unfold elite
  rw [List.filter_append]
  congr 1
  · apply filter_agree
    intro a ha
    have e : unbeaten ys a = true := (unbeaten_spec _ _).mpr
      (fun b hb key => False.elim (apart a ha b hb key.symm))
    simp [unbeaten_append,e]
  · apply filter_agree
    intro b hb
    have e : unbeaten xs b = true := (unbeaten_spec _ _).mpr
      (fun a ha key => False.elim (apart a ha b hb key))
    simp [unbeaten_append,e]

def groupedScan : List (List PrizeDisk) → List PrizeDisk × Nat
  | [] => ([],0)
  | xs::gs =>
    let p := peakScan xs
    let t := tieScan p.1 xs
    let r := groupedScan gs
    (t.1 ++ r.1,p.2 + t.2 + r.2)

theorem groupedScan_cost (gs : List (List PrizeDisk)) :
    (groupedScan gs).2 = 2 * gs.flatten.length := by
  induction gs with
  | nil => rfl
  | cons xs gs ih =>
    simp only [groupedScan,peakScan_cost,(tieScan_spec _ _).2,ih,
      List.flatten_cons,List.length_append]
    omega

theorem groupedScan_exact (gs : List (List PrizeDisk)) (ok : CenterGroups gs) :
    (groupedScan gs).1 = elite gs.flatten := by
  induction gs with
  | nil => rfl
  | cons xs gs ih =>
    obtain ⟨same,apart,rest⟩ := ok
    simp only [groupedScan,List.flatten_cons,center_scan_exact xs same,
      ih rest,elite_apart xs _ apart]

theorem groupedScan_winners (gs : List (List PrizeDisk)) (ok : CenterGroups gs) (d : Nat) :
    winnersAt (groupedScan gs).1 d = winnersAt gs.flatten d := by
  rw [groupedScan_exact gs ok,elite_winners]

theorem groupedScan_savings (gs : List (List PrizeDisk)) (h : 2 < gs.flatten.length) :
    (groupedScan gs).2 < gs.flatten.length * gs.flatten.length := by
  rw [groupedScan_cost]
  exact Nat.mul_lt_mul_of_pos_right h (by omega)

theorem split_center_failure :
    let p : FractionCenter := ⟨(1,1),1,by decide⟩
    let gs : List (List PrizeDisk) := [[(p,1)],[(p,3)]]
    (groupedScan gs).1 ≠ elite gs.flatten := by decide

abbrev CenterRows := List (List PrizeDisk)

def placeDisk (a : PrizeDisk) : CenterRows → CenterRows × Nat
  | [] => ([[a]],0)
  | []::gs => placeDisk a gs
  | (x::xs)::gs =>
    if diskKey a = diskKey x then ((a::x::xs)::gs,1)
    else
      let r := placeDisk a gs
      ((x::xs)::r.1,r.2+1)

theorem place_perm (a : PrizeDisk) (gs : CenterRows) :
    (placeDisk a gs).1.flatten.Perm (a::gs.flatten) := by
  induction gs with
  | nil => exact List.Perm.refl _
  | cons row gs ih =>
    cases row with
    | nil => simpa [placeDisk] using ih
    | cons x xs =>
      rw [placeDisk]
      split
      · exact List.Perm.refl _
      · have p : ((x::xs) ++ [a]).Perm ([a] ++ (x::xs)) := List.perm_append_comm
        have q := p.append_right gs.flatten
        rw [List.append_assoc,List.append_assoc] at q
        exact (ih.append_left (x::xs)).trans q

theorem place_cost (a : PrizeDisk) (gs : CenterRows) :
    (placeDisk a gs).2 ≤ gs.flatten.length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons row gs ih =>
    cases row with
    | nil => simpa [placeDisk] using ih
    | cons x xs =>
      rw [placeDisk]
      split <;> simp only [List.flatten_cons,List.length_append,List.length_cons] <;> omega

theorem singleton_center (a : PrizeDisk) : CenterGroups [[a]] := by
  simp [CenterGroups,OneCenter,ApartCenters]

theorem place_groups (a : PrizeDisk) (gs : CenterRows) (ok : CenterGroups gs) :
    CenterGroups (placeDisk a gs).1 := by
  induction gs with
  | nil => exact singleton_center a
  | cons row gs ih =>
    obtain ⟨same,apart,rest⟩ := ok
    cases row with
    | nil => exact ih rest
    | cons x xs =>
      rw [placeDisk]
      split
      · rename_i h
        have key : ∀ b ∈ a::x::xs, diskKey b = diskKey x := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | m
          · exact h
          · exact same b m x (by simp)
        refine ⟨fun b hb c hc => (key b hb).trans (key c hc).symm,?_,rest⟩
        intro b hb c hc eq
        exact apart x (by simp) c hc ((key b hb).symm.trans eq)
      · rename_i h
        refine ⟨same,?_,ih rest⟩
        intro b hb c hc eq
        rcases List.mem_cons.mp ((place_perm a gs).mem_iff.mp hc) with rfl | m
        · exact h (eq.symm.trans (same b hb x (by simp)))
        · exact apart b hb c m eq

def partitionCenters : List PrizeDisk → CenterRows × Nat
  | [] => ([],0)
  | a::xs =>
    let r := partitionCenters xs
    let s := placeDisk a r.1
    (s.1,s.2+r.2)

theorem partition_perm (xs : List PrizeDisk) :
    (partitionCenters xs).1.flatten.Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih => exact (place_perm a (partitionCenters xs).1).trans (.cons a ih)

theorem partition_groups (xs : List PrizeDisk) :
    CenterGroups (partitionCenters xs).1 := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact place_groups a _ ih

theorem partition_cost (xs : List PrizeDisk) :
    2 * (partitionCenters xs).2 + xs.length ≤ xs.length * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have step := place_cost a (partitionCenters xs).1
    rw [(partition_perm xs).length_eq] at step
    simp only [partitionCenters,List.length_cons,Nat.succ_mul,Nat.mul_succ]
    omega

def centerPipeline (xs : List PrizeDisk) :=
  let g := partitionCenters xs
  let r := groupedScan g.1
  (r.1,g.2,r.2)

theorem pipeline_counts (xs : List PrizeDisk) :
    2 * (centerPipeline xs).2.1 + xs.length ≤ xs.length * xs.length ∧
    (centerPipeline xs).2.2 = 2 * xs.length := by
  refine ⟨partition_cost xs,?_⟩
  simp only [centerPipeline,groupedScan_cost,(partition_perm xs).length_eq]

theorem encode_roundtrip (xs : List PrizeDisk) : expandBlocks (encodeRuns xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change expandBlocks (pushRun a 1 (encodeRuns xs)) = _
    rw [pushRun_expand,ih]
    rfl

theorem winner_length_perm {xs ys : List PrizeDisk} (p : xs.Perm ys) (d : Nat) :
    (winnersAt xs d).length = (winnersAt ys d).length := by
  have q : (expandBlocks (encodeRuns xs)).Perm (expandBlocks (encodeRuns ys)) := by
    rwa [encode_roundtrip,encode_roundtrip]
  have e := winners_permutation q d
  rwa [block_winners_exact,block_winners_exact,encode_roundtrip,encode_roundtrip] at e

theorem pipeline_winners (xs : List PrizeDisk) (d : Nat) :
    (winnersAt (centerPipeline xs).1 d).length = (winnersAt xs d).length := by
  unfold centerPipeline
  simp only [groupedScan_winners _ (partition_groups xs)]
  exact winner_length_perm (partition_perm xs) d

theorem pipeline_value (xs : List PrizeDisk) (d : Nat) :
    bonusValue (centerPipeline xs).1 d = bonusValue xs d := by
  simp only [centerPipeline,groupedScan_exact _ (partition_groups xs),elite_value]
  exact prize_invariant ((partition_perm xs).map (bonus d))

def FilledRows (gs : CenterRows) : Prop := ∀ row ∈ gs, row ≠ []

theorem place_filled (a : PrizeDisk) (gs : CenterRows) (h : FilledRows gs) :
    FilledRows (placeDisk a gs).1 := by
  induction gs with
  | nil => simp [placeDisk,FilledRows]
  | cons row gs ih =>
    have rest : FilledRows gs := fun r hr => h r (List.mem_cons_of_mem _ hr)
    cases row with
    | nil => exact False.elim (h [] (by simp) rfl)
    | cons x xs =>
      rw [placeDisk]
      split
      · simpa [FilledRows] using rest
      · simpa [FilledRows] using ih rest

theorem partition_filled (xs : List PrizeDisk) : FilledRows (partitionCenters xs).1 := by
  induction xs with
  | nil => simp [partitionCenters,FilledRows]
  | cons a xs ih => exact place_filled a _ ih

theorem place_profile (a : PrizeDisk) (gs : CenterRows) (h : FilledRows gs) :
    ((placeDisk a gs).1.length = gs.length + 1 ∧ (placeDisk a gs).2 = gs.length) ∨
    ((placeDisk a gs).1.length = gs.length ∧ 1 ≤ (placeDisk a gs).2 ∧
      (placeDisk a gs).2 ≤ gs.length) := by
  induction gs with
  | nil => simp [placeDisk]
  | cons row gs ih =>
    have rest : FilledRows gs := fun r hr => h r (List.mem_cons_of_mem _ hr)
    specialize ih rest
    cases row with
    | nil => exact False.elim (h [] (by simp) rfl)
    | cons x xs =>
      rw [placeDisk]
      split
      · exact Or.inr ⟨rfl,Nat.le_refl _,Nat.succ_le_succ (Nat.zero_le _)⟩
      · simp only [List.length_cons]
        rcases ih with ⟨more,cost⟩ | ⟨same,pos,cap⟩
        · exact Or.inl ⟨congrArg Nat.succ more,congrArg Nat.succ cost⟩
        · exact Or.inr ⟨congrArg Nat.succ same,Nat.succ_le_succ (Nat.zero_le _),
            Nat.succ_le_succ cap⟩

theorem place_fresh (a : PrizeDisk) (gs : CenterRows) (h : FilledRows gs)
    (fresh : diskKey a ∉ gs.flatten.map diskKey) :
    (placeDisk a gs).1.length = gs.length + 1 ∧ (placeDisk a gs).2 = gs.length := by
  induction gs with
  | nil => simp [placeDisk]
  | cons row gs ih =>
    have rest : FilledRows gs := fun r hr => h r (List.mem_cons_of_mem _ hr)
    cases row with
    | nil => exact False.elim (h [] (by simp) rfl)
    | cons x xs =>
      simp only [List.flatten_cons,List.map_append,List.map_cons,List.mem_append,
        List.mem_cons,not_or] at fresh
      obtain ⟨len,cost⟩ := ih rest fresh.2
      simp [placeDisk,fresh.1.1,len,cost]

def centerCount (xs : List PrizeDisk) := (partitionCenters xs).1.length

theorem distinct_center_count (xs : List PrizeDisk) (nd : (xs.map diskKey).Nodup) :
    centerCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have absent := mt ((partition_perm xs).map diskKey).mem_iff.mp fresh
    have step := (place_fresh a _ (partition_filled xs) absent).1
    change (placeDisk a (partitionCenters xs).1).1.length = xs.length + 1
    exact step.trans (congrArg Nat.succ (ih tail))

def openingCost : Nat → Nat
  | 0 => 0
  | k+1 => openingCost k + k

theorem opening_twice (k : Nat) : 2 * openingCost k + k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [openingCost,Nat.succ_mul k (k+1),Nat.mul_succ k k]
    omega

theorem partition_budget (xs : List PrizeDisk) :
    ∃ r : Nat, xs.length = centerCount xs + r ∧
      openingCost (centerCount xs) + r ≤ (partitionCenters xs).2 ∧
      (partitionCenters xs).2 ≤ openingCost (centerCount xs) + r * centerCount xs := by
  induction xs with
  | nil => exact ⟨0,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons a xs ih =>
    obtain ⟨r,len,lo,hi⟩ := ih
    unfold centerCount at *
    simp only [partitionCenters,List.length_cons]
    rcases place_profile a _ (partition_filled xs) with ⟨grow,cost⟩ | ⟨same,pos,cap⟩
    · refine ⟨r,?_⟩
      rw [grow,cost,openingCost,Nat.mul_succ]
      omega
    · refine ⟨r+1,?_⟩
      rw [same,Nat.succ_mul]
      omega

theorem center_sensitive_cost (xs : List PrizeDisk) :
    openingCost (centerCount xs) + (xs.length - centerCount xs) ≤ (partitionCenters xs).2 ∧
    (partitionCenters xs).2 ≤ openingCost (centerCount xs) +
      (xs.length - centerCount xs) * centerCount xs := by
  obtain ⟨r,len,lo,hi⟩ := partition_budget xs
  rw [show xs.length - centerCount xs = r by omega]
  exact ⟨lo,hi⟩

theorem distinct_worst_case (xs : List PrizeDisk) (nd : (xs.map diskKey).Nodup) :
    2 * (partitionCenters xs).2 + xs.length = xs.length * xs.length := by
  have bounds := center_sensitive_cost xs
  rw [distinct_center_count xs nd,Nat.sub_self,Nat.zero_mul] at bounds
  have eq := opening_twice xs.length
  omega

theorem single_center_cost (xs : List PrizeDisk) (h : centerCount xs = 1) :
    (partitionCenters xs).2 = xs.length - 1 := by
  have bounds := center_sensitive_cost xs
  rw [h,Nat.mul_one,show openingCost 1 = 0 by rfl] at bounds
  omega

theorem cost_endpoints :
    let a : PrizeDisk := (⟨(1,1),1,by decide⟩,1)
    let b : PrizeDisk := (⟨(3,3),1,by decide⟩,1)
    centerCount [a,a,b,a] = 2 ∧ (partitionCenters [a,a,b,a]).2 = 3 ∧
    centerCount [b,b,b,a] = 2 ∧ (partitionCenters [b,b,b,a]).2 = 5 := by decide

def rowLoad : CenterRows → Nat
  | [] => 0
  | row::gs => row.length + gs.flatten.length + rowLoad gs

theorem place_load (a : PrizeDisk) (gs : CenterRows) (ok : FilledRows gs) :
    rowLoad (placeDisk a gs).1 + gs.length =
      rowLoad gs + (placeDisk a gs).2 + (placeDisk a gs).1.length := by
  induction gs with
  | nil => rfl
  | cons row gs ih =>
    have rest : FilledRows gs := fun r hr => ok r (List.mem_cons_of_mem _ hr)
    specialize ih rest
    cases row with
    | nil => exact False.elim (ok [] (by simp) rfl)
    | cons x xs =>
      have len := (place_perm a gs).length_eq
      rw [List.length_cons] at len
      rw [placeDisk]
      split <;> simp only [rowLoad,List.length_cons] <;> omega

theorem exact_group_cost (xs : List PrizeDisk) :
    rowLoad (partitionCenters xs).1 = (partitionCenters xs).2 + centerCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have step := place_load a _ (partition_filled xs)
    unfold centerCount at *
    simp only [partitionCenters]
    omega

def pairFloor : CenterRows → Nat
  | [] => 0
  | row::gs => row.length + totalWeight gs (fun r => min row.length r.length) + pairFloor gs

theorem pairFloor_perm {gs hs : CenterRows} (p : gs.Perm hs) :
    pairFloor gs = pairFloor hs := by
  induction p with
  | nil => rfl
  | cons x p ih => rw [pairFloor,pairFloor,weight_perm p,ih]
  | swap x y gs =>
    simp only [pairFloor,totalWeight,List.foldr_cons]
    rw [Nat.min_comm x.length y.length]
    omega
  | trans p q ih jh => exact ih.trans jh

theorem capped_length (n : Nat) (gs : CenterRows) :
    totalWeight gs (fun r => min n r.length) ≤ gs.flatten.length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons r gs ih =>
    rw [List.flatten_cons,List.length_append]
    exact Nat.add_le_add (Nat.min_le_right _ _) ih

theorem pairFloor_lower (gs : CenterRows) : pairFloor gs ≤ rowLoad gs := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons r gs ih =>
    exact Nat.add_le_add (Nat.add_le_add_left (capped_length r.length gs) _) ih

def HeavyFirst (gs : CenterRows) :=
  gs.Pairwise (fun a b => b.length ≤ a.length)

theorem capped_exact (n : Nat) (gs : CenterRows) :
    totalWeight gs (fun r => min n r.length) = gs.flatten.length ↔
      ∀ r ∈ gs, r.length ≤ n := by
  induction gs with
  | nil => simp [totalWeight]
  | cons r gs ih =>
    have bound := capped_length n gs
    rw [List.flatten_cons,List.length_append]
    change min n r.length + totalWeight gs (fun t => min n t.length) = _ ↔ _
    constructor
    · intro eq
      have tail := ih.mp (by omega)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | m
      · omega
      · exact tail t m
    · intro all
      have h := all r (by simp)
      have tail := ih.mpr (fun t ht => all t (List.mem_cons_of_mem _ ht))
      rw [tail,Nat.min_eq_right h]

theorem load_optimal_iff (gs : CenterRows) : rowLoad gs = pairFloor gs ↔ HeavyFirst gs := by
  unfold HeavyFirst
  induction gs with
  | nil => simp [rowLoad,pairFloor]
  | cons r gs ih =>
    rw [List.pairwise_cons,← ih,← capped_exact r.length gs,rowLoad,pairFloor]
    have b := capped_length r.length gs
    have t := pairFloor_lower gs
    omega

def byFrequency (gs : CenterRows) :=
  gs.mergeSort (fun a b => decide (b.length ≤ a.length))

theorem frequency_perm (gs : CenterRows) : (byFrequency gs).Perm gs :=
  List.mergeSort_perm _ _

theorem frequency_sorted (gs : CenterRows) : HeavyFirst (byFrequency gs) := by
  unfold HeavyFirst byFrequency
  have h : (gs.mergeSort (fun a b => decide (b.length ≤ a.length))).Pairwise
      (fun a b => decide (b.length ≤ a.length) = true) := by
    apply List.sorted_mergeSort
    · intro a b c
      simp only [decide_eq_true_eq]
      omega
    · intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
  simpa only [decide_eq_true_eq] using h

theorem frequency_minimum (gs : CenterRows) {hs : CenterRows} (p : hs.Perm gs) :
    rowLoad (byFrequency gs) ≤ rowLoad hs := by
  rw [(load_optimal_iff _).mpr (frequency_sorted gs),
    pairFloor_perm ((frequency_perm gs).trans p.symm)]
  exact pairFloor_lower hs

theorem grouping_optimal_iff (xs : List PrizeDisk) :
    (partitionCenters xs).2 + centerCount xs = rowLoad (byFrequency (partitionCenters xs).1)
      ↔ HeavyFirst (partitionCenters xs).1 := by
  rw [← exact_group_cost,(load_optimal_iff _).mpr (frequency_sorted _),
    pairFloor_perm (frequency_perm _),load_optimal_iff]

theorem flat_rows_perm {gs hs : CenterRows} (p : gs.Perm hs) :
    gs.flatten.Perm hs.flatten := by
  induction p with
  | nil => exact List.Perm.refl _
  | cons x p ih => exact ih.append_left x
  | swap x y gs =>
    simp only [List.flatten_cons]
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans p q ih jh => exact ih.trans jh

theorem groups_move {gs hs : CenterRows} (p : gs.Perm hs) (ok : CenterGroups gs) :
    CenterGroups hs := by
  induction p with
  | nil => trivial
  | cons x p ih =>
    obtain ⟨same,apart,rest⟩ := ok
    exact ⟨same,fun a ha b hb => apart a ha b ((flat_rows_perm p).mem_iff.mpr hb),ih rest⟩
  | swap x y gs =>
    obtain ⟨sy,ay,sx,ax,rest⟩ := ok
    simp only [List.flatten_cons] at ay
    refine ⟨sx,?_,sy,?_,rest⟩
    · intro a ha b hb
      rcases List.mem_append.mp hb with hy | hg
      · exact fun eq => ay b hy a (List.mem_append.mpr (Or.inl ha)) eq.symm
      · exact ax a ha b hg
    · exact fun a ha b hb => ay a ha b (List.mem_append.mpr (Or.inr hb))
  | trans p q ih jh => exact jh (ih ok)

theorem filled_move {gs hs : CenterRows} (p : gs.Perm hs) (ok : FilledRows gs) :
    FilledRows hs := fun row h => ok row (p.mem_iff.mpr h)

theorem place_beyond (a : PrizeDisk) (gs hs : CenterRows) (ok : FilledRows gs)
    (miss : ∀ b ∈ gs.flatten, diskKey a ≠ diskKey b) :
    (placeDisk a (gs ++ hs)).1 = gs ++ (placeDisk a hs).1 := by
  induction gs with
  | nil => rfl
  | cons row gs ih =>
    have rest : FilledRows gs := fun r hr => ok r (List.mem_cons_of_mem _ hr)
    cases row with
    | nil => exact False.elim (ok [] (by simp) rfl)
    | cons x xs =>
      have ne := miss x (by simp)
      have tail : ∀ b ∈ gs.flatten, diskKey a ≠ diskKey b :=
        fun b hb => miss b (List.mem_append.mpr (Or.inr hb))
      simp [placeDisk,ne,ih rest tail]

theorem insert_new_row (row xs : List PrizeDisk) (nonempty : row ≠ [])
    (same : OneCenter row) (apart : ApartCenters row xs) :
    (partitionCenters (row ++ xs)).1 = (partitionCenters xs).1 ++ [row] := by
  induction row with
  | nil => exact False.elim (nonempty rfl)
  | cons a row ih =>
    have miss : ∀ b ∈ (partitionCenters xs).1.flatten, diskKey a ≠ diskKey b :=
      fun b hb => apart a (by simp) b ((partition_perm xs).mem_iff.mp hb)
    change (placeDisk a (partitionCenters (row ++ xs)).1).1 = _
    cases row with
    | nil =>
      have e := place_beyond a _ [] (partition_filled xs) miss
      simpa [placeDisk] using e
    | cons b bs =>
      have tail := ih (by simp)
        (fun x hx y hy => same x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (fun x hx => apart x (List.mem_cons_of_mem _ hx))
      rw [tail,place_beyond a _ _ (partition_filled xs) miss]
      simp [placeDisk,same a (by simp) b (by simp)]

theorem rebuild_rows (gs : CenterRows) (ok : CenterGroups gs) (full : FilledRows gs) :
    (partitionCenters gs.flatten).1 = gs.reverse := by
  induction gs with
  | nil => rfl
  | cons row gs ih =>
    obtain ⟨same,apart,rest⟩ := ok
    have tail : FilledRows gs := fun r hr => full r (List.mem_cons_of_mem _ hr)
    rw [List.flatten_cons,insert_new_row row _ (full row (by simp)) same apart,
      ih rest tail,List.reverse_cons]

def replayRows (gs : CenterRows) := gs.reverse.flatten

theorem replay_exact (gs : CenterRows) (ok : CenterGroups gs) (full : FilledRows gs) :
    (partitionCenters (replayRows gs)).1 = gs := by
  have p := (List.reverse_perm gs).symm
  rw [replayRows,rebuild_rows _ (groups_move p ok) (filled_move p full),List.reverse_reverse]

def frequencyInput (xs : List PrizeDisk) :=
  replayRows (byFrequency (partitionCenters xs).1)

theorem frequency_input_perm (xs : List PrizeDisk) : (frequencyInput xs).Perm xs :=
  (flat_rows_perm ((List.reverse_perm _).trans (frequency_perm _))).trans (partition_perm xs)

theorem frequency_input_rows (xs : List PrizeDisk) :
    (partitionCenters (frequencyInput xs)).1 = byFrequency (partitionCenters xs).1 := by
  have p := (frequency_perm (partitionCenters xs).1).symm
  exact replay_exact _ (groups_move p (partition_groups xs)) (filled_move p (partition_filled xs))

theorem frequency_input_cost (xs : List PrizeDisk) :
    (partitionCenters (frequencyInput xs)).2 + centerCount xs =
      pairFloor (partitionCenters xs).1 := by
  have e := exact_group_cost (frequencyInput xs)
  unfold centerCount at *
  rw [frequency_input_rows,(load_optimal_iff _).mpr (frequency_sorted _),
    pairFloor_perm (frequency_perm _),(frequency_perm _).length_eq] at e
  exact e.symm

theorem replay_improves (xs : List PrizeDisk) :
    (partitionCenters (frequencyInput xs)).2 ≤ (partitionCenters xs).2 := by
  have bound := pairFloor_lower (partitionCenters xs).1
  rw [← frequency_input_cost,exact_group_cost] at bound
  omega

theorem replay_winners (xs : List PrizeDisk) (d : Nat) :
    (winnersAt (frequencyInput xs) d).length = (winnersAt xs d).length :=
  winner_length_perm (frequency_input_perm xs) d

theorem replay_value (xs : List PrizeDisk) (d : Nat) :
    bonusValue (frequencyInput xs) d = bonusValue xs d :=
  prize_invariant ((frequency_input_perm xs).map (bonus d))

def rowSizes (gs : CenterRows) := gs.map List.length

theorem row_pair_weight {gs hs : CenterRows} (p : (rowSizes gs).Perm (rowSizes hs))
    (n : Nat) :
    totalWeight gs (fun r => min n r.length) = totalWeight hs (fun r => min n r.length) := by
  have aux (rs : CenterRows) :
      totalWeight rs (fun r => min n r.length) = totalWeight (rowSizes rs) (min n) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      unfold rowSizes totalWeight at *
      simp only [List.map_cons,List.foldr_cons,ih]
  rw [aux,aux,weight_perm p]

theorem isolate_center {r : List PrizeDisk} {gs : CenterRows} {a : PrizeDisk}
    (ok : CenterGroups (r::gs)) (ha : a ∈ r) :
    ((r::gs).flatten.filter (fun b => decide (diskKey a = diskKey b))) = r ∧
    ((r::gs).flatten.filter (fun b => decide (diskKey a ≠ diskKey b))) = gs.flatten := by
  obtain ⟨same,apart,_⟩ := ok
  have yes : ∀ b ∈ r, diskKey a = diskKey b := same a ha
  have no : ∀ b ∈ gs.flatten, diskKey a ≠ diskKey b := apart a ha
  simp only [List.flatten_cons,List.filter_append]
  constructor
  · rw [List.filter_eq_self.mpr (by intro b hb; simp [yes b hb]),
      List.filter_eq_nil_iff.mpr (by intro b hb; simp [no b hb]),List.append_nil]
  · rw [List.filter_eq_nil_iff.mpr (by intro b hb; simp [yes b hb]),
      List.filter_eq_self.mpr (by intro b hb; simp [no b hb]),List.nil_append]

theorem rows_invariant {gs hs : CenterRows} (ok : CenterGroups gs) (full : FilledRows gs)
    (ok' : CenterGroups hs) (full' : FilledRows hs) (p : gs.flatten.Perm hs.flatten) :
    (rowSizes gs).Perm (rowSizes hs) ∧ pairFloor gs = pairFloor hs := by
  induction gs generalizing hs with
  | nil =>
    cases hs with
    | nil => exact ⟨List.Perm.refl _,rfl⟩
    | cons s hs =>
      have len := p.length_eq
      simp only [List.flatten_nil,List.length_nil,List.flatten_cons,List.length_append] at len
      have empty : s = [] := List.length_eq_zero_iff.mp (by omega)
      exact False.elim (full' s (by simp) empty)
  | cons r gs ih =>
    have ne := full r (by simp)
    obtain ⟨a,ha⟩ : ∃ a, a ∈ r := by
      cases r with
      | nil => exact False.elim (ne rfl)
      | cons a rs => exact ⟨a,by simp⟩
    have mem : a ∈ hs.flatten := p.mem_iff.mp (List.mem_flatten.mpr ⟨r,by simp,ha⟩)
    obtain ⟨s,hsMem,hsa⟩ := List.mem_flatten.mp mem
    obtain ⟨rest,q,_⟩ := expose_member hsMem
    have moved := groups_move q ok'
    have filled := filled_move q full'
    have e := p.trans (flat_rows_perm q)
    have first := e.filter (fun b => decide (diskKey a = diskKey b))
    have tail := e.filter (fun b => decide (diskKey a ≠ diskKey b))
    rw [(isolate_center ok ha).1,(isolate_center moved hsa).1] at first
    rw [(isolate_center ok ha).2,(isolate_center moved hsa).2] at tail
    obtain ⟨sizes,cost⟩ := ih ok.2.2 (fun t ht => full t (List.mem_cons_of_mem _ ht))
      moved.2.2 (fun t ht => filled t (List.mem_cons_of_mem _ ht)) tail
    constructor
    · apply List.Perm.trans _ (q.symm.map List.length)
      change (r.length :: rowSizes gs).Perm (s.length :: rowSizes rest)
      rw [first.length_eq]
      exact .cons _ sizes
    · rw [pairFloor_perm q,pairFloor,pairFloor,first.length_eq,row_pair_weight sizes,cost]

theorem input_invariants {xs ys : List PrizeDisk} (p : xs.Perm ys) :
    (rowSizes (partitionCenters xs).1).Perm (rowSizes (partitionCenters ys).1) ∧
    pairFloor (partitionCenters xs).1 = pairFloor (partitionCenters ys).1 :=
  rows_invariant (partition_groups xs) (partition_filled xs)
    (partition_groups ys) (partition_filled ys)
    ((partition_perm xs).trans (p.trans (partition_perm ys).symm))

theorem center_count_perm {xs ys : List PrizeDisk} (p : xs.Perm ys) :
    centerCount xs = centerCount ys := by
  simpa [rowSizes,centerCount] using (input_invariants p).1.length_eq

theorem global_frequency_minimum {xs ys : List PrizeDisk} (p : xs.Perm ys) :
    (partitionCenters (frequencyInput xs)).2 ≤ (partitionCenters ys).2 := by
  have bound := pairFloor_lower (partitionCenters ys).1
  rw [← (input_invariants p).2,← frequency_input_cost,exact_group_cost,
    center_count_perm p] at bound
  omega

theorem optimal_input_iff (xs : List PrizeDisk) :
    (∀ ys, xs.Perm ys → (partitionCenters xs).2 ≤ (partitionCenters ys).2) ↔
      HeavyFirst (partitionCenters xs).1 := by
  have eq := frequency_input_cost xs
  have loadEq := exact_group_cost xs
  rw [← load_optimal_iff]
  constructor
  · intro best
    have a := best _ (frequency_input_perm xs).symm
    have b := replay_improves xs
    omega
  · intro h ys p
    have bound := global_frequency_minimum p
    omega

def orderPenalty : CenterRows → Nat
  | [] => 0
  | r::gs => totalWeight gs (fun s => s.length - r.length) + orderPenalty gs

theorem split_length (n : Nat) (gs : CenterRows) :
    gs.flatten.length = totalWeight gs (fun r => min n r.length) +
      totalWeight gs (fun r => r.length - n) := by
  induction gs with
  | nil => rfl
  | cons r gs ih =>
    unfold totalWeight at *
    simp only [List.flatten_cons,List.length_append,List.foldr_cons] at *
    omega

theorem load_decomposition (gs : CenterRows) :
    rowLoad gs = pairFloor gs + orderPenalty gs := by
  induction gs with
  | nil => rfl
  | cons r gs ih =>
    rw [rowLoad,pairFloor,orderPenalty,split_length r.length gs,ih]
    omega

theorem penalty_zero (gs : CenterRows) :
    orderPenalty gs = 0 ↔ HeavyFirst gs := by
  rw [← load_optimal_iff,load_decomposition]
  omega

theorem exact_replay_saving (xs : List PrizeDisk) :
    (partitionCenters xs).2 = (partitionCenters (frequencyInput xs)).2 +
      orderPenalty (partitionCenters xs).1 := by
  have e := load_decomposition (partitionCenters xs).1
  rw [exact_group_cost,← frequency_input_cost] at e
  omega

theorem penalty_swap (a b : List PrizeDisk) (gs : CenterRows) :
    orderPenalty (a::b::gs) + a.length = orderPenalty (b::a::gs) + b.length := by
  simp only [orderPenalty,totalWeight,List.foldr_cons]
  omega

theorem load_snoc (gs : CenterRows) (a : List PrizeDisk) :
    rowLoad (gs ++ [a]) = rowLoad gs + (gs.length + 1) * a.length := by
  induction gs with
  | nil => simp [rowLoad]
  | cons r gs ih =>
    simp only [List.cons_append,rowLoad,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.length_append,List.length_cons,ih]
    rw [Nat.succ_mul (gs.length + 1) a.length]
    omega

theorem reverse_load_sum (gs : CenterRows) :
    rowLoad gs + rowLoad gs.reverse = (gs.length + 1) * gs.flatten.length := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    rw [List.reverse_cons,load_snoc,List.length_reverse,rowLoad,List.length_cons,List.flatten_cons,
      List.length_append,Nat.succ_mul (gs.length + 1),Nat.mul_add]
    omega

def oppositeInput (xs : List PrizeDisk) := (partitionCenters xs).1.flatten

theorem opposite_perm (xs : List PrizeDisk) : (oppositeInput xs).Perm xs :=
  partition_perm xs

theorem opposite_rows (xs : List PrizeDisk) :
    (partitionCenters (oppositeInput xs)).1 = (partitionCenters xs).1.reverse :=
  rebuild_rows _ (partition_groups xs) (partition_filled xs)

theorem opposite_budget (xs : List PrizeDisk) :
    (partitionCenters xs).2 + (partitionCenters (oppositeInput xs)).2 +
      2 * centerCount xs = (centerCount xs + 1) * xs.length := by
  have eq := reverse_load_sum (partitionCenters xs).1
  rw [← opposite_rows,exact_group_cost,exact_group_cost,
    center_count_perm (opposite_perm xs),(partition_perm xs).length_eq] at eq
  unfold centerCount at *
  omega

theorem paired_costs {xs ys : List PrizeDisk} (p : xs.Perm ys) :
    (partitionCenters xs).2 + (partitionCenters (oppositeInput xs)).2 =
      (partitionCenters ys).2 + (partitionCenters (oppositeInput ys)).2 := by
  have a := opposite_budget xs
  have b := opposite_budget ys
  rw [center_count_perm p,p.length_eq] at a
  omega

def slowInput (xs : List PrizeDisk) := oppositeInput (frequencyInput xs)

theorem slow_perm (xs : List PrizeDisk) : (slowInput xs).Perm xs :=
  (opposite_perm _).trans (frequency_input_perm xs)

theorem global_frequency_maximum {xs ys : List PrizeDisk} (p : xs.Perm ys) :
    (partitionCenters ys).2 ≤ (partitionCenters (slowInput xs)).2 := by
  have bound := global_frequency_minimum (p.trans (opposite_perm ys).symm)
  have eq := paired_costs ((frequency_input_perm xs).trans p)
  unfold slowInput
  omega

theorem worst_input_iff (xs : List PrizeDisk) :
    (∀ ys, xs.Perm ys → (partitionCenters ys).2 ≤ (partitionCenters xs).2) ↔
      HeavyFirst (partitionCenters xs).1.reverse := by
  rw [← opposite_rows,← optimal_input_iff]
  constructor
  · intro worst ys p
    have q := (opposite_perm xs).symm.trans p
    have b := worst _ (q.trans (opposite_perm ys).symm)
    have e := paired_costs q
    omega
  · intro best ys p
    have b := best _ (((opposite_perm xs).trans p).trans (opposite_perm ys).symm)
    have e := paired_costs p
    omega

theorem distance_to_worst (xs : List PrizeDisk) :
    (partitionCenters (slowInput xs)).2 = (partitionCenters xs).2 +
      orderPenalty (partitionCenters xs).1.reverse := by
  have e := paired_costs (frequency_input_perm xs)
  have a := exact_replay_saving (oppositeInput xs)
  have b := frequency_input_cost (oppositeInput xs)
  rw [center_count_perm (opposite_perm xs),(input_invariants (opposite_perm xs)).2] at b
  rw [opposite_rows] at a
  have c := frequency_input_cost xs
  unfold slowInput
  omega

theorem realize_sizes (ns : List Nat) (gs : CenterRows) (p : ns.Perm (rowSizes gs)) :
    ∃ hs : CenterRows, hs.Perm gs ∧ rowSizes hs = ns := by
  induction ns generalizing gs with
  | nil =>
    have len := p.length_eq
    simp [rowSizes] at len
    have empty := List.length_eq_zero_iff.mp len.symm
    subst gs
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons n ns ih =>
    have mem : n ∈ rowSizes gs := p.mem_iff.mp (by simp)
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    subst n
    obtain ⟨rest,q,_⟩ := expose_member hr
    have both : (r.length::ns).Perm (r.length::rowSizes rest) :=
      p.trans (q.map List.length)
    obtain ⟨hs,hp,he⟩ := ih rest (List.Perm.cons_inv both)
    refine ⟨r::hs,(hp.cons r).trans q.symm,?_⟩
    change r.length::rowSizes hs = _
    rw [he]

theorem same_size_load (gs hs : CenterRows) (e : rowSizes gs = rowSizes hs) :
    gs.flatten.length = hs.flatten.length ∧ rowLoad gs = rowLoad hs := by
  induction gs generalizing hs with
  | nil => cases hs <;> simp_all [rowSizes]
  | cons r gs ih =>
    cases hs with
    | nil => simp [rowSizes] at e
    | cons s hs =>
      change r.length :: rowSizes gs = s.length :: rowSizes hs at e
      obtain ⟨h,t⟩ := List.cons.inj e
      obtain ⟨len,load⟩ := ih hs t
      simp only [List.flatten_cons,List.length_append,rowLoad,h,len,load,and_self]

def rowOrders {α : Type} [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k+1, gs => gs.flatMap fun r =>
      (rowOrders k (gs.erase r)).map (List.cons r)

theorem rowOrders_exact {α : Type} [DecidableEq α] (k : Nat) (gs hs : List α) (len : gs.length = k) :
    hs ∈ rowOrders k gs ↔ hs.Perm gs := by
  induction k generalizing gs hs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp len
    subst gs
    constructor
    · intro h
      simp [rowOrders] at h
      subst hs
      exact List.Perm.refl _
    · intro h
      have e := List.length_eq_zero_iff.mp h.length_eq
      simp [e,rowOrders]
  | succ k ih =>
    rw [rowOrders,List.mem_flatMap]
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp h
      have small : (gs.erase r).length = k := by
        exact Nat.succ.inj ((List.perm_cons_erase hr).length_eq.symm.trans len)
      exact (((ih _ _ small).mp ht).cons r).trans (List.perm_cons_erase hr).symm
    · intro h
      cases hs with
      | nil => have := h.length_eq; simp [len] at this
      | cons r ts =>
        have hr : r ∈ gs := h.mem_iff.mp (by simp)
        have small : (gs.erase r).length = k := by
          exact Nat.succ.inj ((List.perm_cons_erase hr).length_eq.symm.trans len)
        have tail := List.Perm.cons_inv (h.trans (List.perm_cons_erase hr))
        exact ⟨r,hr,List.mem_map.mpr ⟨ts,(ih _ _ small).mpr tail,rfl⟩⟩

def groupingCosts (xs : List PrizeDisk) :=
  let gs := (partitionCenters xs).1
  (rowOrders gs.length gs).map fun hs => rowLoad hs - gs.length

theorem groupingCosts_exact (xs : List PrizeDisk) (c : Nat) :
    c ∈ groupingCosts xs ↔ ∃ ys, xs.Perm ys ∧ (partitionCenters ys).2 = c := by
  unfold groupingCosts
  rw [List.mem_map]
  constructor
  · rintro ⟨hs,hm,rfl⟩
    have p := (rowOrders_exact _ _ _ rfl).mp hm
    have ok := groups_move p.symm (partition_groups xs)
    have full := filled_move p.symm (partition_filled xs)
    have perm : (replayRows hs).Perm xs :=
      (flat_rows_perm ((List.reverse_perm hs).trans p)).trans (partition_perm xs)
    refine ⟨replayRows hs,perm.symm,?_⟩
    have e := exact_group_cost (replayRows hs)
    rw [replay_exact _ ok full,center_count_perm perm] at e
    unfold centerCount at e
    omega
  · rintro ⟨ys,p,rfl⟩
    obtain ⟨hs,q,e⟩ := realize_sizes _ _ (input_invariants p).1.symm
    refine ⟨hs,(rowOrders_exact _ _ _ rfl).mpr q,?_⟩
    rw [(same_size_load _ _ e).2,exact_group_cost,← center_count_perm p]
    unfold centerCount
    omega

theorem cost_gap :
    let a : PrizeDisk := (⟨(1,1),1,by decide⟩,1)
    let b : PrizeDisk := (⟨(3,3),1,by decide⟩,1)
    let xs := [a,a,a,b]
    3 ∈ groupingCosts xs ∧ 4 ∉ groupingCosts xs ∧ 5 ∈ groupingCosts xs := by decide

def frequencyMass (ns : List Nat) := totalWeight ns id

def frequencyLoad : List Nat → Nat
  | [] => 0
  | n::ns => frequencyMass (n::ns) + frequencyLoad ns

theorem mass_rows (gs : CenterRows) : frequencyMass (rowSizes gs) = gs.flatten.length := by
  induction gs with
  | nil => rfl
  | cons r gs ih =>
    change r.length + frequencyMass (rowSizes gs) = _
    rw [ih,List.flatten_cons,List.length_append]

theorem load_rows (gs : CenterRows) : frequencyLoad (rowSizes gs) = rowLoad gs := by
  induction gs with
  | nil => rfl
  | cons r gs ih =>
    change frequencyMass (rowSizes (r::gs)) + frequencyLoad (rowSizes gs) = _
    rw [mass_rows,ih,List.flatten_cons,List.length_append,rowLoad]

def sparseLoads : Nat → List Nat → List Nat
  | 0, _ => [0]
  | k+1, ns =>
    let tails := (uniqueLabels ns).flatMap fun n => sparseLoads k (ns.erase n)
    (uniqueLabels tails).map (fun c => frequencyMass ns + c)

theorem sparse_exact (k : Nat) (ns : List Nat) (len : ns.length = k) (v : Nat) :
    v ∈ sparseLoads k ns ↔ ∃ ms, ms.Perm ns ∧ frequencyLoad ms = v := by
  induction k generalizing ns v with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    subst ns
    constructor
    · intro h
      simp [sparseLoads] at h
      exact ⟨[],List.Perm.refl _,h.symm⟩
    · rintro ⟨ms,p,rfl⟩
      have empty := List.length_eq_zero_iff.mp p.length_eq
      simp [empty,sparseLoads,frequencyLoad]
  | succ k ih =>
    rw [sparseLoads,List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨n,hn,tail⟩ := List.mem_flatMap.mp ((unique_mem _ _).mp hw)
      have mem := (unique_mem _ _).mp hn
      have small : (ns.erase n).length = k := by rw [List.length_erase_of_mem mem,len]; omega
      obtain ⟨ms,p,eq⟩ := (ih _ small w).mp tail
      have perm := (p.cons n).trans (List.perm_cons_erase mem).symm
      refine ⟨n::ms,perm,?_⟩
      rw [frequencyLoad,eq,show frequencyMass (n::ms) = frequencyMass ns from weight_perm perm id]
    · rintro ⟨ms,p,rfl⟩
      cases ms with
      | nil => have := p.length_eq; simp [len] at this
      | cons n ms =>
        have mem : n ∈ ns := p.mem_iff.mp (by simp)
        have small : (ns.erase n).length = k := by rw [List.length_erase_of_mem mem,len]; omega
        have tail := List.Perm.cons_inv (p.trans (List.perm_cons_erase mem))
        refine ⟨frequencyLoad ms,(unique_mem _ _).mpr (List.mem_flatMap.mpr
          ⟨n,(unique_mem _ _).mpr mem,(ih _ small _).mpr ⟨ms,tail,rfl⟩⟩),?_⟩
        rw [frequencyLoad,show frequencyMass (n::ms) = frequencyMass ns from weight_perm p id]

theorem sparse_nodup (k : Nat) (ns : List Nat) : (sparseLoads k ns).Nodup := by
  cases k with
  | zero => simp [sparseLoads]
  | succ k =>
    rw [sparseLoads]
    have shift (xs : List Nat) (nd : xs.Nodup) :
        (xs.map (fun x => frequencyMass ns + x)).Nodup := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih tail⟩
        intro h
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
        exact fresh ((Nat.add_left_cancel eq) ▸ hy)
    exact shift _ (unique_nodup _)

def sparseCosts (xs : List PrizeDisk) :=
  let ns := rowSizes (partitionCenters xs).1
  uniqueLabels ((sparseLoads ns.length ns).map (fun c => c - ns.length))

theorem sparse_costs_nodup (xs : List PrizeDisk) : (sparseCosts xs).Nodup :=
  unique_nodup _

theorem sparse_equivalent (xs : List PrizeDisk) (c : Nat) :
    c ∈ sparseCosts xs ↔ c ∈ groupingCosts xs := by
  unfold sparseCosts groupingCosts
  rw [unique_mem,List.mem_map,List.mem_map]
  generalize (partitionCenters xs).1 = gs
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨ms,p,rfl⟩ := (sparse_exact _ _ rfl _).mp hv
    obtain ⟨hs,q,eq⟩ := realize_sizes ms gs p
    refine ⟨hs,(rowOrders_exact _ _ _ rfl).mpr q,?_⟩
    rw [← eq,load_rows]
    simp [rowSizes]
  · rintro ⟨hs,hh,rfl⟩
    have q := (rowOrders_exact _ _ _ rfl).mp hh
    refine ⟨rowLoad hs,(sparse_exact _ _ rfl _).mpr
      ⟨rowSizes hs,q.map List.length,load_rows hs⟩,?_⟩
    simp [rowSizes]

theorem sparse_costs_exact (xs : List PrizeDisk) (c : Nat) :
    c ∈ sparseCosts xs ↔ ∃ ys, xs.Perm ys ∧ (partitionCenters ys).2 = c := by
  rw [sparse_equivalent,groupingCosts_exact]

theorem uniform_sparse (k n : Nat) :
    sparseLoads k (List.replicate k n) = [frequencyLoad (List.replicate k n)] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have one : uniqueLabels (List.replicate (k+1) n) = [n] := by
      clear ih
      induction k with
      | zero => simp [List.replicate_succ,uniqueLabels]
      | succ k ih =>
        rw [List.replicate_succ,uniqueLabels,ih]
        simp
    rw [sparseLoads,one,List.replicate_succ]
    simp [List.erase_cons_head,ih,uniqueLabels,frequencyLoad]

theorem occupied_distinct (gs : CenterRows) (ok : CenterGroups gs) (full : FilledRows gs) :
    gs.Nodup := by
  induction gs with
  | nil => simp
  | cons r gs ih =>
    obtain ⟨_,apart,rest⟩ := ok
    refine List.nodup_cons.mpr ⟨?_,ih rest (fun t ht => full t (List.mem_cons_of_mem _ ht))⟩
    intro hr
    cases r with
    | nil => exact full [] (by simp) rfl
    | cons a xs =>
      exact apart a (by simp) a (List.mem_flatten.mpr ⟨_,hr,by simp⟩) rfl

theorem distinct_branches {α : Type} (xs : List α) (f : α → List (List α))
    (nd : xs.Nodup) (each : ∀ a ∈ xs, (f a).Nodup) :
    (xs.flatMap fun a => (f a).map (List.cons a)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨?_,ih tail (fun a ha => each a (List.mem_cons_of_mem _ ha)),?_⟩
    · have h := each x (by simp)
      exact h.map (List.cons x) (by
        intro a b ne eq
        exact ne (List.cons.inj eq).2)
    · intro a ha b hb eq
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hb
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
      exact fresh ((List.cons.inj eq).1.symm ▸ hy)

theorem rowOrders_unique {α : Type} [DecidableEq α] (k : Nat) (gs : List α) (nd : gs.Nodup) :
    (rowOrders k gs).Nodup := by
  induction k generalizing gs with
  | zero => simp [rowOrders]
  | succ k ih =>
    rw [rowOrders]
    apply distinct_branches _ _ nd
    intro r hr
    have e := (List.perm_cons_erase hr).nodup_iff.mp nd
    exact ih _ (List.nodup_cons.mp e).2

def orderFactorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * orderFactorial n

theorem constant_mass {α : Type} (xs : List α) (v : Nat) :
    totalWeight xs (fun _ => v) = xs.length * v := by
  induction xs with
  | nil => simp [totalWeight]
  | cons a xs ih =>
    change v + totalWeight xs (fun _ => v) = _
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem rowOrders_count {α : Type} [DecidableEq α] (k : Nat) (gs : List α) (len : gs.length = k) :
    (rowOrders k gs).length = orderFactorial k := by
  induction k generalizing gs with
  | zero => rfl
  | succ k ih =>
    rw [← weight_one,rowOrders,weight_flat,orderFactorial]
    have h : gs.length * orderFactorial k = (k+1) * orderFactorial k := by rw [len]
    rw [← h,← constant_mass]
    apply weight_congr
    intro r hr
    rw [weight_one,List.length_map]
    exact ih _ (Nat.succ.inj ((List.perm_cons_erase hr).length_eq.symm.trans len))

def costMultiplicity (xs : List PrizeDisk) (c : Nat) :=
  totalWeight (groupingCosts xs) (fun v => if c = v then 1 else 0)

def costHistogram (xs : List PrizeDisk) :=
  (sparseCosts xs).map fun c => (c,costMultiplicity xs c)

theorem multiplicity_orders (xs : List PrizeDisk) (c : Nat) :
    costMultiplicity xs c =
      ((rowOrders (centerCount xs) (partitionCenters xs).1).filter
        (fun hs => decide (c = rowLoad hs - centerCount xs))).length := by
  unfold costMultiplicity groupingCosts centerCount
  rw [weight_map,← weight_one (List.filter _ _),weight_filter]
  simp

theorem multiplicity_positive (xs : List PrizeDisk) (c : Nat) :
    0 < costMultiplicity xs c ↔ ∃ ys, xs.Perm ys ∧ (partitionCenters ys).2 = c := by
  rw [← groupingCosts_exact]
  constructor
  · intro pos
    apply Classical.byContradiction
    intro miss
    have e : costMultiplicity xs c = 0 := by
      apply weight_zero
      intro v hv
      have ne : c ≠ v := fun h => miss (h.symm ▸ hv)
      simp [ne]
    omega
  · intro mem
    exact weight_positive _ (fun v => if c = v then 1 else 0) mem (by simp)

theorem indicator_once {α : Type} [DecidableEq α] (cs : List α) (nd : cs.Nodup) (v : α) (mem : v ∈ cs) :
    totalWeight cs (fun c => if c = v then 1 else 0) = 1 := by
  induction cs with
  | nil => simp at mem
  | cons x cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change (if x = v then 1 else 0) + totalWeight cs _ = 1
    by_cases h : x = v
    · subst x
      rw [weight_zero cs (by
        intro a ha
        have ne : a ≠ v := fun e => fresh (e ▸ ha)
        simp [ne])]
      simp
    · rw [ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm h))]
      simp [h]

theorem histogram_total (xs : List PrizeDisk) :
    totalWeight (costHistogram xs) Prod.snd = orderFactorial (centerCount xs) := by
  rw [costHistogram,weight_map]
  change totalWeight (sparseCosts xs) (fun c => costMultiplicity xs c) = _
  unfold costMultiplicity
  rw [weight_exchange _ _ (fun c v => if c = v then 1 else 0)]
  have mass : (groupingCosts xs).length = orderFactorial (centerCount xs) := by
    unfold groupingCosts
    rw [List.length_map,rowOrders_count _ _ rfl]
    rfl
  rw [← mass,← weight_one]
  apply weight_congr
  intro v hv
  exact indicator_once _ (sparse_costs_nodup xs) v ((sparse_equivalent xs v).mpr hv)

theorem histogram_example :
    let a : PrizeDisk := (⟨(1,1),1,by decide⟩,1)
    let b : PrizeDisk := (⟨(3,3),1,by decide⟩,1)
    let c : PrizeDisk := (⟨(1,3),1,by decide⟩,1)
    let xs := [a,a,b,b,c]
    costMultiplicity xs 6 = 2 ∧ costMultiplicity xs 7 = 2 ∧ costMultiplicity xs 8 = 2 := by
  decide

def discoveryOrders (xs : List PrizeDisk) :=
  rowOrders (centerCount xs) (partitionCenters xs).1

def discoveryCost (xs : List PrizeDisk) (gs : CenterRows) :=
  rowLoad gs - centerCount xs

def mirrorBudget (xs : List PrizeDisk) :=
  (centerCount xs + 1) * xs.length - 2 * centerCount xs

theorem order_member (xs : List PrizeDisk) (gs : CenterRows) :
    gs ∈ discoveryOrders xs ↔ gs.Perm (partitionCenters xs).1 :=
  rowOrders_exact _ _ _ rfl

theorem reverse_orders (xs : List PrizeDisk) :
    (discoveryOrders xs).Perm ((discoveryOrders xs).map List.reverse) := by
  have nd : (discoveryOrders xs).Nodup :=
    rowOrders_unique _ _ (occupied_distinct _ (partition_groups xs) (partition_filled xs))
  have sub : discoveryOrders xs ⊆ (discoveryOrders xs).map List.reverse := by
    intro gs h
    have p := (List.reverse_perm gs).trans ((order_member xs gs).mp h)
    exact List.mem_map.mpr ⟨gs.reverse,(order_member _ _).mpr p,List.reverse_reverse _⟩
  rcases capacity_cases nd _ sub with lt | perm
  · rw [List.length_map] at lt
    exact False.elim (Nat.lt_irrefl _ lt)
  · exact perm

theorem occupied_load (gs : CenterRows) (ok : CenterGroups gs) (full : FilledRows gs) :
    gs.length ≤ rowLoad gs := by
  have e := exact_group_cost (replayRows gs)
  unfold centerCount at e
  rw [replay_exact _ ok full] at e
  omega

theorem mirror_pair (xs : List PrizeDisk) {gs : CenterRows} (h : gs ∈ discoveryOrders xs) :
    discoveryCost xs gs + discoveryCost xs gs.reverse = mirrorBudget xs := by
  have p := (order_member _ _).mp h
  have q := (List.reverse_perm gs).trans p
  have lower {rs : CenterRows} (e : rs.Perm (partitionCenters xs).1) :
      centerCount xs ≤ rowLoad rs := by
    have b := occupied_load rs (groups_move e.symm (partition_groups xs))
      (filled_move e.symm (partition_filled xs))
    rw [e.length_eq] at b
    exact b
  have a := lower p
  have b := lower q
  have eq := reverse_load_sum gs
  have len : gs.length = centerCount xs := p.length_eq
  rw [len,((flat_rows_perm p).trans (partition_perm xs)).length_eq] at eq
  unfold discoveryCost mirrorBudget
  omega

theorem mirror_weight (xs : List PrizeDisk) (f : Nat → Nat) :
    totalWeight (groupingCosts xs) f =
      totalWeight (discoveryOrders xs) (fun gs => f (discoveryCost xs gs.reverse)) := by
  change totalWeight ((discoveryOrders xs).map (discoveryCost xs)) f = _
  rw [weight_map,weight_perm (reverse_orders xs),weight_map]

theorem histogram_symmetry (xs : List PrizeDisk) (c d : Nat)
    (pair : c + d = mirrorBudget xs) :
    costMultiplicity xs c = costMultiplicity xs d := by
  unfold costMultiplicity
  rw [mirror_weight]
  change _ = totalWeight ((discoveryOrders xs).map (discoveryCost xs)) _
  rw [weight_map]
  apply weight_congr
  intro gs h
  have e := mirror_pair xs h
  have iffEq : c = discoveryCost xs gs.reverse ↔ d = discoveryCost xs gs := by omega
  simp only [iffEq]

theorem reflected_attainable (xs : List PrizeDisk) (c d : Nat)
    (pair : c + d = mirrorBudget xs) :
    c ∈ sparseCosts xs ↔ d ∈ sparseCosts xs := by
  rw [sparse_costs_exact,sparse_costs_exact,← multiplicity_positive,
    ← multiplicity_positive,histogram_symmetry xs c d pair]

theorem uniform_order_mean (xs : List PrizeDisk) :
    2 * totalWeight (groupingCosts xs) id =
      orderFactorial (centerCount xs) * mirrorBudget xs := by
  have forward : totalWeight (groupingCosts xs) id =
      totalWeight (discoveryOrders xs) (discoveryCost xs) :=
    weight_map (discoveryOrders xs) (discoveryCost xs) id
  have backward := mirror_weight xs id
  have count : (discoveryOrders xs).length = orderFactorial (centerCount xs) :=
    rowOrders_count _ _ rfl
  calc
    _ = totalWeight (discoveryOrders xs) (discoveryCost xs) +
        totalWeight (discoveryOrders xs) (fun gs => discoveryCost xs gs.reverse) := by
          simp only [id_eq] at backward
          omega
    _ = totalWeight (discoveryOrders xs) (fun _ => mirrorBudget xs) := by
          rw [← weight_add]
          apply weight_congr
          intro gs h
          exact mirror_pair xs h
    _ = _ := by rw [constant_mass,count]

theorem extrema_budget (xs : List PrizeDisk) :
    (partitionCenters (frequencyInput xs)).2 + (partitionCenters (slowInput xs)).2 =
      mirrorBudget xs := by
  have b := opposite_budget (frequencyInput xs)
  rw [center_count_perm (frequency_input_perm xs),(frequency_input_perm xs).length_eq] at b
  unfold slowInput mirrorBudget
  omega

theorem extreme_multiplicity (xs : List PrizeDisk) :
    costMultiplicity xs (partitionCenters (frequencyInput xs)).2 =
      costMultiplicity xs (partitionCenters (slowInput xs)).2 :=
  histogram_symmetry xs _ _ (extrema_budget xs)

theorem first_row_keeps (xs : List PrizeDisk) (x : PrizeDisk) :
    ∃ r rs, (partitionCenters (xs ++ [x])).1 = r::rs ∧ x ∈ r := by
  induction xs with
  | nil => exact ⟨[x],[],rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨r,rs,e,h⟩ := ih
    change ∃ t ts, (placeDisk a (partitionCenters (xs ++ [x])).1).1 = t::ts ∧ x ∈ t
    rw [e]
    cases r with
    | nil => simp at h
    | cons b bs =>
      rw [placeDisk]
      split
      · exact ⟨_,_,rfl,List.mem_cons_of_mem _ h⟩
      · exact ⟨_,_,rfl,h⟩

theorem two_row_lengths (a b : List PrizeDisk) (ok : CenterGroups [a,b])
    (full : FilledRows [a,b]) (xs : List PrizeDisk) (x : PrizeDisk)
    (p : (xs ++ [x]).Perm (a ++ b)) (ha : x ∈ a) :
    rowSizes (partitionCenters (xs ++ [x])).1 = [a.length,b.length] := by
  obtain ⟨r,rs,e,h⟩ := first_row_keeps xs x
  have good := partition_groups (xs ++ [x])
  have filled := partition_filled (xs ++ [x])
  have q : (partitionCenters (xs ++ [x])).1.flatten.Perm [a,b].flatten := by
    simpa using (partition_perm _).trans p
  rw [e] at good filled q ⊢
  have sizes := (rows_invariant good filled ok full q).1
  have first := q.filter (fun y => decide (diskKey x = diskKey y))
  rw [(isolate_center good h).1,(isolate_center ok ha).1] at first
  change (r.length::rowSizes rs).Perm [a.length,b.length] at sizes
  rw [first.length_eq] at sizes
  have tail := List.Perm.cons_inv sizes
  have len := tail.length_eq
  cases rs with
  | nil => simp [rowSizes] at len
  | cons t ts =>
    simp [rowSizes] at len
    subst ts
    have ht : t.length ∈ [b.length] := tail.mem_iff.mp (by simp [rowSizes])
    simp at ht
    simp [rowSizes,first.length_eq,ht]

def twoTests (m n : Nat) := m + 2*n - 2

theorem two_row_tests (a b : List PrizeDisk) (ok : CenterGroups [a,b])
    (full : FilledRows [a,b]) (xs : List PrizeDisk) (x : PrizeDisk)
    (p : (xs ++ [x]).Perm (a ++ b)) (ha : x ∈ a) :
    (partitionCenters (xs ++ [x])).2 = twoTests a.length b.length := by
  have sizes := two_row_lengths a b ok full xs x p ha
  have load := (same_size_load _ [a,b] sizes).2
  rw [exact_group_cost] at load
  have count := congrArg List.length sizes
  simp only [rowSizes,List.length_map,List.length_cons,List.length_nil] at count
  unfold centerCount at load
  simp only [rowLoad,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil] at load
  unfold twoTests
  omega

def firstTicket (a b : List PrizeDisk) (x : PrizeDisk) :=
  if x ∈ a then twoTests a.length b.length else twoTests b.length a.length

theorem ticket_correct (a b : List PrizeDisk) (ok : CenterGroups [a,b])
    (full : FilledRows [a,b]) (xs : List PrizeDisk) (x : PrizeDisk)
    (p : (xs ++ [x]).Perm (a ++ b)) :
    (partitionCenters (xs ++ [x])).2 = firstTicket a b x := by
  unfold firstTicket
  split
  · next ha => exact two_row_tests a b ok full xs x p ha
  · next ha =>
      have mem : x ∈ a ++ b := p.mem_iff.mp (by simp)
      have hb := (List.mem_append.mp mem).resolve_left ha
      have swap : [a,b].Perm [b,a] := List.Perm.swap _ _ _
      exact two_row_tests b a (groups_move swap ok) (filled_move swap full) xs x
        (p.trans List.perm_append_comm) hb

def ticketMass (m n : Nat) := m * twoTests m n + n * twoTests n m

theorem ticket_mass (a b : List PrizeDisk) (ok : CenterGroups [a,b]) :
    totalWeight (a ++ b) (firstTicket a b) = ticketMass a.length b.length := by
  have left : totalWeight a (firstTicket a b) = a.length * twoTests a.length b.length := by
    rw [← constant_mass]
    apply weight_congr
    intro x hx
    simp [firstTicket,hx]
  have right : totalWeight b (firstTicket a b) = b.length * twoTests b.length a.length := by
    rw [← constant_mass]
    apply weight_congr
    intro x hx
    have absent : x ∉ a := fun h => ok.2.1 x h x (by simp [hx]) rfl
    simp [firstTicket,absent]
  rw [weight_append,left,right,ticketMass]

theorem ticket_gap (n d : Nat) (pos : 0 < n) :
    2 * ticketMass (n+d) n + d*d =
      (n+d+n) * (twoTests (n+d) n + twoTests n (n+d)) := by
  have e : twoTests n (n+d) = twoTests (n+d) n + d := by unfold twoTests; omega
  unfold ticketMass
  rw [e]
  simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]
  omega

theorem ticket_strict (n d : Nat) (pos : 0 < n) (gap : 0 < d) :
    2 * ticketMass (n+d) n <
      (n+d+n) * (twoTests (n+d) n + twoTests n (n+d)) := by
  rw [← ticket_gap n d pos]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos gap gap)

theorem ticket_example : ticketMass 3 1 = 14 ∧ twoTests 3 1 + twoTests 1 3 = 8 := by decide

theorem scale_total {α : Type} (xs : List α) (w : α → Nat) (k : Nat) :
    totalWeight xs (fun x => k * w x) = k * totalWeight xs w := by
  induction xs with
  | nil => simp [totalWeight]
  | cons a xs ih =>
    change k * w a + totalWeight xs (fun x => k * w x) = k * (w a + totalWeight xs w)
    rw [ih,Nat.mul_add]

theorem first_order_mass {α : Type} [DecidableEq α] (xs : List α) (k : Nat)
    (len : xs.length = k+1) (f : List α → Nat) (w : α → Nat)
    (first : ∀ a ts, (a::ts).Perm xs → f (a::ts) = w a) :
    totalWeight (rowOrders (k+1) xs) f = orderFactorial k * totalWeight xs w := by
  rw [rowOrders,weight_flat,← scale_total]
  apply weight_congr
  intro a ha
  have small : (xs.erase a).length = k := by rw [List.length_erase_of_mem ha,len]; omega
  rw [weight_map,← rowOrders_count k (xs.erase a) small,← constant_mass]
  apply weight_congr
  intro ts ht
  exact first a ts ((((rowOrders_exact _ _ _ small).mp ht).cons a).trans
    (List.perm_cons_erase ha).symm)

abbrev Ticket := Nat × PrizeDisk

def labelFrom : Nat → List PrizeDisk → List Ticket
  | _, [] => []
  | i, a::xs => (i,a)::labelFrom (i+1) xs

theorem label_values (i : Nat) (xs : List PrizeDisk) :
    (labelFrom i xs).map Prod.snd = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp [labelFrom,ih]

theorem label_length (i : Nat) (xs : List PrizeDisk) :
    (labelFrom i xs).length = xs.length := by
  simpa using congrArg List.length (label_values i xs)

theorem label_lower (i : Nat) (xs : List PrizeDisk) (t : Ticket) (h : t ∈ labelFrom i xs) :
    i ≤ t.1 := by
  induction xs generalizing i with
  | nil => simp [labelFrom] at h
  | cons a xs ih =>
    rw [labelFrom,List.mem_cons] at h
    rcases h with rfl | m
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih _ m)

theorem labels_distinct (i : Nat) (xs : List PrizeDisk) : (labelFrom i xs).Nodup := by
  induction xs generalizing i with
  | nil => simp [labelFrom]
  | cons a xs ih =>
    rw [labelFrom,List.nodup_cons]
    exact ⟨fun h => Nat.not_succ_le_self i (label_lower (i+1) xs (i,a) h),ih _⟩

def ticketOrders (xs : List PrizeDisk) := rowOrders xs.length (labelFrom 0 xs)

theorem ticket_orders_exact (xs : List PrizeDisk) (ts : List Ticket) :
    ts ∈ ticketOrders xs ↔ ts.Perm (labelFrom 0 xs) :=
  rowOrders_exact _ _ _ (label_length _ _)

theorem ticket_orders_unique (xs : List PrizeDisk) : (ticketOrders xs).Nodup :=
  rowOrders_unique _ _ (labels_distinct _ _)

theorem ticket_orders_count (xs : List PrizeDisk) :
    (ticketOrders xs).length = orderFactorial xs.length :=
  rowOrders_count _ _ (label_length _ _)

def scanTickets (ts : List Ticket) := (partitionCenters (ts.map Prod.snd).reverse).2

theorem shuffle_mass (a b : List PrizeDisk) (ok : CenterGroups [a,b])
    (full : FilledRows [a,b]) :
    totalWeight (ticketOrders (a ++ b)) scanTickets =
      orderFactorial ((a ++ b).length - 1) * ticketMass a.length b.length := by
  have pos : 0 < (a ++ b).length := by
    have ne := full a (by simp)
    cases a with
    | nil => exact False.elim (ne rfl)
    | cons x xs => simp
  let k := (a ++ b).length - 1
  have len : (a ++ b).length = k+1 := by unfold k; omega
  have eq : ticketOrders (a ++ b) = rowOrders (k+1) (labelFrom 0 (a ++ b)) :=
    congrArg (fun n => rowOrders n (labelFrom 0 (a ++ b))) len
  rw [eq,first_order_mass _ k ((label_length _ _).trans len) scanTickets
    (fun t => firstTicket a b t.2)]
  · rw [← weight_map _ Prod.snd (firstTicket a b),label_values,ticket_mass a b ok]
  · intro t ts p
    have perm := (List.reverse_perm ((t::ts).map Prod.snd)).trans (p.map Prod.snd)
    rw [label_values,List.map_cons,List.reverse_cons] at perm
    simp only [scanTickets,List.map_cons,List.reverse_cons]
    exact ticket_correct a b ok full _ _ perm

theorem shuffle_example :
    let a : PrizeDisk := (⟨(1,1),1,by decide⟩,1)
    let b : PrizeDisk := (⟨(3,3),1,by decide⟩,1)
    let orders := ticketOrders [a,a,a,b]
    orders.length = 24 ∧ totalWeight orders scanTickets = 84 := by decide

def firstEligible {α : Type} (p : α → Bool) (w : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => if p x then w x else firstEligible p w xs

def eligibleMass {α : Type} (xs : List α) (p : α → Bool) (w : α → Nat) :=
  totalWeight xs (fun x => if p x then w x else 0)

def eligibleCount {α : Type} (xs : List α) (p : α → Bool) :=
  eligibleMass xs p (fun _ => 1)

theorem ignore_head {α : Type} [DecidableEq α] (xs : List α) (p : α → Bool)
    (w : α → Nat) (x : α) (mem : x ∈ xs) (miss : p x = false) :
    eligibleMass xs p w = eligibleMass (xs.erase x) p w := by
  unfold eligibleMass
  rw [weight_perm (List.perm_cons_erase mem)]
  simp [totalWeight,miss]

theorem race_balance {α : Type} (xs : List α) (p : α → Bool) (w : α → Nat) :
    totalWeight xs (fun x => if p x then eligibleCount xs p * w x else eligibleMass xs p w) =
      xs.length * eligibleMass xs p w := by
  let m := eligibleCount xs p
  let t := eligibleMass xs p w
  let f := fun x => if p x then m * w x else t
  let g := fun x => if p x then 1 else 0
  let h := fun x => if p x then w x else 0
  have e : totalWeight xs (fun x => f x + t * g x) =
      totalWeight xs (fun x => t + m * h x) := by
    apply weight_congr
    intro x _
    cases hx : p x <;> simp [f,g,h,hx,Nat.add_comm]
  rw [weight_add,weight_add,scale_total,scale_total,constant_mass] at e
  change totalWeight xs f + t * m = xs.length * t + m * t at e
  rw [Nat.mul_comm m t] at e
  exact Nat.add_right_cancel e

theorem first_eligible_mass {α : Type} [DecidableEq α] (k : Nat) (xs : List α)
    (len : xs.length = k) (p : α → Bool) (w : α → Nat) :
    eligibleCount xs p * totalWeight (rowOrders k xs) (firstEligible p w) =
      orderFactorial k * eligibleMass xs p w := by
  induction k generalizing xs with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    subst xs
    rfl
  | succ k ih =>
    let m := eligibleCount xs p
    let t := eligibleMass xs p w
    let f := fun x => if p x then m * w x else t
    rw [rowOrders,weight_flat,← scale_total]
    calc
      _ = totalWeight xs (fun x => orderFactorial k * f x) := by
        apply weight_congr
        intro x mem
        have small : (xs.erase x).length = k := by
          rw [List.length_erase_of_mem mem,len]
          omega
        rw [weight_map]
        cases hx : p x with
        | false =>
          have count : eligibleCount xs p = eligibleCount (xs.erase x) p :=
            ignore_head xs p _ x mem hx
          simp only [firstEligible,hx,Bool.false_eq_true,if_false,f,t]
          rw [count,ih _ small,ignore_head xs p w x mem hx]
        | true =>
          simp only [firstEligible,hx,if_true,f,m]
          rw [constant_mass,rowOrders_count _ _ small]
          exact Nat.mul_left_comm _ _ _
      _ = _ := by
        rw [scale_total]
        have balance : totalWeight xs f = xs.length * t := race_balance xs p w
        rw [balance,len,orderFactorial,Nat.mul_left_comm,Nat.mul_assoc]

def raceWins (xs : List PrizeDisk) (p : PrizeDisk → Bool) (w : PrizeDisk → Nat) :=
  totalWeight (ticketOrders xs) (firstEligible (fun t => p t.2) (fun t => w t.2))

theorem label_mass (xs : List PrizeDisk) (p : PrizeDisk → Bool) (w : PrizeDisk → Nat) :
    eligibleMass (labelFrom 0 xs) (fun t => p t.2) (fun t => w t.2) = eligibleMass xs p w := by
  unfold eligibleMass
  rw [← weight_map _ Prod.snd (fun a => if p a then w a else 0),label_values]

theorem race_exact (xs : List PrizeDisk) (p : PrizeDisk → Bool) (w : PrizeDisk → Nat) :
    eligibleCount xs p * raceWins xs p w = orderFactorial xs.length * eligibleMass xs p w := by
  have e := first_eligible_mass _ _ (label_length 0 xs) (fun t => p t.2) (fun t => w t.2)
  have cnt : eligibleCount (labelFrom 0 xs) (fun t => p t.2) = eligibleCount xs p :=
    label_mass xs p (fun _ => 1)
  rw [cnt,label_mass] at e
  exact e

def centerRace (a b : PrizeDisk) (x : PrizeDisk) :=
  decide (diskKey x = diskKey a ∨ diskKey x = diskKey b)

def centerHit (a x : PrizeDisk) := if diskKey x = diskKey a then 1 else 0

theorem pair_race (xs : List PrizeDisk) (a b : PrizeDisk) :
    eligibleCount xs (centerRace a b) * raceWins xs (centerRace a b) (centerHit a) =
      orderFactorial xs.length * totalWeight xs (centerHit a) := by
  rw [race_exact]
  apply congrArg (orderFactorial xs.length * ·)
  apply weight_congr
  intro x _
  by_cases h : diskKey x = diskKey a <;> simp [centerHit,centerRace,h]

theorem outsider_example :
    let a : PrizeDisk := (⟨(1,1),1,by decide⟩,1)
    let b : PrizeDisk := (⟨(3,3),1,by decide⟩,1)
    let c : PrizeDisk := (⟨(1,3),1,by decide⟩,1)
    raceWins [a,b,a,c] (centerRace a b) (centerHit a) = 16 := by decide

theorem first_prefix {α : Type} (p : α → Bool) (w : α → Nat) (pre xs ys : List α)
    (eq : firstEligible p w xs = firstEligible p w ys) :
    firstEligible p w (pre ++ xs) = firstEligible p w (pre ++ ys) := by
  induction pre with
  | nil => exact eq
  | cons a pre ih => simp only [List.cons_append,firstEligible,ih]

theorem skip_ineligible {α : Type} (p : α → Bool) (w : α → Nat) (pre xs : List α)
    (miss : ∀ a ∈ pre, p a = false) :
    firstEligible p w (pre ++ xs) = firstEligible p w xs := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have tail := ih (fun b hb => miss b (List.mem_cons_of_mem _ hb))
    simp [firstEligible,miss a (by simp),tail]

def precedesCenter (xs : List PrizeDisk) (a b : PrizeDisk) :=
  firstEligible (centerRace a b) (centerHit a) xs

theorem place_precedence (a b x : PrizeDisk) (gs : CenterRows) :
    precedesCenter (placeDisk x gs).1.flatten a b =
      precedesCenter (gs.flatten ++ [x]) a b := by
  unfold precedesCenter
  induction gs with
  | nil => rfl
  | cons row gs ih =>
    cases row with
    | nil => simpa [placeDisk] using ih
    | cons y ys =>
      rw [placeDisk]
      split
      · rename_i same
        have flag : centerRace a b x = centerRace a b y := by simp [centerRace,same]
        have score : centerHit a x = centerHit a y := by simp [centerHit,same]
        simp only [List.flatten_cons,List.cons_append,firstEligible,flag,score]
        cases h : centerRace a b y with
        | true => simp
        | false =>
          have miss : firstEligible (centerRace a b) (centerHit a) [x] =
              firstEligible (centerRace a b) (centerHit a) [] := by
            simp [firstEligible,flag,h]
          have e := first_prefix _ _ (ys ++ gs.flatten) _ _ miss
          simpa using e.symm
      · simp only [List.flatten_cons,List.append_assoc]
        exact first_prefix _ _ _ _ _ ih

theorem partition_precedence (xs : List PrizeDisk) (a b : PrizeDisk) :
    precedesCenter (partitionCenters xs).1.flatten a b = precedesCenter xs.reverse a b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    change precedesCenter (placeDisk x (partitionCenters xs).1).1.flatten a b = _
    rw [place_precedence,List.reverse_cons]
    by_cases hit : ∃ t ∈ xs, centerRace a b t = true
    · obtain ⟨t,ht,yes⟩ := hit
      have stable (us : List PrizeDisk) (mem : t ∈ us) :
          precedesCenter (us ++ [x]) a b = precedesCenter us a b := by
        induction us with
        | nil => simp at mem
        | cons z zs hz =>
          by_cases h : centerRace a b z = true
          · simp [precedesCenter,firstEligible,h]
          · have m := (List.mem_cons.mp mem).resolve_left (fun e => h (e ▸ yes))
            unfold precedesCenter at *
            simp [firstEligible,h,hz m]
      rw [stable _ ((partition_perm xs).mem_iff.mpr ht),stable _ (List.mem_reverse.mpr ht),ih]
    · have miss (us : List PrizeDisk) (p : us.Perm xs) :
          precedesCenter (us ++ [x]) a b = precedesCenter [x] a b := by
        apply skip_ineligible
        intro z hz
        cases e : centerRace a b z with
        | false => rfl
        | true => exact False.elim (hit ⟨z,p.mem_iff.mp hz,e⟩)
      rw [miss _ (partition_perm xs),miss _ (List.reverse_perm xs)]

def rowBill (scan : List PrizeDisk) (row : List PrizeDisk) (records : List PrizeDisk) :=
  match row with
  | [] => 0
  | a::_ => totalWeight records (precedesCenter scan a)

def discoveryBill (scan : List PrizeDisk) (gs : CenterRows) :=
  totalWeight gs (fun r => rowBill scan r gs.flatten)

theorem tail_bill (r : List PrizeDisk) (gs : CenterRows) (same : OneCenter r) (apart : ApartCenters r gs.flatten)
    (t : List PrizeDisk) (ht : t ∈ gs) :
    rowBill (r ++ gs.flatten) t (r ++ gs.flatten) = rowBill gs.flatten t gs.flatten := by
  cases t with
  | nil => rfl
  | cons a ts =>
    have ha : a ∈ gs.flatten := List.mem_flatten.mpr ⟨_,ht,by simp⟩
    simp only [rowBill]
    rw [weight_append]
    have zero : totalWeight r (precedesCenter (r ++ gs.flatten) a) = 0 := by
      apply weight_zero
      intro b hb
      cases r with
      | nil => simp at hb
      | cons x xs =>
        have ne := apart x (by simp) a ha
        have eq := same x (by simp) b hb
        have flag : centerRace a b x = true := by simp [centerRace,eq]
        simp [precedesCenter,firstEligible,flag,centerHit,ne]
    rw [zero,Nat.zero_add]
    apply weight_congr
    intro b hb
    apply skip_ineligible
    intro x hx
    simp [centerRace,apart x hx a ha,apart x hx b hb]

theorem grouped_bill (gs : CenterRows) (ok : CenterGroups gs) (full : FilledRows gs) :
    discoveryBill gs.flatten gs = rowLoad gs := by
  induction gs with
  | nil => rfl
  | cons r gs ih =>
    obtain ⟨same,apart,rest⟩ := ok
    have tail := ih rest (fun t ht => full t (List.mem_cons_of_mem _ ht))
    have head : rowBill (r ++ gs.flatten) r (r ++ gs.flatten) =
        r.length + gs.flatten.length := by
      cases r with
      | nil => exact False.elim (full [] (by simp) rfl)
      | cons a rs =>
        rw [← List.length_append,← weight_one]
        apply weight_congr
        intro b _
        simp [precedesCenter,firstEligible,centerRace,centerHit]
    have eq := weight_congr gs (tail_bill r gs same apart)
    unfold discoveryBill totalWeight at *
    simp only [List.flatten_cons,List.foldr_cons,rowLoad,head,eq,tail]

theorem comparison_decomposition (xs : List PrizeDisk) :
    discoveryBill xs.reverse (partitionCenters xs).1 =
      (partitionCenters xs).2 + centerCount xs := by
  rw [← exact_group_cost,← grouped_bill _ (partition_groups xs) (partition_filled xs)]
  apply weight_congr
  intro r _
  cases r with
  | nil => rfl
  | cons a rs =>
    apply weight_congr
    intro b _
    exact (partition_precedence xs a b).symm

def spokes : CenterRows → List PrizeDisk
  | [] => []
  | []::gs => spokes gs
  | (a::_)::gs => a::spokes gs

theorem spokes_subset (gs : CenterRows) : spokes gs ⊆ gs.flatten := by
  induction gs with
  | nil => exact fun _ h => h
  | cons r gs ih =>
    cases r with
    | nil => simpa [spokes] using ih
    | cons a rs =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | m
      · simp
      · exact List.mem_append.mpr (Or.inr (ih m))

theorem spokes_keys (gs : CenterRows) (ok : CenterGroups gs) :
    ((spokes gs).map diskKey).Nodup ∧ gs.flatten.map diskKey ⊆ (spokes gs).map diskKey := by
  induction gs with
  | nil => simp [spokes]
  | cons r gs ih =>
    obtain ⟨same,apart,rest⟩ := ok
    obtain ⟨nd,sub⟩ := ih rest
    cases r with
    | nil => simpa [spokes] using And.intro nd sub
    | cons a rs =>
      rw [spokes,List.map_cons]
      constructor
      · refine List.nodup_cons.mpr ⟨?_,nd⟩
        intro h
        obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
        exact apart a (by simp) b (spokes_subset gs hb) eq.symm
      · intro key h
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        rcases List.mem_append.mp hb with m | m
        · exact List.mem_cons.mpr (Or.inl (same b m a (by simp)))
        · exact List.mem_cons.mpr (Or.inr (sub (List.mem_map_of_mem m)))

def anchors (xs : List PrizeDisk) := spokes (partitionCenters xs).1

theorem anchor_keys (xs : List PrizeDisk) :
    ((anchors xs).map diskKey).Nodup ∧
    ∀ k, k ∈ (anchors xs).map diskKey ↔ k ∈ xs.map diskKey := by
  obtain ⟨nd,sub⟩ := spokes_keys _ (partition_groups xs)
  refine ⟨nd,fun k => ⟨?_,fun h => sub (((partition_perm xs).map diskKey).mem_iff.mpr h)⟩⟩
  intro h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem ((partition_perm xs).mem_iff.mp (spokes_subset _ ha))

theorem anchor_perm {xs ys : List PrizeDisk} (p : xs.Perm ys) :
    ((anchors xs).map diskKey).Perm ((anchors ys).map diskKey) := by
  obtain ⟨nx,hx⟩ := anchor_keys xs
  obtain ⟨ny,hy⟩ := anchor_keys ys
  have eq (k) := (hx k).trans (((p.map diskKey).mem_iff).trans (hy k).symm)
  rcases capacity_cases nx _ (fun k h => (eq k).mp h) with lt | perm
  · rcases capacity_cases ny _ (fun k h => (eq k).mpr h) with gt | perm
    · omega
    · exact perm.symm
  · exact perm

theorem spoke_weight (gs : CenterRows) (scan records : List PrizeDisk) :
    totalWeight gs (fun r => rowBill scan r records) =
    totalWeight (spokes gs) (fun a => totalWeight records (precedesCenter scan a)) := by
  induction gs with
  | nil => rfl
  | cons r gs ih =>
    cases r with
    | nil =>
      change 0 + totalWeight gs (fun r => rowBill scan r records) = _
      rw [Nat.zero_add]
      exact ih
    | cons a rs => exact congrArg (totalWeight records (precedesCenter scan a) + ·) ih

def keyRaceScore (scan : List PrizeDisk) (k : FractionCenter) (b : PrizeDisk) :=
  firstEligible (fun x => decide (diskKey x = k ∨ diskKey x = diskKey b))
    (fun x => if diskKey x = k then 1 else 0) scan

theorem fixed_bill {xs ys : List PrizeDisk} (p : ys.Perm xs) :
    (partitionCenters ys).2 + centerCount xs =
    totalWeight (anchors xs) (fun a => totalWeight xs (precedesCenter ys.reverse a)) := by
  rw [← center_count_perm p,← comparison_decomposition,discoveryBill,spoke_weight]
  have e := weight_perm (anchor_perm p) (fun k => totalWeight xs (keyRaceScore ys.reverse k))
  rw [weight_map,weight_map] at e
  apply Eq.trans _ e
  apply weight_congr
  intro a _
  exact weight_perm ((partition_perm ys).trans p) (precedesCenter ys.reverse a)

theorem ticket_bill (xs : List PrizeDisk) (ts : List Ticket) (h : ts ∈ ticketOrders xs) :
    scanTickets ts + centerCount xs =
    totalWeight (anchors xs) (fun a => totalWeight xs (precedesCenter (ts.map Prod.snd) a)) := by
  have p := ((ticket_orders_exact xs ts).mp h).map Prod.snd
  rw [label_values] at p
  have e := fixed_bill ((List.reverse_perm _).trans p)
  rw [List.reverse_reverse] at e
  exact e

def pairMass (xs : List PrizeDisk) (a b : PrizeDisk) :=
  orderFactorial xs.length * totalWeight xs (centerHit a) / eligibleCount xs (centerRace a b)

theorem pairMass_exact (xs : List PrizeDisk) (a b : PrizeDisk) (hb : b ∈ xs) :
    totalWeight (ticketOrders xs) (fun ts => precedesCenter (ts.map Prod.snd) a b) =
      pairMass xs a b := by
  have pos : 0 < eligibleCount xs (centerRace a b) := by
    unfold eligibleCount eligibleMass
    exact weight_positive _ _ hb (by simp [centerRace])
  rw [pairMass,← pair_race,Nat.mul_div_cancel_left _ pos]
  unfold raceWins
  apply weight_congr
  intro ts mem
  clear hb pos mem
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold precedesCenter at *
    simp only [List.map_cons,firstEligible,ih]

def shuffleTotal (xs : List PrizeDisk) :=
  totalWeight (anchors xs) (fun a => totalWeight xs (pairMass xs a)) -
    orderFactorial xs.length * centerCount xs

theorem shuffleTotal_exact (xs : List PrizeDisk) :
    shuffleTotal xs = totalWeight (ticketOrders xs) scanTickets := by
  have e := weight_congr (ticketOrders xs) (ticket_bill xs)
  rw [weight_add,constant_mass,ticket_orders_count,
    weight_exchange (ticketOrders xs) _ (fun ts a => totalWeight xs (precedesCenter (ts.map Prod.snd) a))] at e
  have inner (a : PrizeDisk) :
      totalWeight (ticketOrders xs) (fun ts => totalWeight xs (precedesCenter (ts.map Prod.snd) a)) =
        totalWeight xs (pairMass xs a) := by
    rw [weight_exchange (ticketOrders xs) _ (fun ts b => precedesCenter (ts.map Prod.snd) a b)]
    exact weight_congr xs (pairMass_exact xs a)
  unfold shuffleTotal
  simp only [inner] at e
  omega

theorem three_center_mass :
    let a : PrizeDisk := (⟨(1,1),1,by decide⟩,1)
    let b : PrizeDisk := (⟨(3,3),1,by decide⟩,1)
    let c : PrizeDisk := (⟨(1,3),1,by decide⟩,1)
    shuffleTotal [a,b,a,c] = 112 := by decide

def centerFreq (xs : List PrizeDisk) (a : PrizeDisk) := totalWeight xs (centerHit a)

theorem one_anchor (xs : List PrizeDisk) (x : PrizeDisk) (hx : x ∈ xs) :
    totalWeight (anchors xs) (fun a => centerHit a x) = 1 := by
  obtain ⟨nd,keys⟩ := anchor_keys xs
  have eq := indicator_once _ nd (diskKey x) ((keys _).mpr (List.mem_map_of_mem hx))
  rw [weight_map] at eq
  simpa only [centerHit,eq_comm] using eq

theorem anchor_sum (xs : List PrizeDisk) (w : PrizeDisk → Nat)
    (same : ∀ a b, diskKey a = diskKey b → w a = w b) :
    totalWeight xs w = totalWeight (anchors xs) (fun a => w a * centerFreq xs a) := by
  have localEq (x : PrizeDisk) (hx : x ∈ xs) :
      w x = totalWeight (anchors xs) (fun a => w a * centerHit a x) := by
    calc
      w x = w x * totalWeight (anchors xs) (fun a => centerHit a x) := by
        rw [one_anchor _ _ hx,Nat.mul_one]
      _ = _ := by
        rw [← scale_total]
        apply weight_congr
        intro a _
        by_cases h : diskKey x = diskKey a
        · rw [same x a h]
        · simp [centerHit,h]
  rw [weight_congr xs localEq,weight_exchange xs _ (fun x a => w a * centerHit a x)]
  apply weight_congr
  intro a _
  exact scale_total xs (centerHit a) (w a)

theorem anchor_positive (xs : List PrizeDisk) (a : PrizeDisk) (ha : a ∈ anchors xs) :
    0 < centerFreq xs a := by
  have mem := (anchor_keys xs).2 (diskKey a) |>.mp (List.mem_map_of_mem ha)
  obtain ⟨b,hb,h⟩ := List.mem_map.mp mem
  exact weight_positive xs (centerHit a) hb (by simp [centerHit,h])

theorem union_frequency (xs : List PrizeDisk) (a b : PrizeDisk) (ne : diskKey a ≠ diskKey b) :
    eligibleCount xs (centerRace a b) = centerFreq xs a + centerFreq xs b := by
  unfold centerFreq
  rw [← weight_add]
  apply weight_congr
  intro x _
  by_cases h : diskKey x = diskKey a
  · simp [centerRace,centerHit,h,ne]
  · by_cases k : diskKey x = diskKey b <;> simp [centerRace,centerHit,h,k,Ne.symm ne]

def jointCharge (f m n : Nat) :=
  n * (f * m / (m+n)) + m * (f * n / (n+m))

def profileMass (f : Nat) : List Nat → Nat
  | [] => 0
  | m::ns => f*m + totalWeight ns (jointCharge f m) + profileMass f ns

def directedMass (xs : List PrizeDisk) (a b : PrizeDisk) :=
  pairMass xs a b * centerFreq xs b

theorem diagonal_charge (xs : List PrizeDisk) (a : PrizeDisk) (ha : a ∈ anchors xs) :
    directedMass xs a a = orderFactorial xs.length * centerFreq xs a := by
  have eq : eligibleCount xs (centerRace a a) = centerFreq xs a := by
    apply weight_congr
    intro x _
    simp [centerRace,centerHit]
  rw [directedMass,pairMass,eq]
  change orderFactorial xs.length * centerFreq xs a / centerFreq xs a * _ = _
  rw [Nat.mul_div_cancel _ (anchor_positive xs a ha)]

theorem joint_charge (xs : List PrizeDisk) (a b : PrizeDisk) (h : diskKey a ≠ diskKey b) :
    directedMass xs a b + directedMass xs b a =
      jointCharge (orderFactorial xs.length) (centerFreq xs a) (centerFreq xs b) := by
  unfold directedMass pairMass jointCharge
  rw [union_frequency xs a b h,union_frequency xs b a (Ne.symm h),
    Nat.mul_comm _ (centerFreq xs b),Nat.mul_comm _ (centerFreq xs a)]
  rfl

theorem profile_decomposition (xs as_ : List PrizeDisk) (sub : as_ ⊆ anchors xs)
    (nd : (as_.map diskKey).Nodup) :
    totalWeight as_ (fun a => totalWeight as_ (directedMass xs a)) =
      profileMass (orderFactorial xs.length) (as_.map (centerFreq xs)) := by
  induction as_ with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have recEq := ih (fun x hx => sub (List.mem_cons_of_mem _ hx)) tail
    have cross : totalWeight rs (directedMass xs a) +
        totalWeight rs (fun b => directedMass xs b a) =
        totalWeight (rs.map (centerFreq xs))
          (jointCharge (orderFactorial xs.length) (centerFreq xs a)) := by
      rw [← weight_add,weight_map]
      apply weight_congr
      intro b hb
      exact joint_charge xs a b (fun h => fresh (List.mem_map.mpr ⟨b,hb,h.symm⟩))
    change directedMass xs a a + totalWeight rs (directedMass xs a) +
      totalWeight rs (fun b => directedMass xs b a + totalWeight rs (directedMass xs b)) = _
    rw [weight_add,recEq,diagonal_charge xs a (sub (by simp)),List.map_cons,profileMass]
    omega

def frequencyTotal (ns : List Nat) :=
  let f := orderFactorial (frequencyMass ns)
  profileMass f ns - f * ns.length

theorem anchor_length (xs : List PrizeDisk) : (anchors xs).length = centerCount xs := by
  have aux (gs : CenterRows) (full : FilledRows gs) : (spokes gs).length = gs.length := by
    induction gs with
    | nil => rfl
    | cons r gs ih =>
      have e := ih (fun x hx => full x (List.mem_cons_of_mem _ hx))
      cases r with
      | nil => exact False.elim (full [] (by simp) rfl)
      | cons a rs => simp [spokes,e]
  exact aux _ (partition_filled xs)

theorem frequencyTotal_exact (xs : List PrizeDisk) :
    frequencyTotal ((anchors xs).map (centerFreq xs)) =
      totalWeight (ticketOrders xs) scanTickets := by
  have len : frequencyMass ((anchors xs).map (centerFreq xs)) = xs.length := by
    have e := anchor_sum xs (fun _ => 1) (by intros; rfl)
    rw [weight_one] at e
    simpa [frequencyMass,weight_map] using e.symm
  rw [← shuffleTotal_exact,frequencyTotal,len,List.length_map,anchor_length,
    ← profile_decomposition xs _ (fun _ h => h) (anchor_keys xs).1,shuffleTotal]
  congr 1
  apply weight_congr
  intro a _
  symm
  apply anchor_sum
  intro b c h
  have e : centerRace a b = centerRace a c := by funext x; simp [centerRace,h]
  rw [pairMass,pairMass,e]

def rowDen (m : Nat) : List Nat → Nat
  | [] => 1
  | n::ns => Nat.lcm (m+n) (rowDen m ns)

def profileDen : List Nat → Nat
  | [] => 1
  | m::ns => Nat.lcm (rowDen m ns) (profileDen ns)

theorem rowDen_spec (m d : Nat) (ns : List Nat) :
    rowDen m ns ∣ d ↔ ∀ n ∈ ns, m+n ∣ d := by
  induction ns with
  | nil => simp [rowDen]
  | cons n ns ih =>
    rw [rowDen,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,
      Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩,fun h => Nat.lcm_dvd h.1 h.2⟩

theorem factorial_multiple (n m : Nat) (pos : 0 < m) (le : m ≤ n) :
    m ∣ orderFactorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [orderFactorial]
    by_cases h : m = n+1
    · subst m
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem factorial_positive (n : Nat) : 0 < orderFactorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem member_mass (n : Nat) (ns : List Nat) (h : n ∈ ns) : n ≤ frequencyMass ns := by
  induction ns with
  | nil => simp at h
  | cons m ns ih =>
    change n ≤ m + frequencyMass ns
    rcases List.mem_cons.mp h with rfl | mem
    · omega
    · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

theorem profileDen_divides (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n)
    (N : Nat) (bound : frequencyMass ns ≤ N) : profileDen ns ∣ orderFactorial N := by
  induction ns with
  | nil => exact Nat.one_dvd _
  | cons m ns ih =>
    change m + frequencyMass ns ≤ N at bound
    rw [profileDen]
    apply Nat.lcm_dvd
    · apply (rowDen_spec _ _ _).mpr
      intro n hn
      have h := member_mass n ns hn
      have p := pos m (by simp)
      exact factorial_multiple _ _ (by omega) (by omega)
    · exact ih (fun n hn => pos n (List.mem_cons_of_mem _ hn)) (by omega)

theorem profileDen_positive (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) :
    0 < profileDen ns := by
  have d := profileDen_divides ns pos _ (Nat.le_refl _)
  exact Nat.pos_of_dvd_of_pos d (factorial_positive _)

theorem scaled_share (k f m d : Nat) (h : d ∣ f) :
    k*f*m / d = k * (f*m / d) := by
  by_cases z : d = 0
  · simp [z]
  obtain ⟨v,hv⟩ := h
  subst f
  have p : 0 < d := by omega
  rw [Nat.mul_assoc k,Nat.mul_assoc d,Nat.mul_left_comm k d,
    Nat.mul_div_cancel_left _ p,Nat.mul_div_cancel_left _ p]

theorem scaled_joint (k f m n : Nat) (h : m+n ∣ f) :
    jointCharge (k*f) m n = k * jointCharge f m n := by
  have rev : n+m ∣ f := by rwa [Nat.add_comm n m]
  unfold jointCharge
  rw [scaled_share _ _ _ _ h,scaled_share _ _ _ _ rev,Nat.mul_add,
    Nat.mul_left_comm n k,Nat.mul_left_comm m k]

theorem scaled_profile (ns : List Nat) (k f : Nat) (h : profileDen ns ∣ f) :
    profileMass (k*f) ns = k * profileMass f ns := by
  induction ns with
  | nil => simp [profileMass]
  | cons m ns ih =>
    rw [profileDen] at h
    have row := (rowDen_spec m f ns).mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h)
    have tail := ih (Nat.dvd_trans (Nat.dvd_lcm_right _ _) h)
    have e : totalWeight ns (jointCharge (k*f) m) = k * totalWeight ns (jointCharge f m) := by
      rw [← scale_total]
      exact weight_congr ns (fun n hn => scaled_joint k f m n (row n hn))
    rw [profileMass,profileMass,tail,e,Nat.mul_add k,Nat.mul_add k,Nat.mul_assoc k f]

def meanNumerator (ns : List Nat) :=
  profileMass (profileDen ns) ns - profileDen ns * ns.length

theorem mean_fraction (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) :
    meanNumerator ns * orderFactorial (frequencyMass ns) =
      frequencyTotal ns * profileDen ns := by
  obtain ⟨k,hk⟩ := profileDen_divides ns pos _ (Nat.le_refl _)
  have e : frequencyTotal ns = k * meanNumerator ns := by
    simp only [frequencyTotal,meanNumerator]
    rw [hk,Nat.mul_comm (profileDen ns) k,scaled_profile ns k _ (Nat.dvd_refl _),
      Nat.mul_sub,Nat.mul_assoc k (profileDen ns)]
  rw [e,hk,Nat.mul_comm (profileDen ns) k,← Nat.mul_assoc,Nat.mul_comm (meanNumerator ns) k]

theorem shuffle_mean_fraction (xs : List PrizeDisk) :
    let ns := (anchors xs).map (centerFreq xs)
    0 < profileDen ns ∧ meanNumerator ns * orderFactorial xs.length =
      totalWeight (ticketOrders xs) scanTickets * profileDen ns := by
  have pos : ∀ n ∈ (anchors xs).map (centerFreq xs), 0 < n := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact anchor_positive xs a ha
  have len : frequencyMass ((anchors xs).map (centerFreq xs)) = xs.length := by
    have e := anchor_sum xs (fun _ => 1) (by intros; rfl)
    rw [weight_one] at e
    simpa [frequencyMass,weight_map] using e.symm
  refine ⟨profileDen_positive _ pos,?_⟩
  have e := mean_fraction _ pos
  rwa [len,frequencyTotal_exact] at e

theorem equal_thousands :
    profileDen [1000,1000,1000] = 2000 ∧
    meanNumerator [1000,1000,1000] = 11994000 := by decide

def pairDen (m n : Nat) := (m+n) / Nat.gcd (m+n) (2*m*n)

def reducedRow (m : Nat) : List Nat → Nat
  | [] => 1
  | n::ns => Nat.lcm (pairDen m n) (reducedRow m ns)

def reducedDen : List Nat → Nat
  | [] => 1
  | m::ns => Nat.lcm (reducedRow m ns) (reducedDen ns)

theorem reducedRow_spec (m d : Nat) (ns : List Nat) :
    reducedRow m ns ∣ d ↔ ∀ n ∈ ns, pairDen m n ∣ d := by
  induction ns with
  | nil => simp [reducedRow]
  | cons n ns ih =>
    rw [reducedRow,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,
      Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩,fun h => Nat.lcm_dvd h.1 h.2⟩

theorem pairDen_dvd (m n : Nat) : pairDen m n ∣ m+n :=
  ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left (m+n) (2*m*n))).symm⟩

theorem reducedDen_dvd (ns : List Nat) : reducedDen ns ∣ profileDen ns := by
  induction ns with
  | nil => exact Nat.dvd_refl _
  | cons m ns ih =>
    rw [reducedDen,profileDen]
    apply Nat.lcm_dvd
    · apply (reducedRow_spec _ _ _).mpr
      intro n hn
      have row := (rowDen_spec m (rowDen m ns) ns).mp (Nat.dvd_refl _) n hn
      exact Nat.dvd_trans (pairDen_dvd m n) (Nat.dvd_trans row (Nat.dvd_lcm_left _ _))
    · exact Nat.dvd_trans ih (Nat.dvd_lcm_right _ _)

theorem reduced_share_exact (m n d : Nat) (h : pairDen m n ∣ d) :
    m+n ∣ d * (2*m*n) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right (m+n) (2*m*n)
  have e : pairDen m n * Nat.gcd (m+n) (2*m*n) = m+n :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  refine ⟨u*v,?_⟩
  calc
    _ = (pairDen m n * u) * (Nat.gcd (m+n) (2*m*n) * v) :=
      (congrArg (fun x => x * (2*m*n)) hu).trans (congrArg (fun x => pairDen m n * u * x) hv)
    _ = (pairDen m n * Nat.gcd (m+n) (2*m*n)) * (u*v) := by ac_rfl
    _ = _ := by rw [e]

def mergedCharge (d m n : Nat) := d * (2*m*n) / (m+n)

theorem merged_original (d m n : Nat) (h : m+n ∣ d) :
    jointCharge d m n = mergedCharge d m n := by
  by_cases z : m+n = 0
  · have a : m = 0 := by omega
    have b : n = 0 := by omega
    simp [jointCharge,mergedCharge,a,b]
  have pos : 0 < m+n := by omega
  obtain ⟨v,rfl⟩ := h
  unfold jointCharge mergedCharge
  rw [Nat.add_comm n m,Nat.mul_assoc (m+n) v m,Nat.mul_assoc (m+n) v n,
    Nat.mul_assoc (m+n) v (2*m*n),Nat.mul_div_cancel_left _ pos,
    Nat.mul_div_cancel_left _ pos,Nat.mul_div_cancel_left _ pos]
  rw [Nat.two_mul,Nat.add_mul,Nat.mul_add]
  congr 1 <;> ac_rfl

theorem merged_scale (k d m n : Nat) (h : pairDen m n ∣ d) :
    mergedCharge (k*d) m n = k * mergedCharge d m n := by
  unfold mergedCharge
  rw [Nat.mul_assoc k d]
  exact Nat.mul_div_assoc k (reduced_share_exact m n d h)

def reducedMass (d : Nat) : List Nat → Nat
  | [] => 0
  | m::ns => d*m + totalWeight ns (mergedCharge d m) + reducedMass d ns

theorem mass_bridge (ns : List Nat) (k d : Nat) (big : profileDen ns ∣ k*d)
    (small : reducedDen ns ∣ d) : profileMass (k*d) ns = k * reducedMass d ns := by
  induction ns with
  | nil => simp [profileMass,reducedMass]
  | cons m ns ih =>
    rw [profileDen] at big
    rw [reducedDen] at small
    have a := (rowDen_spec m (k*d) ns).mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) big)
    have b := (reducedRow_spec m d ns).mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) small)
    have tail := ih (Nat.dvd_trans (Nat.dvd_lcm_right _ _) big)
      (Nat.dvd_trans (Nat.dvd_lcm_right _ _) small)
    have row : totalWeight ns (jointCharge (k*d) m) = k * totalWeight ns (mergedCharge d m) := by
      rw [← scale_total]
      apply weight_congr
      intro n hn
      exact (merged_original _ _ _ (a n hn)).trans (merged_scale _ _ _ _ (b n hn))
    rw [profileMass,reducedMass,row,tail,Nat.mul_add k,Nat.mul_add k,Nat.mul_assoc k d]

def reducedNumerator (ns : List Nat) :=
  reducedMass (reducedDen ns) ns - reducedDen ns * ns.length

theorem reduced_fraction (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) :
    0 < reducedDen ns ∧ reducedNumerator ns * orderFactorial (frequencyMass ns) =
      frequencyTotal ns * reducedDen ns := by
  have dvd := reducedDen_dvd ns
  refine ⟨Nat.pos_of_dvd_of_pos dvd (profileDen_positive ns pos),?_⟩
  have big := profileDen_divides ns pos _ (Nat.le_refl _)
  obtain ⟨k,hk⟩ := Nat.dvd_trans dvd big
  rw [Nat.mul_comm] at hk
  rw [hk] at big
  have eq : frequencyTotal ns = k * reducedNumerator ns := by
    simp only [frequencyTotal,reducedNumerator]
    rw [hk,mass_bridge ns k _ big (Nat.dvd_refl _),Nat.mul_sub,Nat.mul_assoc k (reducedDen ns)]
  rw [eq,hk,← Nat.mul_assoc,Nat.mul_comm (reducedNumerator ns) k]

theorem reduced_thousands :
    reducedDen [1000,1000,1000] = 1 ∧ reducedNumerator [1000,1000,1000] = 5997 := by decide

def lowestTerms (a b : Nat) : Nat × Nat :=
  (a / Nat.gcd a b, b / Nat.gcd a b)

theorem common_positive_nat (a b : Nat) (hb : 0 < b) : 0 < Nat.gcd a b :=
  Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a b) hb

theorem lowest_restore (a b : Nat) :
    (lowestTerms a b).1 * Nat.gcd a b = a ∧
    (lowestTerms a b).2 * Nat.gcd a b = b :=
  ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)⟩

theorem lowest_positive (a b : Nat) (hb : 0 < b) : 0 < (lowestTerms a b).2 := by
  have e := (lowest_restore a b).2
  apply Classical.byContradiction
  intro h
  have z : (lowestTerms a b).2 = 0 := by omega
  rw [z,Nat.zero_mul] at e
  omega

theorem lowest_cross (a b : Nat) :
    (lowestTerms a b).1 * b = a * (lowestTerms a b).2 := by
  obtain ⟨u,v⟩ := lowest_restore a b
  calc
    _ = (lowestTerms a b).1 * ((lowestTerms a b).2 * Nat.gcd a b) := by rw [v]
    _ = (lowestTerms a b).1 * Nat.gcd a b * (lowestTerms a b).2 := by ac_rfl
    _ = _ := by rw [u]

theorem lowest_divides (a b p q : Nat) (hb : 0 < b) (eq : p*b = a*q) :
    (lowestTerms a b).2 ∣ q := by
  have left : b ∣ q*a := ⟨p,by rw [Nat.mul_comm q,← eq,Nat.mul_comm]⟩
  have h := Nat.dvd_gcd left (Nat.dvd_mul_left b q)
  rw [Nat.gcd_mul_left] at h
  obtain ⟨k,hk⟩ := h
  refine ⟨k,Nat.eq_of_mul_eq_mul_right (common_positive_nat a b hb) ?_⟩
  rw [hk,Nat.mul_right_comm (lowestTerms a b).2 k,(lowest_restore a b).2]

theorem lowest_multiples (a b p q : Nat) (hb : 0 < b) :
    p*b = a*q ↔ ∃ k, p = (lowestTerms a b).1*k ∧ q = (lowestTerms a b).2*k := by
  constructor
  · intro eq
    obtain ⟨k,hk⟩ := lowest_divides a b p q hb eq
    refine ⟨k,Nat.eq_of_mul_eq_mul_right hb ?_,hk⟩
    rw [eq,hk,Nat.mul_right_comm (lowestTerms a b).1 k,lowest_cross,Nat.mul_assoc]
  · rintro ⟨k,rfl,rfl⟩
    rw [Nat.mul_right_comm (lowestTerms a b).1 k,lowest_cross,Nat.mul_assoc]

theorem lowest_coprime (a b : Nat) (hb : 0 < b) :
    Nat.gcd (lowestTerms a b).1 (lowestTerms a b).2 = 1 := by
  have e := Nat.gcd_mul_left (Nat.gcd a b) (lowestTerms a b).1 (lowestTerms a b).2
  rw [Nat.mul_comm (Nat.gcd a b) (lowestTerms a b).1,
    Nat.mul_comm (Nat.gcd a b) (lowestTerms a b).2,
    (lowest_restore a b).1,(lowest_restore a b).2] at e
  apply Nat.eq_of_mul_eq_mul_left (common_positive_nat a b hb)
  rw [← e,Nat.mul_one]

def exactMean (ns : List Nat) := lowestTerms (reducedNumerator ns) (reducedDen ns)

theorem mean_representation (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) (p q : Nat) :
    p * orderFactorial (frequencyMass ns) = frequencyTotal ns * q ↔
      ∃ k, p = (exactMean ns).1*k ∧ q = (exactMean ns).2*k := by
  obtain ⟨hd,h⟩ := reduced_fraction ns pos
  rw [exactMean,← lowest_multiples _ _ _ _ hd]
  constructor
  · intro e
    apply Nat.eq_of_mul_eq_mul_right (factorial_positive (frequencyMass ns))
    rw [Nat.mul_right_comm p,e,Nat.mul_right_comm (reducedNumerator ns) q,h,
      Nat.mul_right_comm (frequencyTotal ns)]
  · intro e
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [Nat.mul_right_comm p,e,Nat.mul_right_comm (reducedNumerator ns) q,h,
      Nat.mul_right_comm (frequencyTotal ns)]

theorem mean_minimal (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) (p q : Nat) (hq : 0 < q)
    (e : p * orderFactorial (frequencyMass ns) = frequencyTotal ns * q) :
    (exactMean ns).2 ≤ q := by
  obtain ⟨k,_,eq⟩ := (mean_representation ns pos p q).mp e
  exact Nat.le_of_dvd hq ⟨k,eq⟩

theorem mean_integral (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) :
    orderFactorial (frequencyMass ns) ∣ frequencyTotal ns ↔ (exactMean ns).2 = 1 := by
  constructor
  · rintro ⟨p,hp⟩
    have le := mean_minimal ns pos p 1 (by decide) (by rw [hp,Nat.mul_one,Nat.mul_comm])
    have gt := lowest_positive (reducedNumerator ns) _ (reduced_fraction ns pos).1
    unfold exactMean at le ⊢
    omega
  · intro one
    have e := (mean_representation ns pos (exactMean ns).1 1).mpr
      ⟨1,by simp,by simp [one]⟩
    rw [Nat.mul_one,Nat.mul_comm] at e
    exact ⟨_,e.symm⟩

theorem final_cancellation :
    reducedDen [1,1,3] = 2 ∧ exactMean [1,1,3] = (6,1) ∧
    exactMean [2,1,1] = (14,3) ∧ exactMean [] = (0,1) := by decide

def replicateProfile (k : Nat) (ns : List Nat) := ns.map (fun n => k*n)

theorem replicate_positive (k : Nat) (hk : 0 < k) (ns : List Nat)
    (pos : ∀ n ∈ ns, 0 < n) : ∀ n ∈ replicateProfile k ns, 0 < n := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
  exact Nat.mul_pos hk (pos m hm)

theorem replicate_mass (k : Nat) (ns : List Nat) :
    frequencyMass (replicateProfile k ns) = k * frequencyMass ns := by
  unfold replicateProfile frequencyMass
  rw [weight_map]
  exact scale_total ns id k

theorem replicate_joint (k f m n : Nat) (hk : 0 < k) :
    jointCharge f (k*m) (k*n) = k * jointCharge f m n := by
  have ratio (a b : Nat) : f * (k*a) / (k*a+k*b) = f*a / (a+b) := by
    rw [Nat.mul_left_comm f k,← Nat.mul_add,Nat.mul_div_mul_left _ _ hk]
  unfold jointCharge
  rw [ratio,ratio,Nat.mul_add,Nat.mul_assoc k n,Nat.mul_assoc k m]

theorem replicate_load (k f : Nat) (hk : 0 < k) (ns : List Nat) :
    profileMass f (replicateProfile k ns) = k * profileMass f ns := by
  unfold replicateProfile
  induction ns with
  | nil => simp [profileMass]
  | cons m ns ih =>
    have row : totalWeight (ns.map (fun n => k*n)) (jointCharge f (k*m)) =
        k * totalWeight ns (jointCharge f m) := by
      rw [weight_map,← scale_total]
      exact weight_congr ns (fun n _ => replicate_joint k f m n hk)
    rw [List.map_cons,profileMass,profileMass,row,ih,Nat.mul_add k,Nat.mul_add k,
      Nat.mul_left_comm f k]

theorem opening_bound (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) (f : Nat) :
    f * ns.length ≤ profileMass f ns := by
  induction ns with
  | nil => simp [profileMass]
  | cons m ns ih =>
    have tail := ih (fun n hn => pos n (List.mem_cons_of_mem _ hn))
    have head : f ≤ f*m := Nat.le_mul_of_pos_right f (pos m (by simp))
    rw [List.length_cons,Nat.mul_succ,profileMass]
    omega

theorem denominator_test (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) (t : Nat) :
    (exactMean ns).2 ∣ t ↔ orderFactorial (frequencyMass ns) ∣ t * frequencyTotal ns := by
  constructor
  · rintro ⟨k,hk⟩
    have e := (mean_representation ns pos ((exactMean ns).1*k) t).mpr ⟨k,rfl,hk⟩
    exact ⟨_,by rw [Nat.mul_comm t,← e,Nat.mul_comm]⟩
  · rintro ⟨p,hp⟩
    have e : p * orderFactorial (frequencyMass ns) = frequencyTotal ns * t := by
      rw [Nat.mul_comm p,← hp,Nat.mul_comm]
    obtain ⟨k,_,eq⟩ := (mean_representation ns pos p t).mp e
    exact ⟨k,eq⟩

theorem load_denominator (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) (t : Nat) :
    (exactMean ns).2 ∣ t ↔ orderFactorial (frequencyMass ns) ∣
      t * profileMass (orderFactorial (frequencyMass ns)) ns := by
  rw [denominator_test ns pos]
  let f := orderFactorial (frequencyMass ns)
  have e : profileMass f ns = frequencyTotal ns + f * ns.length :=
    (Nat.sub_add_cancel (opening_bound ns pos f)).symm
  change f ∣ t * frequencyTotal ns ↔ f ∣ t * profileMass f ns
  rw [e,Nat.mul_add,Nat.mul_left_comm t f]
  exact Nat.dvd_add_iff_left (Nat.dvd_mul_right f (t * ns.length))

theorem load_denominator_at (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n)
    (t d : Nat) (hd : 0 < d) (dvd : profileDen ns ∣ d) :
    (exactMean ns).2 ∣ t ↔ d ∣ t * profileMass d ns := by
  let f := orderFactorial (frequencyMass ns)
  have hf : 0 < f := factorial_positive _
  have eq : d * profileMass f ns = f * profileMass d ns := by
    rw [← scaled_profile ns d f (profileDen_divides ns pos _ (Nat.le_refl _)),
      Nat.mul_comm d f,scaled_profile ns f d dvd]
  rw [load_denominator ns pos]
  change f ∣ t * profileMass f ns ↔ d ∣ t * profileMass d ns
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,Nat.eq_of_mul_eq_mul_left hf ?_⟩
    rw [Nat.mul_left_comm f t,← eq,Nat.mul_left_comm t d,hk,Nat.mul_left_comm d f]
  · rintro ⟨k,hk⟩
    refine ⟨k,Nat.eq_of_mul_eq_mul_left hd ?_⟩
    rw [Nat.mul_left_comm d t,eq,Nat.mul_left_comm t f,hk,Nat.mul_left_comm f d]

theorem replicate_denominator (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n)
    (k : Nat) (hk : 0 < k) (t : Nat) :
    (exactMean (replicateProfile k ns)).2 ∣ t ↔ (exactMean ns).2 ∣ t*k := by
  let ms := replicateProfile k ns
  have bound : frequencyMass ns ≤ frequencyMass ms := by
    rw [show ms = replicateProfile k ns from rfl,replicate_mass]
    exact Nat.le_mul_of_pos_left _ hk
  rw [load_denominator _ (replicate_positive k hk ns pos),
    load_denominator_at ns pos (t*k) _ (factorial_positive _) (profileDen_divides ns pos _ bound),
    replicate_load k _ hk,Nat.mul_assoc t k]

theorem replicate_integral (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n)
    (k : Nat) (hk : 0 < k) :
    (exactMean (replicateProfile k ns)).2 = 1 ↔ (exactMean ns).2 ∣ k := by
  simpa using replicate_denominator ns pos k hk 1

theorem least_integral_multiplier (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n) :
    let q := (exactMean ns).2
    0 < q ∧ (exactMean (replicateProfile q ns)).2 = 1 ∧
      ∀ k, 0 < k → (exactMean (replicateProfile k ns)).2 = 1 → q ≤ k := by
  have h : 0 < (exactMean ns).2 := lowest_positive _ _ (reduced_fraction ns pos).1
  exact ⟨h,(replicate_integral ns pos _ h).mpr (Nat.dvd_refl _),
    fun k hk e => Nat.le_of_dvd hk ((replicate_integral ns pos k hk).mp e)⟩

theorem replication_formula (ns : List Nat) (pos : ∀ n ∈ ns, 0 < n)
    (k : Nat) (hk : 0 < k) :
    let q := (exactMean ns).2
    (exactMean (replicateProfile k ns)).2 = q / Nat.gcd k q := by
  let q := (exactMean ns).2
  have hq : 0 < q := lowest_positive (reducedNumerator ns) _ (reduced_fraction ns pos).1
  apply Nat.dvd_antisymm
  · apply (replicate_denominator ns pos k hk _).mpr
    exact ⟨(lowestTerms k q).1,by
      change (lowestTerms k q).2 * k = q * (lowestTerms k q).1
      rw [Nat.mul_comm,← lowest_cross,Nat.mul_comm]⟩
  · have h := (replicate_denominator ns pos k hk _).mp (Nat.dvd_refl _)
    obtain ⟨p,hp⟩ := h
    apply lowest_divides k q p _ hq
    rw [Nat.mul_comm p,← hp,Nat.mul_comm]

theorem replicate_example :
    exactMean [2,1,1] = (14,3) ∧ exactMean (replicateProfile 2 [2,1,1]) = (37,3) ∧
    exactMean (replicateProfile 3 [2,1,1]) = (20,1) := by decide

theorem two_profile_scale (m n : Nat) : profileDen [m,n] ∣ m+n := by
  rw [profileDen,profileDen,profileDen]
  apply Nat.lcm_dvd
  · rw [rowDen_spec]
    intro x hx
    simp at hx
    subst x
    exact Nat.dvd_refl _
  · apply Nat.lcm_dvd
    · exact Nat.one_dvd _
    · exact Nat.one_dvd _

theorem two_profile_mass (m n : Nat) (hm : 0 < m) :
    profileMass (m+n) [m,n] = 2*m*n + (m+n)*(m+n) := by
  have e : jointCharge (m+n) m n = 2*m*n := by
    rw [merged_original _ _ _ (Nat.dvd_refl _),mergedCharge,Nat.mul_div_cancel_left _ (by omega)]
  simp only [profileMass,totalWeight,List.foldr_cons,List.foldr_nil,e]
  rw [Nat.mul_add (m+n)]
  omega

theorem two_denominator_test (m n t : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean [m,n]).2 ∣ t ↔ m+n ∣ t*(2*m*n) := by
  have pos : ∀ x ∈ [m,n], 0 < x := by simp [hm,hn]
  rw [load_denominator_at _ pos t (m+n) (by omega) (two_profile_scale m n),
    two_profile_mass m n hm,Nat.mul_add t,Nat.mul_left_comm t (m+n)]
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right (m+n) (t*(m+n)))).symm

theorem two_denominator (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean [m,n]).2 = pairDen m n := by
  apply Nat.dvd_antisymm
  · rw [two_denominator_test m n _ hm hn]
    exact reduced_share_exact _ _ _ (Nat.dvd_refl _)
  · have h := (two_denominator_test m n _ hm hn).mp (Nat.dvd_refl _)
    obtain ⟨p,hp⟩ := h
    rw [pairDen,Nat.gcd_comm (m+n)]
    change (lowestTerms (2*m*n) (m+n)).2 ∣ _
    apply lowest_divides _ _ p _ (by omega)
    rw [Nat.mul_comm p,← hp,Nat.mul_comm]

theorem two_integral (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean [m,n]).2 = 1 ↔ m+n ∣ 2*m*n := by
  simpa using two_denominator_test m n 1 hm hn

theorem partner_criterion (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean [m,n]).2 = 1 ↔ m+n ∣ 2*m*m := by
  rw [two_integral m n hm hn]
  have sum : m+n ∣ 2*m*m + 2*m*n := by
    rw [← Nat.mul_add]
    exact Nat.dvd_mul_left _ _
  constructor
  · intro h
    exact (Nat.dvd_add_iff_left h).mpr sum
  · intro h
    rw [Nat.add_comm (2*m*m)] at sum
    exact (Nat.dvd_add_iff_left h).mpr sum

theorem partner_bound (m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (h : (exactMean [m,n]).2 = 1) : n ≤ 2*m*m - m := by
  have le := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hm) hm)
    ((partner_criterion m n hm hn).mp h)
  omega

theorem largest_partner (m : Nat) (hm : 0 < m) :
    0 < 2*m*m - m ∧ (exactMean [m,2*m*m - m]).2 = 1 := by
  have le : 2*m ≤ 2*m*m := Nat.le_mul_of_pos_right _ hm
  have pos : 0 < 2*m*m - m := by omega
  refine ⟨pos,(partner_criterion _ _ hm pos).mpr ?_⟩
  rw [show m + (2*m*m - m) = 2*m*m by omega]
  exact Nat.dvd_refl _

def integralPartners (m : Nat) :=
  (List.range (2*m*m - m + 1)).filter (fun n => decide (0 < n ∧ m+n ∣ 2*m*m))

theorem integralPartners_exact (m n : Nat) (hm : 0 < m) :
    n ∈ integralPartners m ↔ 0 < n ∧ (exactMean [m,n]).2 = 1 := by
  simp only [integralPartners,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,pos,h⟩
    exact ⟨pos,(partner_criterion m n hm pos).mpr h⟩
  · rintro ⟨pos,h⟩
    exact ⟨Nat.lt_succ_of_le (partner_bound m n hm pos h),pos,
      (partner_criterion m n hm pos).mp h⟩

theorem single_multiplier (m n k : Nat) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    (exactMean [m,k*n]).2 = 1 ↔ m+k*n ∣ 2*m*m :=
  partner_criterion m _ hm (Nat.mul_pos hk hn)

theorem multiplier_ceiling (m n k : Nat) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (exactMean [m,k*n]).2 = 1) : k ≤ (2*m*m - m) / n :=
  (Nat.le_div_iff_mul_le hn).mpr (partner_bound m _ hm (Nat.mul_pos hk hn) h)

theorem partners_six : integralPartners 6 = [2,3,6,12,18,30,66] := by decide

def twoClasses (m n r s : Nat) := List.replicate r m ++ List.replicate s n

theorem class_member {m n r s x : Nat} (h : x ∈ twoClasses m n r s) : x = m ∨ x = n := by
  simp only [twoClasses,List.mem_append,List.mem_replicate] at h
  rcases h with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

theorem class_scale (m n d : Nat) (mm : m+m ∣ d) (mn : m+n ∣ d) (nn : n+n ∣ d)
    (ns : List Nat) (h : ∀ x ∈ ns, x = m ∨ x = n) : profileDen ns ∣ d := by
  induction ns with
  | nil => exact Nat.one_dvd _
  | cons a ns ih =>
    rw [profileDen]
    apply Nat.lcm_dvd
    · apply (rowDen_spec _ _ _).mpr
      intro b hb
      have nm : n+m ∣ d := by rwa [Nat.add_comm n m]
      rcases h a (by simp) with ha | ha <;>
        rcases h b (List.mem_cons_of_mem _ hb) with hs | hs <;> rw [ha,hs] <;> assumption
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem equal_joint (d m : Nat) (hm : 0 < m) (h : m+m ∣ d) :
    jointCharge d m m = d*m := by
  rw [merged_original _ _ _ h,mergedCharge,Nat.two_mul]
  have e : d*((m+m)*m) = (m+m)*(d*m) := by ac_rfl
  rw [e,Nat.mul_div_cancel_left _ (by omega)]

theorem repeated_weight (w : Nat → Nat) (n s : Nat) :
    totalWeight (List.replicate s n) w = s * w n := by
  induction s with
  | zero => simp [totalWeight]
  | succ s ih =>
    rw [List.replicate_succ,Nat.succ_mul]
    change w n + totalWeight (List.replicate s n) w = _
    rw [ih,Nat.add_comm]

theorem uniform_mass_multiple (d n s : Nat) (hn : 0 < n) (nn : n+n ∣ d) :
    ∃ z, profileMass d (List.replicate s n) = d*z := by
  induction s with
  | zero => exact ⟨0,by simp [profileMass]⟩
  | succ s ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨n+s*n+z,?_⟩
    rw [List.replicate_succ,profileMass,repeated_weight,equal_joint d n hn nn,hz,
      Nat.mul_add d _ z,Nat.mul_add d n,Nat.mul_left_comm s d]

theorem class_split (d m n r s : Nat) (hm : 0 < m) (hn : 0 < n)
    (mm : m+m ∣ d) (nn : n+n ∣ d) :
    ∃ z, profileMass d (twoClasses m n r s) = r*s*jointCharge d m n + d*z := by
  unfold twoClasses
  induction r with
  | zero => simpa using uniform_mass_multiple d n s hn nn
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨m+r*m+z,?_⟩
    rw [List.replicate_succ,List.cons_append,profileMass,weight_append,
      repeated_weight,repeated_weight,equal_joint d m hm mm,hz,Nat.succ_mul,
      Nat.add_mul,Nat.mul_add d _ z,Nat.mul_add d m,Nat.mul_left_comm r d]
    omega

theorem class_denominator_test (m n r s t : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean (twoClasses m n r s)).2 ∣ t ↔ (exactMean [m,n]).2 ∣ t*(r*s) := by
  let k := (m+m)*(n+n)
  let d := k*(m+n)
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have hd : 0 < d := Nat.mul_pos hk (by omega)
  have mm : m+m ∣ d := Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right k _)
  have nn : n+n ∣ d := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right k _)
  have mn : m+n ∣ d := Nat.dvd_mul_left _ _
  have ok : ∀ x ∈ twoClasses m n r s, x = m ∨ x = n := fun _ h => class_member h
  have pos : ∀ x ∈ twoClasses m n r s, 0 < x := by
    intro x h
    rcases ok x h with rfl | rfl <;> assumption
  obtain ⟨z,hz⟩ := class_split d m n r s hm hn mm nn
  have joint : jointCharge d m n = k*(2*m*n) := by
    rw [merged_original _ _ _ mn,mergedCharge]
    unfold d
    rw [Nat.mul_assoc k,Nat.mul_left_comm k (m+n),Nat.mul_div_cancel_left _ (by omega)]
  rw [load_denominator_at _ pos t d hd (class_scale m n d mm mn nn _ ok),
    hz,joint,Nat.mul_add t,Nat.mul_left_comm t d,
    ← Nat.dvd_add_iff_left (Nat.dvd_mul_right d (t*z)),two_denominator_test m n _ hm hn]
  have e : t*(r*s*(k*(2*m*n))) = k*(t*(r*s)*(2*m*n)) := by ac_rfl
  rw [e]
  unfold d
  constructor
  · rintro ⟨v,hv⟩
    rw [Nat.mul_assoc k (m+n)] at hv
    exact ⟨v,Nat.eq_of_mul_eq_mul_left hk hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,by rw [hv,Nat.mul_assoc k (m+n) v]⟩

theorem class_integrality (m n r s : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean (twoClasses m n r s)).2 = 1 ↔ pairDen m n ∣ r*s := by
  simpa [two_denominator m n hm hn] using class_denominator_test m n r s 1 hm hn

theorem class_denominator (m n r s : Nat) (hm : 0 < m) (hn : 0 < n) (h : 0 < r*s) :
    (exactMean (twoClasses m n r s)).2 = pairDen m n / Nat.gcd (r*s) (pairDen m n) := by
  have pos : ∀ a ∈ [m,n], 0 < a := by simp [hm,hn]
  have same (t : Nat) : (exactMean (twoClasses m n r s)).2 ∣ t ↔
      (exactMean (replicateProfile (r*s) [m,n])).2 ∣ t :=
    (class_denominator_test m n r s t hm hn).trans (replicate_denominator _ pos _ h t).symm
  have eq := Nat.dvd_antisymm ((same _).mpr (Nat.dvd_refl _)) ((same _).mp (Nat.dvd_refl _))
  rw [eq,replication_formula _ pos _ h,two_denominator m n hm hn]

theorem cross_cancellation :
    (exactMean [2,3]).2 = 5 ∧
    (exactMean (twoClasses 2 3 2 2)).2 = 5 ∧
    (exactMean (twoClasses 2 3 5 1)).2 = 1 := by decide

def classPeriod (m n r : Nat) := (lowestTerms r (pairDen m n)).2

theorem pairDen_positive (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    0 < pairDen m n := by
  rw [← two_denominator m n hm hn]
  have pos : ∀ a ∈ [m,n], 0 < a := by simp [hm,hn]
  exact lowest_positive _ _ (reduced_fraction _ pos).1

theorem period_positive (m n r : Nat) (hm : 0 < m) (hn : 0 < n) :
    0 < classPeriod m n r :=
  lowest_positive r _ (pairDen_positive m n hm hn)

theorem class_period_iff (m n r s : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean (twoClasses m n r s)).2 = 1 ↔ classPeriod m n r ∣ s := by
  rw [class_integrality m n r s hm hn]
  let q := pairDen m n
  constructor
  · rintro ⟨p,hp⟩
    exact lowest_divides r q p s (pairDen_positive m n hm hn)
      (by rw [Nat.mul_comm p,← hp])
  · rintro ⟨k,hk⟩
    have e := (lowest_multiples r q ((lowestTerms r q).1*k) s
      (pairDen_positive m n hm hn)).mpr ⟨k,rfl,hk⟩
    exact ⟨_,e.symm.trans (Nat.mul_comm _ _)⟩

theorem smallest_second_class (m n r : Nat) (hm : 0 < m) (hn : 0 < n) :
    let p := classPeriod m n r
    0 < p ∧ (exactMean (twoClasses m n r p)).2 = 1 ∧
      ∀ s, 0 < s → (exactMean (twoClasses m n r s)).2 = 1 → p ≤ s := by
  exact ⟨period_positive m n r hm hn,(class_period_iff _ _ _ _ hm hn).mpr (Nat.dvd_refl _),
    fun s hs h => Nat.le_of_dvd hs ((class_period_iff _ _ _ _ hm hn).mp h)⟩

theorem all_class_periods (m n r t : Nat) (hm : 0 < m) (hn : 0 < n) :
    (∀ s, (exactMean (twoClasses m n r (s+t))).2 = 1 ↔
      (exactMean (twoClasses m n r s)).2 = 1) ↔ classPeriod m n r ∣ t := by
  simp only [class_period_iff m n r _ hm hn]
  constructor
  · intro h
    simpa using (h 0).mpr (Nat.dvd_zero _)
  · intro ht s
    exact (Nat.dvd_add_iff_left ht).symm

def topUp (p s : Nat) := if s % p = 0 then 0 else p - s % p

theorem topUp_bound (p s : Nat) (hp : 0 < p) : topUp p s < p := by
  unfold topUp
  split <;> omega

theorem topUp_multiple (p s : Nat) (hp : 0 < p) : p ∣ s + topUp p s := by
  unfold topUp
  split
  · rename_i h
    simpa using Nat.dvd_of_mod_eq_zero h
  · refine ⟨s / p + 1,?_⟩
    have e := Nat.mod_add_div s p
    have b := Nat.mod_lt s hp
    rw [Nat.mul_succ]
    omega

theorem topUp_least (p s t : Nat) (hp : 0 < p) (h : p ∣ s+t) :
    topUp p s ≤ t := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := topUp_multiple p s hp
  have b := topUp_bound p s hp
  by_cases le : l ≤ k
  · have cmp := Nat.mul_le_mul_left p le
    omega
  · have cmp := Nat.mul_le_mul_left p (show k+1 ≤ l by omega)
    rw [Nat.mul_succ] at cmp
    omega

def addCenters (m n r s : Nat) := topUp (classPeriod m n r) s

theorem addCenters_spec (m n r s : Nat) (hm : 0 < m) (hn : 0 < n) :
    let t := addCenters m n r s
    t < classPeriod m n r ∧ (exactMean (twoClasses m n r (s+t))).2 = 1 ∧
      ∀ u, (exactMean (twoClasses m n r (s+u))).2 = 1 → t ≤ u := by
  have hp := period_positive m n r hm hn
  exact ⟨topUp_bound _ _ hp,(class_period_iff _ _ _ _ hm hn).mpr (topUp_multiple _ _ hp),
    fun u hu => topUp_least _ _ _ hp ((class_period_iff _ _ _ _ hm hn).mp hu)⟩

theorem all_additions (m n r s u : Nat) (hm : 0 < m) (hn : 0 < n) :
    (exactMean (twoClasses m n r (s+u))).2 = 1 ↔
      ∃ k, u = addCenters m n r s + classPeriod m n r * k := by
  have hp := period_positive m n r hm hn
  have hit := topUp_multiple _ s hp
  change classPeriod m n r ∣ s + addCenters m n r s at hit
  rw [class_period_iff _ _ _ _ hm hn]
  constructor
  · intro h
    have le : addCenters m n r s ≤ u := topUp_least _ _ _ hp h
    have diff : classPeriod m n r ∣ u - addCenters m n r s := by
      apply (Nat.dvd_add_iff_left hit).mpr
      rwa [show u - addCenters m n r s + (s + addCenters m n r s) = s+u by omega]
    obtain ⟨k,hk⟩ := diff
    exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩
    rw [← Nat.add_assoc]
    exact Nat.dvd_add hit (Nat.dvd_mul_right _ _)

theorem class_schedule_example :
    classPeriod 2 3 2 = 5 ∧ addCenters 2 3 2 7 = 3 ∧ addCenters 2 3 2 10 = 0 ∧
    classPeriod 2 3 5 = 1 := by decide

end Packing

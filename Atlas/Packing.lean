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

end Packing

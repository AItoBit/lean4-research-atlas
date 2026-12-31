import Atlas.Discovery

namespace Extremal

def triangle (e : Nat → Nat → Bool) (i j k : Nat) : Bool :=
  e i j && e j k && e k i

def crossEdge (cut i j : Nat) : Bool :=
  decide ((i < cut ∧ cut ≤ j) ∨ (j < cut ∧ cut ≤ i))

theorem triangleFree (cut i j k : Nat) :
    triangle (crossEdge cut) i j k = false := by
  simp [triangle, crossEdge]
  omega

theorem balanced (a b : Nat) (h : a + 1 < b) :
    a * b < (a+1) * (b-1) := by
  have t : a * b = a * (b-1) + a := by
    conv => lhs; rhs; rw [show b = b-1+1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.add_mul, Nat.one_mul]
  omega


def peak (n : Nat) : Nat := (n / 2) * ((n + 1) / 2)

theorem at_peak {a b : Nat} (ab : a ≤ b + 1) (ba : b ≤ a + 1) :
    a * b = peak (a+b) := by
  unfold peak
  by_cases h : a ≤ b
  · rw [show (a+b)/2 = a by omega, show (a+b+1)/2 = b by omega]
  · rw [show (a+b)/2 = b by omega, show (a+b+1)/2 = a by omega, Nat.mul_comm]

theorem product_bound (a b : Nat) : a * b ≤ peak (a+b) := by
  by_cases h : a+1 < b
  · apply Nat.le_trans (Nat.le_of_lt (balanced a b h))
    have ih := product_bound (a+1) (b-1)
    rw [show a+1+(b-1) = a+b by omega] at ih
    exact ih
  by_cases k : b+1 < a
  · rw [Nat.mul_comm]
    apply Nat.le_trans (Nat.le_of_lt (balanced b a k))
    have ih := product_bound (b+1) (a-1)
    rw [show b+1+(a-1) = a+b by omega] at ih
    exact ih
  exact Nat.le_of_eq (at_peak (by omega) (by omega))
termination_by (a-b)+(b-a)
decreasing_by all_goals omega

theorem peak_iff (a b : Nat) :
    a*b = peak (a+b) ↔ a ≤ b+1 ∧ b ≤ a+1 := by
  refine ⟨fun eq => ?_, fun h => at_peak h.1 h.2⟩
  constructor
  · apply Classical.byContradiction
    intro h
    have lt := balanced b a (by omega)
    have ub := product_bound (b+1) (a-1)
    rw [show b+1+(a-1) = a+b by omega] at ub
    rw [Nat.mul_comm b a] at lt
    omega
  · apply Classical.byContradiction
    intro h
    have lt := balanced a b (by omega)
    have ub := product_bound (a+1) (b-1)
    rw [show a+1+(b-1) = a+b by omega] at ub
    omega

theorem maximum_product (n : Nat) :
    (∃ a b, a+b = n ∧ a*b = peak n) ∧
    ∀ a b, a+b = n → a*b ≤ peak n := by
  refine ⟨⟨n/2,(n+1)/2,by omega,rfl⟩, ?_⟩
  intro a b eq
  rw [← eq]
  exact product_bound a b

abbrev Graph := Nat → Nat → Bool

def degree (e : Graph) (vs : List Nat) (x : Nat) : Nat :=
  (vs.filter (e x)).length

def edges (e : Graph) : List Nat → Nat
  | [] => 0
  | x :: xs => degree e xs x + edges e xs

def SymmetricOn (e : Graph) (vs : List Nat) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, e x y = e y x

def NoTriangles (e : Graph) (vs : List Nat) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, ∀ z ∈ vs, triangle e x y z = false

def Cover (e : Graph) (vs : List Nat) (c : Nat → Bool) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, e x y = true → c x = true ∨ c y = true

def charge (e : Graph) (c : Nat → Bool) (vs : List Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if c x then degree e vs x else 0) + charge e c vs xs

variable {e : Graph} {vs : List Nat} {c : Nat → Bool}

theorem loopless (free : NoTriangles e vs) {x : Nat} (hx : x ∈ vs) :
    e x x = false := by
  have h := free x hx x hx x hx
  cases eq : e x x <;> simp [triangle, eq] at *

theorem neighbor_cover (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) : Cover e vs (fun x => !e v x) := by
  intro x hx y hy edge
  have h := free v hv x hx y hy
  rw [triangle, sym y hy v hv, edge] at h
  cases eq : e v x <;> simp [eq] at *
  exact h

theorem charge_insert (e : Graph) (c : Nat → Bool) (x : Nat) (vs xs : List Nat) :
    charge e c (x :: vs) xs = charge e c vs xs +
      (xs.filter (fun y => c y && e y x)).length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [charge,charge,ih]
    cases cy : c y <;> cases ey : e y x <;>
      simp [degree,List.filter_cons,cy,ey] <;> omega

theorem charge_identity (sym : SymmetricOn e vs) (cov : Cover e vs c) :
    edges e vs + edges e (vs.filter c) +
      (vs.filter (fun x => c x && e x x)).length = charge e c vs vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i hi j hj => sym i (by simp [hi]) j (by simp [hj]))
      (fun i hi j hj => cov i (by simp [hi]) j (by simp [hj]))
    have eq : xs.filter (fun y => c y && e y x) = (xs.filter c).filter (e x) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro y hy
      rw [sym y (by simp [hy]) x (by simp), Bool.and_comm]
    rw [edges,charge,charge_insert,eq,List.filter_cons,List.filter_cons]
    cases cx : c x with
    | true =>
      simp only [if_true,edges]
      unfold degree at *
      cases loop : e x x <;> simp [List.filter_cons,loop,cx] <;> omega
    | false =>
      have same : (xs.filter c).filter (e x) = xs.filter (e x) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro y hy
        cases edge : e x y with
        | false => simp
        | true =>
          have cy := (cov x (by simp) y (by simp [hy]) edge).resolve_left (by simp [cx])
          simp [cy]
      rw [same]
      simp only [cx,Bool.false_and,Bool.false_eq_true,if_false]
      unfold degree at *
      omega

theorem internal_cost (sym : SymmetricOn e vs) (cov : Cover e vs c) :
    edges e vs + edges e (vs.filter c) ≤ charge e c vs vs := by
  rw [← charge_identity sym cov]
  omega

theorem charge_bound {d : Nat} (bound : ∀ x ∈ vs, degree e vs x ≤ d)
    (xs : List Nat) (sub : xs ⊆ vs) :
    charge e c vs xs ≤ (xs.filter c).length * d := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    have le := bound x (sub List.mem_cons_self)
    have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    cases cx : c x <;> simp [charge,List.filter_cons,cx,Nat.succ_mul] <;> omega

theorem split_count (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun i => !p i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons,h] <;> omega

theorem mantel (sym : SymmetricOn e vs) (free : NoTriangles e vs) :
    edges e vs ≤ peak vs.length := by
  cases vs with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    let vertices := x :: xs
    let score := degree e vertices
    let v := Discovery.pick score x xs
    let outside := fun y => !e v y
    have mem : v ∈ vertices := Discovery.pick_mem score x xs
    have bound : ∀ y ∈ vertices, score y ≤ score v :=
      fun _ hy => Discovery.pick_max score x xs hy
    have cov : Cover e vertices outside := neighbor_cover sym free mem
    have budget := charge_bound (c := outside) bound vertices (fun _ h => h)
    have count : (vertices.filter outside).length + score v = vertices.length := by
      rw [Nat.add_comm]
      exact split_count (e v) vertices
    have prod := product_bound (vertices.filter outside).length (score v)
    rw [count] at prod
    have cost := internal_cost sym cov
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) cost) (Nat.le_trans budget prod)

theorem independent_edges (e : Graph) (xs : List Nat)
    (none : ∀ i ∈ xs, ∀ j ∈ xs, e i j = false) : edges e xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have empty : xs.filter (e x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      rw [none x (by simp) y (by simp [hy])]
      decide
    have tail := ih (fun i hi j hj => none i (by simp [hi]) j (by simp [hj]))
    simp [edges,degree,empty,tail]

theorem cut_count (cut : Nat) (xs ys : List Nat)
    (left : ∀ i ∈ xs, i < cut) (right : ∀ j ∈ ys, cut ≤ j) :
    edges (crossEdge cut) (xs ++ ys) = xs.length * ys.length := by
  induction xs with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.zero_mul]
    apply independent_edges
    intro i hi j hj
    have a := right i hi
    have b := right j hj
    simp [crossEdge]
    omega
  | cons x xs ih =>
    have lo := left x List.mem_cons_self
    have rest : ∀ i ∈ xs, i < cut := fun i hi => left i (List.mem_cons_of_mem _ hi)
    have empty : xs.filter (crossEdge cut x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      have lt := rest i hi
      simp [crossEdge]
      omega
    have full : ys.filter (crossEdge cut x) = ys := by
      apply List.filter_eq_self.mpr
      intro i hi
      exact decide_eq_true (Or.inl ⟨lo,right i hi⟩)
    rw [List.cons_append,edges,ih rest,degree,List.filter_append,empty,full]
    simp [Nat.succ_mul,Nat.add_comm]

theorem range_count (a b : Nat) :
    edges (crossEdge a) (List.range (a+b)) = a*b := by
  rw [List.range_add,cut_count]
  · simp
  · exact fun _ h => List.mem_range.mp h
  · intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    omega

theorem sharp_mantel (n : Nat) :
    ∃ g : Graph, SymmetricOn g (List.range n) ∧ NoTriangles g (List.range n) ∧
      edges g (List.range n) = peak n := by
  refine ⟨crossEdge (n/2),?_,fun i _ j _ k _ => triangleFree _ i j k,?_⟩
  · intro i _ j _
    apply Bool.eq_iff_iff.mpr
    simp [crossEdge]
    omega
  · have eq := range_count (n/2) ((n+1)/2)
    rw [show n/2+(n+1)/2 = n by omega] at eq
    exact eq

theorem stability (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v) :
    edges e vs + edges e (vs.filter (fun x => !e v x)) ≤
      (vs.length - degree e vs v) * degree e vs v := by
  have cov := neighbor_cover sym free hv
  have cost := internal_cost sym cov
  have bound := charge_bound (c := fun x => !e v x) maximal vs (fun _ h => h)
  have size := split_count (e v) vs
  have eq : vs.length - degree e vs v = (vs.filter (fun x => !e v x)).length := by
    unfold degree
    omega
  rw [eq]
  exact Nat.le_trans cost bound

theorem near_bipartite (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v)
    {k : Nat} (near : peak vs.length ≤ edges e vs + k) :
    edges e (vs.filter (e v)) = 0 ∧
    edges e (vs.filter (fun x => !e v x)) ≤ k := by
  constructor
  · apply independent_edges
    intro i hi j hj
    obtain ⟨mi,ei⟩ := List.mem_filter.mp hi
    obtain ⟨mj,ej⟩ := List.mem_filter.mp hj
    have cov := neighbor_cover sym free hv i mi j mj
    cases edge : e i j with
    | false => rfl
    | true => simp [ei,ej] at cov; exact edge.symm.trans cov
  · have cost := stability sym free hv maximal
    have bound := product_bound (vs.length - degree e vs v) (degree e vs v)
    have le : degree e vs v ≤ vs.length := List.length_filter_le _ _
    rw [Nat.sub_add_cancel le] at bound
    omega

theorem extremal_degree (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v)
    (top : edges e vs = peak vs.length) :
    vs.length - degree e vs v ≤ degree e vs v + 1 ∧
    degree e vs v ≤ vs.length - degree e vs v + 1 := by
  apply (peak_iff _ _).mp
  have cost := stability sym free hv maximal
  have le : degree e vs v ≤ vs.length := List.length_filter_le _ _
  apply Nat.le_antisymm (product_bound _ _)
  rw [Nat.sub_add_cancel le]
  omega

theorem stability_partition (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {k : Nat} (near : peak vs.length ≤ edges e vs + k) :
    ∃ side : Nat → Bool, edges e (vs.filter side) = 0 ∧
      edges e (vs.filter (fun x => !side x)) ≤ k := by
  cases vs with
  | nil => exact ⟨fun _ => false,rfl,Nat.zero_le _⟩
  | cons x xs =>
    let score := degree e (x :: xs)
    let v := Discovery.pick score x xs
    exact ⟨e v,near_bipartite sym free (Discovery.pick_mem score x xs)
      (fun _ hy => Discovery.pick_max score x xs hy) near⟩

theorem extremal_partition (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (top : edges e vs = peak vs.length) :
    ∃ side : Nat → Bool, edges e (vs.filter side) = 0 ∧
      edges e (vs.filter (fun x => !side x)) = 0 := by
  obtain ⟨side,a,b⟩ := stability_partition sym free (k := 0) (by omega)
  exact ⟨side,a,by omega⟩

def cutGraph (s : Nat → Bool) : Graph := fun x y => s x != s y

def missing (g : Graph) (s : Nat → Bool) : Graph :=
  fun x y => cutGraph s x y && !g x y

def internal (g : Graph) (s : Nat → Bool) : Graph :=
  fun x y => !cutGraph s x y && g x y

def edits (g : Graph) (s : Nat → Bool) : Graph :=
  fun x y => g x y != cutGraph s x y

theorem degree_cons (g : Graph) (x y : Nat) (ys : List Nat) :
    degree g (y :: ys) x = (g x y).toNat + degree g ys x := by
  cases h : g x y <;> simp [degree,List.filter_cons,h,Nat.add_comm]

theorem edge_identity (a b f g : Graph)
    (eq : ∀ x y, (a x y).toNat + (b x y).toNat = (f x y).toNat + (g x y).toNat)
    (xs : List Nat) : edges a xs + edges b xs = edges f xs + edges g xs := by
  have row : ∀ x ys, degree a ys x + degree b ys x = degree f ys x + degree g ys x := by
    intro x ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [degree_cons]
      have h := eq x y
      omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [edges]
    have h := row x xs
    omega

theorem edit_count (g : Graph) (s : Nat → Bool) (xs : List Nat) :
    edges (edits g s) xs = edges (missing g s) xs + edges (internal g s) xs := by
  let empty : Graph := fun _ _ => false
  have zero := independent_edges empty xs (fun _ _ _ _ => rfl)
  rw [← Nat.add_zero (edges (edits g s) xs),← zero]
  apply edge_identity
  intro x y
  unfold edits missing internal empty
  cases g x y <;> cases cutGraph s x y <;> rfl

theorem cut_balance (g : Graph) (s : Nat → Bool) (xs : List Nat) :
    edges g xs + edges (missing g s) xs =
      edges (cutGraph s) xs + edges (internal g s) xs := by
  apply edge_identity
  intro x y
  unfold missing internal
  cases g x y <;> cases cutGraph s x y <;> rfl

theorem cut_size (s : Nat → Bool) (xs : List Nat) :
    edges (cutGraph s) xs =
      (xs.filter s).length * (xs.filter (fun y => !s y)).length := by
  induction xs with
  | nil => simp [edges]
  | cons x xs ih =>
    rw [edges,ih,degree]
    unfold cutGraph
    cases h : s x <;>
      simp [cutGraph,List.filter_cons,h,Nat.succ_mul,Nat.mul_succ] <;> first | exact Nat.add_comm _ _ | omega

theorem internal_size (g : Graph) (s : Nat → Bool) (xs : List Nat) :
    edges (internal g s) xs =
      edges g (xs.filter s) + edges g (xs.filter (fun y => !s y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [edges,ih]
    unfold internal cutGraph
    cases h : s x <;>
      simp [List.filter_cons,h,edges,degree,List.filter_filter,internal,cutGraph,
        Bool.and_comm] <;> omega

theorem cut_bound (s : Nat → Bool) (xs : List Nat) :
    edges (cutGraph s) xs ≤ peak xs.length := by
  rw [cut_size]
  have h := product_bound (xs.filter s).length (xs.filter (fun i => !s i)).length
  rw [split_count] at h
  exact h

theorem edit_stability (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {k : Nat} (near : peak vs.length ≤ edges e vs + k) :
    ∃ s, edges (internal e s) vs ≤ k ∧ edges (missing e s) vs ≤ 2*k ∧
      edges (edits e s) vs ≤ 3*k := by
  obtain ⟨s,a,b⟩ := stability_partition sym free near
  have inside := internal_size e s vs
  have budget := cut_balance e s vs
  have limit := cut_bound s vs
  refine ⟨s,?_,?_,?_⟩
  · omega
  · omega
  · rw [edit_count]
    omega

theorem zero_edges (sym : SymmetricOn e vs) (noLoops : ∀ i ∈ vs, e i i = false)
    (zero : edges e vs = 0) : ∀ i ∈ vs, ∀ j ∈ vs, e i j = false := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    rw [edges] at zero
    have empty : xs.filter (e x) = [] := by
      apply List.eq_nil_of_length_eq_zero
      change degree e xs x = 0
      omega
    have row : ∀ y ∈ xs, e x y = false := by
      intro y hy
      have neg := List.filter_eq_nil_iff.mp empty y hy
      exact Bool.eq_false_iff.mpr neg
    have rest := ih (fun i hi j hj => sym i (by simp [hi]) j (by simp [hj]))
      (fun i hi => noLoops i (by simp [hi])) (by omega)
    intro i hi j hj
    rcases List.mem_cons.mp hi with rfl | mi <;>
      rcases List.mem_cons.mp hj with rfl | mj
    · exact noLoops _ List.mem_cons_self
    · exact row _ mj
    · rw [sym _ (by simp [mi]) _ List.mem_cons_self]
      exact row _ mi
    · exact rest i mi j mj

def BalancedCut (s : Nat → Bool) (xs : List Nat) : Prop :=
  let a := (xs.filter s).length
  let b := (xs.filter (fun y => !s y)).length
  a ≤ b + 1 ∧ b ≤ a + 1

theorem balanced_cut_iff (s : Nat → Bool) (xs : List Nat) :
    edges (cutGraph s) xs = peak xs.length ↔ BalancedCut s xs := by
  have eq := peak_iff (xs.filter s).length (xs.filter (fun i => !s i)).length
  rw [split_count] at eq
  rw [cut_size]
  exact eq

theorem edges_congr {f g : Graph} {xs : List Nat}
    (eq : ∀ i ∈ xs, ∀ j ∈ xs, f i j = g i j) :
    edges f xs = edges g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have row : xs.filter (f x) = xs.filter (g x) :=
      List.filter_congr (fun i hi => eq x List.mem_cons_self i (by simp [hi]))
    rw [edges,edges,degree,degree,row,ih]
    exact fun i hi j hj => eq i (by simp [hi]) j (by simp [hj])

theorem mantel_equality (sym : SymmetricOn e vs) (free : NoTriangles e vs) :
    edges e vs = peak vs.length ↔
      ∃ s, BalancedCut s vs ∧ ∀ i ∈ vs, ∀ j ∈ vs, e i j = cutGraph s i j := by
  constructor
  · intro top
    obtain ⟨s,_,_,cost⟩ := edit_stability sym free (k := 0) (by omega)
    have esym : SymmetricOn (edits e s) vs := by
      intro i hi j hj
      unfold edits cutGraph
      rw [sym i hi j hj]
      cases s i <;> cases s j <;> rfl
    have diag : ∀ i ∈ vs, edits e s i i = false := by
      intro i hi
      simp [edits,cutGraph,loopless free hi]
    have zero := zero_edges esym diag (by omega)
    have eq : ∀ i ∈ vs, ∀ j ∈ vs, e i j = cutGraph s i j := by
      intro i hi j hj
      have h := zero i hi j hj
      simpa [edits] using h
    exact ⟨s,(balanced_cut_iff s vs).mp ((edges_congr eq).symm.trans top),eq⟩
  · rintro ⟨s,bal,eq⟩
    exact (edges_congr eq).trans ((balanced_cut_iff s vs).mpr bal)

def pentagon : Graph := fun i j =>
  decide (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0))

def five : List Nat := [0,1,2,3,4]

theorem pentagon_sym : SymmetricOn pentagon five := by
  intro i _ j _
  apply Bool.eq_iff_iff.mpr
  simp [pentagon]
  omega

theorem pentagon_free : NoTriangles pentagon five := by
  intro i hi j hj k hk
  have limits : ∀ a ∈ five, a < 5 := by decide
  have a := limits i hi
  have b := limits j hj
  have c := limits k hk
  simp [triangle,pentagon]
  omega

theorem pentagon_deficit : edges pentagon five + 1 = peak five.length := by decide

private def coloring (a b c d f : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => f

private theorem finite_check : ∀ a b c d f : Bool,
    3 ≤ edges (edits pentagon (coloring a b c d f)) five := by decide

theorem pentagon_lower (s : Nat → Bool) : 3 ≤ edges (edits pentagon s) five := by
  let t := coloring (s 0) (s 1) (s 2) (s 3) (s 4)
  have same : ∀ i ∈ five, s i = t i := by
    intro i hi
    simp [five] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  have agree : ∀ i ∈ five, ∀ j ∈ five, edits pentagon s i j = edits pentagon t i j := by
    intro i hi j hj
    unfold edits cutGraph
    rw [same i hi,same j hj]
  rw [edges_congr agree]
  exact finite_check _ _ _ _ _

theorem pentagon_optimum :
    (∃ s, edges (edits pentagon s) five = 3) ∧
    ∀ s, 3 ≤ edges (edits pentagon s) five := by
  obtain ⟨s,_,_,upper⟩ := edit_stability pentagon_sym pentagon_free
    (k := 1) (Nat.le_of_eq pentagon_deficit.symm)
  exact ⟨⟨s,Nat.le_antisymm upper (pentagon_lower s)⟩,pentagon_lower⟩

def degreeLoss (g : Graph) (vs : List Nat) (c : Nat → Bool) (d : Nat) :
    List Nat → Nat
  | [] => 0
  | x :: xs => (if c x then d - degree g vs x else 0) + degreeLoss g vs c d xs

theorem charge_loss {d : Nat} (bound : ∀ x ∈ vs, degree e vs x ≤ d)
    (xs : List Nat) (sub : xs ⊆ vs) :
    charge e c vs xs + degreeLoss e vs c d xs = (xs.filter c).length * d := by
  induction xs with
  | nil => simp [charge,degreeLoss]
  | cons x xs ih =>
    have le := bound x (sub List.mem_cons_self)
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    cases cx : c x <;> simp [charge,degreeLoss,cx,List.filter_cons,Nat.succ_mul] <;> omega

theorem loss_zero_iff {d : Nat} (bound : ∀ x ∈ vs, degree e vs x ≤ d)
    (xs : List Nat) (sub : xs ⊆ vs) :
    degreeLoss e vs c d xs = 0 ↔ ∀ x ∈ xs, c x = true → degree e vs x = d := by
  induction xs with
  | nil => simp [degreeLoss]
  | cons x xs ih =>
    have le := bound x (sub List.mem_cons_self)
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [degreeLoss,show ∀ a b : Nat, a+b = 0 ↔ a = 0 ∧ b = 0 from by intros; omega,tail,List.forall_mem_cons]
    apply and_congr_left
    intro _
    cases cx : c x <;> simp [cx] <;> omega

def cutLoss (s : Nat → Bool) (vs : List Nat) :=
  peak vs.length - edges (cutGraph s) vs

def neighborLoss (g : Graph) (vs : List Nat) (v : Nat) :=
  degreeLoss g vs (fun x => !g v x) (degree g vs v) vs

theorem cover_exact (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (cov : Cover e vs c) :
    edges e vs + edges e (vs.filter c) = charge e c vs vs := by
  have empty : vs.filter (fun x => c x && e x x) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [loopless free hx]
  simpa only [empty,List.length_nil,Nat.add_zero] using charge_identity sym cov

theorem neighbor_account (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v) :
    edges e vs + edges (internal e (e v)) vs + neighborLoss e vs v =
      edges (cutGraph (e v)) vs := by
  have zero := (near_bipartite sym free hv maximal (k:=peak vs.length) (by omega)).1
  rw [internal_size,zero,Nat.zero_add,cover_exact sym free (neighbor_cover sym free hv),
    neighborLoss,charge_loss maximal vs (fun _ h => h),cut_size,degree,Nat.mul_comm]

theorem deficit_decomposition (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v) :
    peak vs.length - edges e vs =
      edges (internal e (e v)) vs + neighborLoss e vs v + cutLoss (e v) vs := by
  have account := neighbor_account sym free hv maximal
  have limit := cut_bound (e v) vs
  unfold cutLoss
  omega

theorem edit_decomposition (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v) :
    edges (edits e (e v)) vs + 2 * neighborLoss e vs v + 3 * cutLoss (e v) vs =
      3 * (peak vs.length - edges e vs) := by
  have account := neighbor_account sym free hv maximal
  have balance := cut_balance e (e v) vs
  rw [edit_count,deficit_decomposition sym free hv maximal]
  omega

theorem neighbor_sharp_iff (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v) :
    edges (edits e (e v)) vs = 3 * (peak vs.length - edges e vs) ↔
      BalancedCut (e v) vs ∧ ∀ x ∈ vs, e v x = false → degree e vs x = degree e vs v := by
  have eq := edit_decomposition sym free hv maximal
  have limit := cut_bound (e v) vs
  have loss : neighborLoss e vs v = 0 ↔
      ∀ x ∈ vs, e v x = false → degree e vs x = degree e vs v := by
    unfold neighborLoss
    rw [loss_zero_iff maximal vs (fun _ h => h)]
    simp
  rw [← balanced_cut_iff,← loss]
  unfold cutLoss at eq
  omega

theorem unbalanced_saving (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v)
    (unbalanced : ¬ BalancedCut (e v) vs) :
    edges (edits e (e v)) vs + 3 ≤ 3 * (peak vs.length - edges e vs) := by
  have eq := edit_decomposition sym free hv maximal
  have limit := cut_bound (e v) vs
  rw [← balanced_cut_iff] at unbalanced
  unfold cutLoss at eq
  omega

theorem pentagon_neighbor_sharp :
    edges (edits pentagon (pentagon 0)) five = 3 * (peak five.length - edges pentagon five) := by
  decide

def TightEdits (g : Graph) (xs : List Nat) : Prop :=
  ∀ s, 3 * (peak xs.length - edges g xs) ≤ edges (edits g s) xs

def RegularOn (g : Graph) (xs : List Nat) (d : Nat) : Prop :=
  ∀ x ∈ xs, degree g xs x = d

def LocalSharp (g : Graph) (xs : List Nat) : Prop :=
  ∀ v ∈ xs, (∀ y ∈ xs, degree g xs y ≤ degree g xs v) →
    3 * (peak xs.length - edges g xs) ≤ edges (edits g (g v)) xs

theorem global_local (tight : TightEdits e vs) : LocalSharp e vs :=
  fun v _ _ => tight (e v)

theorem local_balance (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : LocalSharp e vs) {v : Nat} (hv : v ∈ vs)
    (maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v) :
    BalancedCut (e v) vs ∧ ∀ x ∈ vs, e v x = false → degree e vs x = degree e vs v := by
  apply (neighbor_sharp_iff sym free hv maximal).mp
  have lower := tight v hv maximal
  have eq := edit_decomposition sym free hv maximal
  omega

theorem local_tight_max_neighbor (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : LocalSharp e vs) {v x : Nat} (hv : v ∈ vs) (hx : x ∈ vs)
    (maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v)
    (low : degree e vs x < degree e vs v) : e v x = true := by
  cases h : e v x with
  | true => rfl
  | false =>
    have eq := (local_balance sym free tight hv maximal).2 x hx h
    omega

theorem sharp_requires_balance (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (sharp : ∀ s, 3 * (peak vs.length - edges e vs) ≤ edges (edits e s) vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v) :
    BalancedCut (e v) vs ∧ ∀ x ∈ vs, e v x = false → degree e vs x = degree e vs v :=
  local_balance sym free (global_local sharp) hv maximal

theorem tight_max_neighbor (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : TightEdits e vs) {v x : Nat} (hv : v ∈ vs) (hx : x ∈ vs)
    (maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v)
    (low : degree e vs x < degree e vs v) : e v x = true :=
  local_tight_max_neighbor sym free (global_local tight) hv hx maximal low

theorem local_tight_inside (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : LocalSharp e vs) {v : Nat} (hv : v ∈ vs)
    (maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v) :
    edges e (vs.filter (fun y => !e v y)) = peak vs.length - edges e vs := by
  have eq := edit_decomposition sym free hv maximal
  have lower := tight v hv maximal
  have account := deficit_decomposition sym free hv maximal
  have zero := (near_bipartite sym free hv maximal (k:=peak vs.length) (by omega)).1
  rw [internal_size,zero] at account
  omega

theorem tight_inside (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : TightEdits e vs) {v : Nat} (hv : v ∈ vs)
    (maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v) :
    edges e (vs.filter (fun y => !e v y)) = peak vs.length - edges e vs :=
  local_tight_inside sym free (global_local tight) hv maximal

theorem local_tight_regular (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : LocalSharp e vs) (positive : edges e vs < peak vs.length)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v) :
    RegularOn e vs (degree e vs v) := by
  intro x hx
  have le := maximal x hx
  suffices ¬ degree e vs x < degree e vs v by omega
  intro low
  have all : ∀ y ∈ vs.filter (fun y => !e v y), e x y = true := by
    intro y hy
    obtain ⟨mem,non⟩ := List.mem_filter.mp hy
    have deg := (local_balance sym free tight hv maximal).2 y mem (by simpa using non)
    rw [sym x hx y mem]
    exact local_tight_max_neighbor sym free tight mem hx (by rw [deg]; exact maximal) (by omega)
  have zero : edges e (vs.filter (fun y => !e v y)) = 0 := by
    apply independent_edges
    intro y hy z hz
    have no := free x hx y (List.mem_filter.mp hy).1 z (List.mem_filter.mp hz).1
    rw [triangle,all y hy,sym z (List.mem_filter.mp hz).1 x hx,all z hz] at no
    simpa using no
  have inside := local_tight_inside sym free tight hv maximal
  omega

theorem tight_regular (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : TightEdits e vs) (positive : edges e vs < peak vs.length)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v) :
    RegularOn e vs (degree e vs v) :=
  local_tight_regular sym free (global_local tight) positive hv maximal

theorem regular_handshake (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {d : Nat} (reg : RegularOn e vs d) : 2 * edges e vs = vs.length * d := by
  let all : Nat → Bool := fun _ => true
  have cov : Cover e vs all := fun _ _ _ _ _ => Or.inl rfl
  have eq := cover_exact sym free cov
  have bound : ∀ x ∈ vs, degree e vs x ≤ d := fun x hx => Nat.le_of_eq (reg x hx)
  have loss : degreeLoss e vs all d vs = 0 :=
    (loss_zero_iff bound vs (fun _ h => h)).mpr (fun x hx _ => reg x hx)
  have total := charge_loss (c:=all) bound vs (fun _ h => h)
  rw [loss,Nat.add_zero,← eq] at total
  have filt : vs.filter all = vs := List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [filt] at total
  omega

theorem tight_parameters {n d m : Nat} (le : d ≤ n) (bal : n-d ≤ d+1 ∧ d ≤ n-d+1)
    (hs : 2*m = n*d) (pos : m < peak n) :
    n = 4*(peak n-m)+1 ∧ d = 2*(peak n-m) := by
  have eq := at_peak (a:=n-d) (b:=d) bal.1 bal.2
  rw [Nat.sub_add_cancel le] at eq
  have split : n*d = (n-d)*d + d*d := by
    rw [← Nat.add_mul,Nat.sub_add_cancel le]
  have lt : d < n-d := by
    by_cases h : n-d ≤ d
    · have h' := Nat.mul_le_mul_right d h
      omega
    · omega
  have step : n-d = d+1 := by omega
  rw [step,Nat.succ_mul] at eq
  rw [step,Nat.succ_mul] at split
  omega

theorem local_tight_class (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : LocalSharp e vs) (pos : edges e vs < peak vs.length) :
    let k := peak vs.length - edges e vs
    vs.length = 4*k+1 ∧ RegularOn e vs (2*k) := by
  cases vs with
  | nil => exact False.elim ((Nat.not_lt_zero _) pos)
  | cons x xs =>
    let vertices := x :: xs
    let v := Discovery.pick (degree e vertices) x xs
    have hv : v ∈ vertices := Discovery.pick_mem _ _ _
    have maximal : ∀ y ∈ vertices, degree e vertices y ≤ degree e vertices v :=
      fun _ hy => Discovery.pick_max _ _ _ hy
    have reg := local_tight_regular sym free tight pos hv maximal
    have bal := (local_balance sym free tight hv maximal).1
    have count := split_count (e v) vertices
    have bound : degree e vertices v ≤ vertices.length := List.length_filter_le _ _
    have params := tight_parameters bound (by
      change BalancedCut (e v) vertices at bal
      unfold BalancedCut at bal
      unfold degree
      omega) (regular_handshake sym free reg) pos
    exact ⟨params.1,fun y hy => (reg y hy).trans params.2⟩

theorem tight_class (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : TightEdits e vs) (pos : edges e vs < peak vs.length) :
    let k := peak vs.length - edges e vs
    vs.length = 4*k+1 ∧ RegularOn e vs (2*k) :=
  local_tight_class sym free (global_local tight) pos

theorem strict_edit_saving (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (pos : edges e vs < peak vs.length)
    (exclude : vs.length ≠ 4*(peak vs.length - edges e vs)+1 ∨
      ¬ RegularOn e vs (2*(peak vs.length - edges e vs))) :
    ∃ s, edges (edits e s) vs + 1 ≤ 3*(peak vs.length - edges e vs) := by
  apply Classical.byContradiction
  intro no
  have tight : TightEdits e vs := by
    intro s
    have h : ¬ edges (edits e s) vs + 1 ≤ 3*(peak vs.length - edges e vs) :=
      fun le => no ⟨s,le⟩
    omega
  have necessary := tight_class sym free tight pos
  exact exclude.elim (fun h => h necessary.1) (fun h => h necessary.2)

theorem even_edit_saving (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (pos : edges e vs < peak vs.length) (even : vs.length % 2 = 0) :
    ∃ s, edges (edits e s) vs + 1 ≤ 3*(peak vs.length - edges e vs) :=
  strict_edit_saving sym free pos (Or.inl (by omega))

theorem degree_perm {xs ys : List Nat} (perm : xs.Perm ys) (g : Graph) (x : Nat) :
    degree g xs x = degree g ys x := (perm.filter (g x)).length_eq

theorem edges_perm {xs ys : List Nat} (perm : xs.Perm ys) (sym : SymmetricOn e xs) :
    edges e xs = edges e ys := by
  induction perm with
  | nil => rfl
  | cons x p ih =>
    rw [edges,edges,degree_perm p,ih]
    exact fun i hi j hj => sym i (by simp [hi]) j (by simp [hj])
  | swap x y rest =>
    simp only [edges,degree_cons]
    rw [sym y (by simp) x (by simp)]
    omega
  | trans p q left right =>
    exact (left sym).trans (right (fun i hi j hj =>
      sym i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj)))

theorem incident_pair_bound (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {x y : Nat} (hx : x ∈ vs) (hy : y ∈ vs) (edge : e x y = true) :
    degree e vs x + degree e vs y ≤ edges e vs + 1 := by
  have ne : y ≠ x := by
    intro eq
    subst y
    rw [loopless free hx] at edge
    contradiction
  have rest : y ∈ vs.erase x := (List.mem_erase_of_ne ne).mpr hy
  have perm := (List.perm_cons_erase hx).trans ((List.perm_cons_erase rest).cons x)
  rw [degree_perm perm,degree_perm perm,edges_perm perm sym]
  simp only [edges,degree_cons,loopless free hx,loopless free hy,sym y hy x hx,edge,
    Bool.toNat_true,Bool.toNat_false]
  omega

theorem split_degree (g : Graph) (xs : List Nat) (p : Nat → Bool) (x : Nat) :
    degree g (xs.filter p) x + degree g (xs.filter (fun y => !p y)) x = degree g xs x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases h : p y <;> simp [List.filter_cons,h,degree_cons] <;> omega

theorem disjoint_degree (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {x y : Nat} (hx : x ∈ vs) (hy : y ∈ vs) (edge : e x y = true)
    (xs : List Nat) (sub : xs ⊆ vs) :
    degree e xs x + degree e xs y ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    have hz := sub (List.mem_cons_self (a:=z) (l:=zs))
    have no := free x hx y hy z hz
    rw [triangle,edge,sym z hz x hx] at no
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [degree_cons,degree_cons,List.length_cons]
    cases a : e x z <;> cases b : e y z <;> simp [a,b] at no ⊢ <;> omega

theorem positive_edge (pos : 0 < edges e vs) :
    ∃ x ∈ vs, ∃ y ∈ vs, e x y = true := by
  apply Classical.byContradiction
  intro no
  have zero := independent_edges e vs (by
    intro x hx y hy
    cases h : e x y with
    | false => rfl
    | true => exact False.elim (no ⟨x,hx,y,hy,h⟩))
  omega

theorem one_loss {x d : Nat} {xs : List Nat} (hx : x ∈ xs) (cx : c x = true) :
    d - degree e vs x ≤ degreeLoss e vs c d xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [degreeLoss]
    rcases List.mem_cons.mp hx with rfl | mem
    · rw [cx,if_pos rfl]
      omega
    · have h := ih mem
      omega

theorem pair_loss {x y d : Nat} {xs : List Nat} (hx : x ∈ xs) (hy : y ∈ xs)
    (cx : c x = true) (cy : c y = true) (ne : x ≠ y) :
    d - degree e vs x + (d - degree e vs y) ≤ degreeLoss e vs c d xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [degreeLoss]
    rcases List.mem_cons.mp hx with rfl | mx
    · have my := (List.mem_cons.mp hy).resolve_left (Ne.symm ne)
      rw [cx,if_pos rfl]
      exact Nat.add_le_add_left (one_loss my cy) _
    · rcases List.mem_cons.mp hy with rfl | my
      · rw [cy,if_pos rfl,Nat.add_comm]
        exact Nat.add_le_add_left (one_loss mx cx) _
      · have h := ih mx my
        omega

theorem internal_obstruction (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (v : Nat) (pos : 0 < edges e (vs.filter (fun y => !e v y))) :
    degree e vs v ≤ edges e (vs.filter (fun y => !e v y)) + neighborLoss e vs v + 1 := by
  let outside := vs.filter (fun y => !e v y)
  have sub : outside ⊆ vs := List.filter_sublist.subset
  have s : SymmetricOn e outside := fun i hi j hj => sym i (sub hi) j (sub hj)
  have f : NoTriangles e outside := fun i hi j hj k hk =>
    free i (sub hi) j (sub hj) k (sub hk)
  obtain ⟨x,hx,y,hy,edge⟩ := positive_edge pos
  have ne : x ≠ y := by
    intro eq
    subst y
    rw [loopless free (sub hx)] at edge
    contradiction
  have inner := incident_pair_bound s f hx hy edge
  have outer := disjoint_degree sym free (sub hx) (sub hy) edge
    (vs.filter (e v)) List.filter_sublist.subset
  have dx := split_degree e vs (e v) x
  have dy := split_degree e vs (e v) y
  have losses := pair_loss (e:=e) (vs:=vs) (d:=degree e vs v)
    (c:=fun z => !e v z) (sub hx) (sub hy) (List.mem_filter.mp hx).2
    (List.mem_filter.mp hy).2 ne
  change _ ≤ degree e vs v at outer
  unfold outside at inner
  unfold neighborLoss
  omega

theorem regular_internal_lower (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {d : Nat} (reg : RegularOn e vs d) {v : Nat} (hv : v ∈ vs)
    (pos : 0 < edges e (vs.filter (fun y => !e v y))) :
    d ≤ edges e (vs.filter (fun y => !e v y)) + 1 := by
  have bound : ∀ x ∈ vs, degree e vs x ≤ d := fun x hx => Nat.le_of_eq (reg x hx)
  have zero : neighborLoss e vs v = 0 := by
    unfold neighborLoss
    rw [reg v hv,loss_zero_iff bound vs (fun _ h => h)]
    exact fun x hx _ => reg x hx
  have lower := internal_obstruction sym free v pos
  rw [reg v hv,zero,Nat.add_zero] at lower
  exact lower

theorem local_tight_only_five (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : LocalSharp e vs) (pos : edges e vs < peak vs.length) :
    peak vs.length - edges e vs = 1 ∧ vs.length = 5 ∧ RegularOn e vs 2 := by
  obtain ⟨size,reg⟩ := local_tight_class sym free tight pos
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (show 0 < vs.length by omega)
  have maximal : ∀ y ∈ vs, degree e vs y ≤ degree e vs v := by
    intro y hy
    rw [reg y hy,reg v hv]; exact Nat.le_refl _
  have inside := local_tight_inside sym free tight hv maximal
  have lower := regular_internal_lower sym free reg hv (by omega)
  have one : peak vs.length - edges e vs = 1 := by omega
  rw [one] at reg
  exact ⟨one,by omega,reg⟩

theorem tight_only_five (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (tight : TightEdits e vs) (pos : edges e vs < peak vs.length) :
    peak vs.length - edges e vs = 1 ∧ vs.length = 5 ∧ RegularOn e vs 2 :=
  local_tight_only_five sym free (global_local tight) pos

def crossing (g : Graph) (s : Nat → Bool) : Graph :=
  fun i j => cutGraph s i j && g i j

theorem crossing_split (g : Graph) (s : Nat → Bool) (xs : List Nat) :
    edges g xs = edges (internal g s) xs + edges (crossing g s) xs := by
  let empty : Graph := fun _ _ => false
  have zero := independent_edges empty xs (fun _ _ _ _ => rfl)
  rw [← Nat.add_zero (edges g xs),← zero]
  apply edge_identity
  intro i j
  unfold empty internal crossing
  cases cutGraph s i j <;> cases g i j <;> rfl

theorem crossing_capacity (sym : SymmetricOn e vs) (s : Nat → Bool)
    {d : Nat} (bound : ∀ i ∈ vs, degree e vs i ≤ d)
    (cov : Cover (crossing e s) vs c) :
    edges (crossing e s) vs ≤ (vs.filter c).length * d := by
  have sc : SymmetricOn (crossing e s) vs := by
    intro i hi j hj
    unfold crossing cutGraph
    rw [sym i hi j hj]
    cases s i <;> cases s j <;> rfl
  have bc : ∀ i ∈ vs, degree (crossing e s) vs i ≤ d := by
    intro i hi
    apply Nat.le_trans _ (bound i hi)
    unfold degree crossing
    rw [← List.filter_filter]
    exact List.length_filter_le _ _
  have cost := internal_cost sc cov
  have cap := charge_bound (c:=c) bc vs (fun _ h => h)
  omega

theorem five_cut_arithmetic (a b t : Nat) (size : a+b = 5)
    (left : t ≤ a*2) (right : t ≤ b*2) : 2*t+3 ≤ 5+a*b := by
  have cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem five_regular_tight (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (size : vs.length = 5) (reg : RegularOn e vs 2) : TightEdits e vs := by
  have hs := regular_handshake sym free reg
  rw [size] at hs
  have count : edges e vs = 5 := by omega
  have bound : ∀ i ∈ vs, degree e vs i ≤ 2 := fun i hi => Nat.le_of_eq (reg i hi)
  intro s
  have left := crossing_capacity sym s bound (c:=s) (by
    intro i _ j _ h
    cases a : s i <;> cases b : s j <;> simp [crossing,cutGraph,a,b] at *)
  have right := crossing_capacity sym s bound (c:=fun i => !s i) (by
    intro i _ j _ h
    cases a : s i <;> cases b : s j <;> simp [crossing,cutGraph,a,b] at *)
  have cap := five_cut_arithmetic _ _ _ ((split_count s vs).trans size) left right
  have split := crossing_split e s vs
  have balance := cut_balance e s vs
  rw [cut_size] at balance
  rw [edit_count,size,show peak 5 = 6 by decide]
  omega

theorem positive_tight_iff (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (pos : edges e vs < peak vs.length) :
    TightEdits e vs ↔ vs.length = 5 ∧ RegularOn e vs 2 :=
  ⟨fun tight => (tight_only_five sym free tight pos).2,
    fun h => five_regular_tight sym free h.1 h.2⟩

theorem neighborhood_gap (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v)
    (strict : edges (edits e (e v)) vs < 3 * (peak vs.length - edges e vs)) :
    edges (edits e (e v)) vs + 2 ≤ 3 * (peak vs.length - edges e vs) := by
  have eq := edit_decomposition sym free hv maximal
  omega

theorem two_edit_witness (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (large : 2 ≤ peak vs.length - edges e vs) :
    ∃ v ∈ vs, (∀ x ∈ vs, degree e vs x ≤ degree e vs v) ∧
      edges (edits e (e v)) vs + 2 ≤ 3 * (peak vs.length - edges e vs) := by
  apply Classical.byContradiction
  intro no
  have tight : LocalSharp e vs := by
    intro v hv maximal
    apply Nat.le_of_not_gt
    intro strict
    exact no ⟨v,hv,maximal,neighborhood_gap sym free hv maximal strict⟩
  have eq := (local_tight_only_five sym free tight (by omega)).1
  omega

theorem two_edit_saving (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (large : 2 ≤ peak vs.length - edges e vs) :
    ∃ s, edges (edits e s) vs + 2 ≤ 3*(peak vs.length - edges e vs) := by
  obtain ⟨v,_,_,bound⟩ := two_edit_witness sym free large
  exact ⟨e v,bound⟩

theorem local_global_iff (sym : SymmetricOn e vs) (free : NoTriangles e vs) :
    LocalSharp e vs ↔ TightEdits e vs := by
  refine ⟨fun h => ?_,global_local⟩
  by_cases pos : edges e vs < peak vs.length
  · exact (positive_tight_iff sym free pos).mpr (local_tight_only_five sym free h pos).2
  · intro s
    omega

theorem beyond_one_saving (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (large : 2 ≤ peak vs.length - edges e vs) :
    ∃ s, edges (edits e s) vs + 1 ≤ 3*(peak vs.length - edges e vs) := by
  obtain ⟨s,h⟩ := two_edit_saving sym free large
  exact ⟨s,by omega⟩

def savesTwo (g : Graph) (xs : List Nat) (v : Nat) : Bool :=
  xs.all (fun x => decide (degree g xs x ≤ degree g xs v)) &&
    decide (edges (edits g (g v)) xs + 2 ≤ 3 * (peak xs.length - edges g xs))

def findSaving (g : Graph) (xs : List Nat) := xs.find? (savesTwo g xs)

theorem savesTwo_spec (g : Graph) (xs : List Nat) (v : Nat) :
    savesTwo g xs v = true ↔ (∀ x ∈ xs, degree g xs x ≤ degree g xs v) ∧
      edges (edits g (g v)) xs + 2 ≤ 3 * (peak xs.length - edges g xs) := by
  simp only [savesTwo,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]

theorem saving_sound {v : Nat} (hit : findSaving e vs = some v) :
    v ∈ vs ∧ (∀ x ∈ vs, degree e vs x ≤ degree e vs v) ∧
      edges (edits e (e v)) vs + 2 ≤ 3 * (peak vs.length - edges e vs) := by
  unfold findSaving at hit
  exact ⟨List.mem_of_find?_eq_some hit,(savesTwo_spec _ _ _).mp (List.find?_some hit)⟩

theorem saving_complete (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (large : 2 ≤ peak vs.length - edges e vs) : (findSaving e vs).isSome = true := by
  obtain ⟨v,hv,ok⟩ := two_edit_witness sym free large
  exact List.find?_isSome.mpr ⟨v,hv,(savesTwo_spec _ _ _).mpr ok⟩

theorem no_saving_iff (sym : SymmetricOn e vs) (free : NoTriangles e vs) :
    findSaving e vs = none ↔ TightEdits e vs := by
  rw [← local_global_iff sym free,findSaving,List.find?_eq_none]
  constructor
  · intro no v hv maximal
    apply Nat.le_of_not_gt
    intro lt
    exact no v hv ((savesTwo_spec _ _ _).mpr
      ⟨maximal,neighborhood_gap sym free hv maximal lt⟩)
  · intro tight v hv hit
    obtain ⟨maximal,better⟩ := (savesTwo_spec _ _ _).mp hit
    have lower := tight v hv maximal
    omega

theorem pentagon_no_saving : findSaving pentagon five = none := by decide

theorem empty_square_saving : findSaving (fun _ _ => false) [0,1,2,3] = some 0 := by decide

theorem peak_step (n : Nat) : peak (n+1) = peak n + (n+1)/2 := by
  unfold peak
  rw [show (n+1+1)/2 = n/2+1 by omega,Nat.mul_succ,Nat.mul_comm ((n+1)/2) (n/2)]

theorem half_product_gap (a b : Nat) :
    (a+b)/2 + a*b ≤ a + peak (a+b) := by
  have bound := product_bound (a+1) b
  rw [show a+1+b = a+b+1 by omega,peak_step,Nat.succ_mul] at bound
  omega

theorem half_cut_gap (s : Nat → Bool) (xs : List Nat) :
    xs.length/2 ≤ (xs.filter s).length + cutLoss s xs := by
  have bound := half_product_gap (xs.filter s).length (xs.filter (fun y => !s y)).length
  rw [split_count,← cut_size] at bound
  unfold cutLoss
  omega

theorem obstruction_budget (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v)
    (pos : 0 < edges (internal e (e v)) vs) :
    degree e vs v + cutLoss (e v) vs ≤ peak vs.length - edges e vs + 1 := by
  have account := deficit_decomposition sym free hv maximal
  have zero := (near_bipartite sym free hv maximal (k:=peak vs.length) (by omega)).1
  rw [internal_size,zero,Nat.zero_add] at pos account
  have lower := internal_obstruction sym free v pos
  omega

theorem dense_independent (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {v : Nat} (hv : v ∈ vs) (maximal : ∀ x ∈ vs, degree e vs x ≤ degree e vs v)
    (dense : peak vs.length - edges e vs + 1 < vs.length/2) :
    edges (internal e (e v)) vs = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  have budget := obstruction_budget sym free hv maximal pos
  have half := half_cut_gap (e v) vs
  change vs.length/2 ≤ degree e vs v + cutLoss (e v) vs at half
  omega

theorem dense_completion (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (dense : peak vs.length - edges e vs + 1 < vs.length/2) :
    ∃ s, (∀ x ∈ vs, ∀ y ∈ vs, e x y = true → cutGraph s x y = true) ∧
      edges (edits e s) vs ≤ peak vs.length - edges e vs := by
  cases vs with
  | nil => simp at dense
  | cons x xs =>
    let vertices := x :: xs
    let v := Discovery.pick (degree e vertices) x xs
    have hv : v ∈ vertices := Discovery.pick_mem _ _ _
    have maximal : ∀ y ∈ vertices, degree e vertices y ≤ degree e vertices v :=
      fun _ hy => Discovery.pick_max _ _ _ hy
    have zero := dense_independent sym free hv maximal dense
    have si : SymmetricOn (internal e (e v)) vertices := by
      intro i hi j hj
      unfold internal cutGraph
      rw [sym i hi j hj]
      cases e v i <;> cases e v j <;> rfl
    have diag : ∀ i ∈ vertices, internal e (e v) i i = false := by
      intro i hi
      simp [internal,loopless free hi]
    have none := zero_edges si diag zero
    refine ⟨e v,?_,?_⟩
    · intro i hi j hj edge
      have h := none i hi j hj
      simpa [internal,edge] using h
    · have eq := cut_balance e (e v) (x :: xs)
      have ub := cut_bound (e v) (x :: xs)
      rw [edit_count]
      unfold vertices at zero
      omega

theorem linear_edit_bound (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {k : Nat} (near : peak vs.length ≤ edges e vs + k) (size : 2*k+4 ≤ vs.length) :
    ∃ s, edges (internal e s) vs = 0 ∧ edges (missing e s) vs ≤ k := by
  obtain ⟨s,cross,budget⟩ := dense_completion sym free (by omega)
  have zero : edges (internal e s) vs = 0 := by
    apply independent_edges
    intro x hx y hy
    cases edge : e x y with
    | false => simp [internal,edge]
    | true => simp [internal,cross x hx y hy edge]
  rw [edit_count] at budget
  exact ⟨s,zero,by omega⟩

theorem obstruction_order (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    (bad : ∀ s, 0 < edges (internal e s) vs) :
    vs.length ≤ 2*(peak vs.length - edges e vs)+3 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨s,zero,_⟩ := linear_edit_bound sym free
    (k:=peak vs.length - edges e vs) (by omega) (by omega)
  have pos := bad s
  omega

theorem pentagon_boundary :
    five.length = 2*(peak five.length - edges pentagon five)+3 ∧
    ∀ s, 0 < edges (internal pentagon s) five := by
  refine ⟨by decide,?_⟩
  intro s
  have lower := pentagon_lower s
  rw [edit_count] at lower
  have eq := cut_balance pentagon s five
  have cap := cut_bound s five
  have deficit := pentagon_deficit
  omega

def cycleClass (a i : Nat) : Nat :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 4
  else if i < 3+a then 3 else 2

def subdivided (a : Nat) : Graph := fun i j => pentagon (cycleClass a i) (cycleClass a j)

theorem cycleClass_mem (a i : Nat) : cycleClass a i ∈ five := by
  unfold cycleClass
  repeat' split
  all_goals decide

theorem subdivided_sym (a : Nat) (xs : List Nat) : SymmetricOn (subdivided a) xs :=
  fun i _ j _ => pentagon_sym _ (cycleClass_mem a i) _ (cycleClass_mem a j)

theorem subdivided_free (a : Nat) (xs : List Nat) : NoTriangles (subdivided a) xs :=
  fun i _ j _ k _ => pentagon_free _ (cycleClass_mem a i) _ (cycleClass_mem a j)
    _ (cycleClass_mem a k)

def leftBlock (a : Nat) := List.range' 3 a
def rightBlock (a b : Nat) := List.range' (3+a) b

theorem block_range (a b : Nat) :
    List.range (3+a+b) = 0 :: 1 :: 2 :: (leftBlock a ++ rightBlock a b) := by
  have eq : leftBlock a ++ rightBlock a b = List.range' 3 (a+b) := by
    have h := List.range'_append (s:=3) (m:=a) (n:=b) (step:=1)
    rw [Nat.one_mul] at h
    exact h
  rw [eq,List.range_eq_range',show 3+a+b = (a+b)+3 by omega]
  rfl

theorem left_limits {a i : Nat} (h : i ∈ leftBlock a) : 3 ≤ i ∧ i < 3+a := by
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp h
  omega

theorem right_limits {a b i : Nat} (h : i ∈ rightBlock a b) : 3+a ≤ i := by
  obtain ⟨j,_,rfl⟩ := List.mem_range'.mp h
  omega

theorem left_class {a i : Nat} (h : i ∈ leftBlock a) : cycleClass a i = 3 := by
  have limits := left_limits h
  unfold cycleClass
  repeat' split
  all_goals omega

theorem right_class {a b i : Nat} (h : i ∈ rightBlock a b) : cycleClass a i = 2 := by
  have limits := right_limits h
  unfold cycleClass
  repeat' split
  all_goals omega

theorem block_edges (a b : Nat) :
    edges (subdivided a) (leftBlock a ++ rightBlock a b) = a*b := by
  have eq : ∀ i ∈ leftBlock a ++ rightBlock a b, ∀ j ∈ leftBlock a ++ rightBlock a b,
      subdivided a i j = crossEdge (3+a) i j := by
    intro i hi j hj
    unfold subdivided crossEdge
    rcases List.mem_append.mp hi with l | r
    · rw [left_class l]
      have il := left_limits l
      rcases List.mem_append.mp hj with m | n
      · rw [left_class m]
        have jl := left_limits m
        simp [pentagon]; omega
      · rw [right_class n]
        have jr := right_limits n
        simp [pentagon]; omega
    · rw [right_class r]
      have ir := right_limits r
      rcases List.mem_append.mp hj with m | n
      · rw [left_class m]
        have jl := left_limits m
        simp [pentagon]; omega
      · rw [right_class n]
        have jr := right_limits n
        simp [pentagon]; omega
  rw [edges_congr eq,cut_count _ _ _ (fun _ h => (left_limits h).2)
    (fun _ h => right_limits h)]
  simp [leftBlock,rightBlock]

theorem uniform_degree (g : Graph) (xs : List Nat) (i : Nat) (v : Bool)
    (all : ∀ j ∈ xs, g i j = v) : degree g xs i = if v then xs.length else 0 := by
  cases v with
  | false =>
    have zero := List.filter_eq_nil_iff.mpr (show ∀ j ∈ xs, ¬ g i j = true from
      fun j hj => by rw [all j hj]; decide)
    simp [degree,zero]
  | true => simp [degree,List.filter_eq_self.mpr all]

theorem block_degree (a b i : Nat) :
    degree (subdivided a) (leftBlock a ++ rightBlock a b) i =
      (if pentagon (cycleClass a i) 3 then a else 0) +
      (if pentagon (cycleClass a i) 2 then b else 0) := by
  have x := uniform_degree (subdivided a) (leftBlock a) i (pentagon (cycleClass a i) 3)
    (fun _ h => by rw [subdivided,left_class h])
  have y := uniform_degree (subdivided a) (rightBlock a b) i (pentagon (cycleClass a i) 2)
    (fun _ h => by rw [subdivided,right_class h])
  unfold degree at *
  rw [List.filter_append,List.length_append,x,y]
  simp [leftBlock,rightBlock]

theorem subdivision_count (a b : Nat) :
    edges (subdivided a) (List.range (3+a+b)) = (a+1)*(b+1)+1 := by
  rw [block_range,edges,edges,edges,block_edges]
  simp only [degree_cons,block_degree]
  simp [subdivided,cycleClass,pentagon,Nat.succ_mul,Nat.mul_succ]
  omega

theorem odd_cycle_obstruction (sym : SymmetricOn e vs) (free : NoTriangles e vs)
    {a b c d f : Nat} (ha : a ∈ vs) (hb : b ∈ vs) (hc : c ∈ vs) (hd : d ∈ vs)
    (hf : f ∈ vs) (ab : e a b = true) (bc : e b c = true) (cd : e c d = true)
    (df : e d f = true) (fa : e f a = true) (s : Nat → Bool) :
    0 < edges (internal e s) vs := by
  apply Nat.pos_of_ne_zero
  intro zero
  have si : SymmetricOn (internal e s) vs := by
    intro i hi j hj
    unfold internal cutGraph
    rw [sym i hi j hj]
    cases s i <;> cases s j <;> rfl
  have diag : ∀ i ∈ vs, internal e s i i = false := by
    intro i hi
    simp [internal,loopless free hi]
  have no := zero_edges si diag zero
  have flip : ∀ i ∈ vs, ∀ j ∈ vs, e i j = true → s i = !(s j) := by
    intro i hi j hj edge
    have h := no i hi j hj
    cases x : s i <;> cases y : s j <;> simp [internal,cutGraph,edge,x,y] at h ⊢
  have h := flip a ha b hb ab
  rw [flip b hb c hc bc,flip c hc d hd cd,flip d hd f hf df,flip f hf a ha fa] at h
  cases s a <;> simp_all

theorem subdivision_obstruction {a b : Nat} (ha : 0 < a) (hb : 0 < b) (s : Nat → Bool) :
    0 < edges (internal (subdivided a) s) (List.range (3+a+b)) := by
  have l : cycleClass a 3 = 3 := by
    unfold cycleClass
    repeat' split
    all_goals omega
  have r : cycleClass a (3+a) = 2 := by
    unfold cycleClass
    repeat' split
    all_goals omega
  apply odd_cycle_obstruction (subdivided_sym _ _) (subdivided_free _ _)
    (a:=0) (b:=1) (c:=3+a) (d:=3) (f:=2)
  all_goals first | (apply List.mem_range.mpr; omega) | (simp only [subdivided,l,r]; rfl)

theorem boundary_family {k : Nat} (pos : 0 < k) :
    ∃ g : Graph, SymmetricOn g (List.range (2*k+3)) ∧ NoTriangles g (List.range (2*k+3)) ∧
      edges g (List.range (2*k+3)) + k = peak (2*k+3) ∧
      ∀ s, 0 < edges (internal g s) (List.range (2*k+3)) := by
  refine ⟨subdivided k,subdivided_sym _ _,subdivided_free _ _,?_,?_⟩
  · rw [show 2*k+3 = 3+k+k by omega,subdivision_count,peak,
      show (3+k+k)/2 = k+1 by omega,show (3+k+k+1)/2 = k+2 by omega,
      Nat.mul_succ (k+1) (k+1)]
    omega
  · rw [show 2*k+3 = 3+k+k by omega]
    exact subdivision_obstruction pos pos

def core (a b : Nat) := 1 :: 2 :: (leftBlock a ++ rightBlock a b)

def naturalSide (a i : Nat) : Bool := decide (cycleClass a i = 1 ∨ cycleClass a i = 3)

theorem core_size (a b : Nat) : (core a b).length = a+b+2 := by
  simp [core,leftBlock,rightBlock]

theorem ordinary_classes {a b i : Nat} (h : i ∈ leftBlock a ++ rightBlock a b) :
    cycleClass a i = 3 ∨ cycleClass a i = 2 := by
  rcases List.mem_append.mp h with l | r
  · exact Or.inl (left_class l)
  · exact Or.inr (right_class r)

theorem natural_match {a b i j : Nat} (hi : i ∈ core a b)
    (hj : j ∈ leftBlock a ++ rightBlock a b) :
    edits (subdivided a) (naturalSide a) i j = false := by
  have ci : cycleClass a i = 1 ∨ cycleClass a i = 4 ∨
      cycleClass a i = 3 ∨ cycleClass a i = 2 := by
    simp only [core,List.mem_cons] at hi
    rcases hi with rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ordinary_classes h))
  unfold edits cutGraph naturalSide subdivided
  rcases ci with h | h | h | h <;> rcases ordinary_classes hj with k | k <;>
    rw [h,k] <;> decide

theorem natural_core_cost (a b : Nat) :
    edges (edits (subdivided a) (naturalSide a)) (core a b) = 1 := by
  let g := edits (subdivided a) (naturalSide a)
  let rest := leftBlock a ++ rightBlock a b
  have matchAll : ∀ i ∈ core a b, ∀ j ∈ rest, g i j = false :=
    fun _ hi _ hj => natural_match hi hj
  have zero := independent_edges g rest (fun i hi => matchAll i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
  have one := uniform_degree g rest 1 false (matchAll 1 (by simp [core]))
  have two := uniform_degree g rest 2 false (matchAll 2 (by simp [core]))
  change edges g (1 :: 2 :: rest) = 1
  rw [edges,edges,degree_cons,zero,one,two]
  rfl

theorem cut_disagreement (s t : Nat → Bool) (xs : List Nat) :
    edges (edits (cutGraph s) t) xs = edges (cutGraph (fun i => s i != t i)) xs := by
  apply edges_congr
  intro i _ j _
  simp only [edits,cutGraph]
  cases s i <;> cases s j <;> cases t i <;> cases t j <;> rfl

theorem edit_triangle (g : Graph) (s t : Nat → Bool) (xs : List Nat) :
    edges (edits (cutGraph s) t) xs ≤ edges (edits g s) xs + edges (edits g t) xs := by
  have row (x : Nat) (ys : List Nat) :
      degree (edits (cutGraph s) t) ys x ≤ degree (edits g s) ys x + degree (edits g t) ys x := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      rw [degree_cons,degree_cons,degree_cons]
      unfold edits at *
      cases g x y <;> cases cutGraph s x y <;> cases cutGraph t x y <;>
        simp [Bool.toNat] <;> omega
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [edges,edges,edges]
    have h := row x xs
    omega

theorem cut_gap (s : Nat → Bool) (xs : List Nat) :
    edges (cutGraph s) xs = 0 ∨ xs.length ≤ edges (cutGraph s) xs + 1 := by
  rw [cut_size]
  have sum := split_count s xs
  generalize (xs.filter s).length = a at *
  generalize (xs.filter (fun i => !s i)).length = b at *
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      right
      rw [Nat.succ_mul,Nat.mul_succ]
      omega

def agreesCore (a b : Nat) (s : Nat → Bool) : Prop :=
  ∀ i ∈ core a b, ∀ j ∈ core a b, cutGraph s i j = cutGraph (naturalSide a) i j

theorem different_core_cost (a b : Nat) (s : Nat → Bool) (diff : ¬ agreesCore a b s) :
    a+b ≤ edges (edits (subdivided a) s) (core a b) := by
  have bound := edit_triangle (subdivided a) (naturalSide a) s (core a b)
  rw [natural_core_cost,cut_disagreement] at bound
  rcases cut_gap (fun i => naturalSide a i != s i) (core a b) with zero | large
  · exfalso
    apply diff
    rw [← cut_disagreement] at zero
    have sym : SymmetricOn (edits (cutGraph (naturalSide a)) s) (core a b) := by
      intro i _ j _
      simp only [edits,cutGraph]
      cases naturalSide a i <;> cases naturalSide a j <;> cases s i <;> cases s j <;> rfl
    have diag : ∀ i ∈ core a b, edits (cutGraph (naturalSide a)) s i i = false := by
      intro i _
      simp [edits,cutGraph]
    intro i hi j hj
    have eq := zero_edges sym diag zero i hi j hj
    exact Eq.symm (by simpa [edits] using eq)
  · rw [core_size] at large
    omega

theorem aligned_degree (a b : Nat) (s : Nat → Bool) (h : agreesCore a b s) :
    degree (edits (subdivided a) s) (core a b) 0 =
      1 + (if s 0 = s 1 then b else a) := by
  have row (i : Nat) (hi : i ∈ core a b) :
      s i = (if naturalSide a i then s 1 else !(s 1)) := by
    have eq := h 1 (by simp [core]) i hi
    rw [cutGraph,cutGraph,show naturalSide a 1 = true by rfl] at eq
    cases t : naturalSide a i <;> cases u : s 1 <;> cases w : s i <;> simp_all
  have left := uniform_degree (edits (subdivided a) s) (leftBlock a) 0 (s 0 != s 1) (by
    intro i hi
    have eq := row i (by simp [core,hi])
    simp [edits,subdivided,cutGraph,eq,naturalSide,left_class hi,
      show cycleClass a 0 = 0 by rfl,pentagon])
  have right := uniform_degree (edits (subdivided a) s) (rightBlock a b) 0 (s 0 != !(s 1)) (by
    intro i hi
    have eq := row i (by simp [core,hi])
    simp [edits,subdivided,cutGraph,eq,naturalSide,right_class hi,
      show cycleClass a 0 = 0 by rfl,pentagon])
  have two : s 2 = !(s 1) := row 2 (by simp [core])
  have sum : degree (edits (subdivided a) s) (leftBlock a ++ rightBlock a b) 0 =
      degree (edits (subdivided a) s) (leftBlock a) 0 +
      degree (edits (subdivided a) s) (rightBlock a b) 0 := by
    simp [degree,List.filter_append]
  rw [core,degree_cons,degree_cons,sum,left,right]
  simp only [edits,cutGraph,show subdivided a 0 1 = true by rfl,
    show subdivided a 0 2 = true by rfl,two]
  cases s 0 <;> cases s 1 <;> simp [leftBlock,rightBlock] <;> omega

theorem aligned_cost (a b : Nat) (s : Nat → Bool) (h : agreesCore a b s) :
    edges (edits (subdivided a) s) (List.range (3+a+b)) =
      (if s 0 = s 1 then b else a) + 2 := by
  have eq : edges (edits (subdivided a) s) (core a b) = 1 := by
    rw [← natural_core_cost a b]
    apply edges_congr
    intro i hi j hj
    rw [edits,edits,h i hi j hj]
  rw [block_range]
  change edges _ (0 :: core a b) = _
  rw [edges,eq,aligned_degree a b s h]
  omega

def cheaperSide (a b i : Nat) : Bool :=
  if i = 0 then decide (b ≤ a) else naturalSide a i

theorem cheaper_agrees (a b : Nat) : agreesCore a b (cheaperSide a b) := by
  have same (i : Nat) (hi : i ∈ core a b) : cheaperSide a b i = naturalSide a i := by
    have ne : i ≠ 0 := by
      simp only [core,List.mem_cons,List.mem_append] at hi
      rcases hi with h | h | h | h
      · omega
      · omega
      · have := left_limits h; omega
      · have := right_limits h; omega
    simp [cheaperSide,ne]
  intro i hi j hj
  rw [cutGraph,cutGraph,same i hi,same j hj]

theorem cheaper_cost (a b : Nat) :
    edges (edits (subdivided a) (cheaperSide a b)) (List.range (3+a+b)) = min a b + 2 := by
  rw [aligned_cost _ _ _ (cheaper_agrees a b)]
  change (if decide (b ≤ a) = true then b else a) + 2 = _
  simp only [decide_eq_true_eq]
  split <;> omega

theorem small_core_lower (s : Nat → Bool) :
    3 ≤ edges (edits (subdivided 1) s) (List.range 5) := by
  have reg : RegularOn (subdivided 1) (List.range 5) 2 := by
    intro i hi
    have lt := List.mem_range.mp hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide
  exact five_regular_tight (subdivided_sym _ _) (subdivided_free _ _) rfl reg s

theorem subdivision_optimal {a b : Nat} (ha : 0 < a) (hb : 0 < b) (s : Nat → Bool) :
    min a b + 2 ≤ edges (edits (subdivided a) s) (List.range (3+a+b)) := by
  by_cases h : agreesCore a b s
  · rw [aligned_cost a b s h]
    split <;> omega
  by_cases small : a = 1 ∧ b = 1
  · obtain ⟨rfl,rfl⟩ := small
    exact small_core_lower s
  have lower := different_core_cost a b s h
  rw [block_range]
  change _ ≤ edges _ (0 :: core a b)
  rw [edges]
  omega

theorem boundary_optimum {k : Nat} (pos : 0 < k) :
    (∃ s, edges (edits (subdivided k) s) (List.range (2*k+3)) = k+2) ∧
    ∀ s, k+2 ≤ edges (edits (subdivided k) s) (List.range (2*k+3)) := by
  rw [show 2*k+3 = 3+k+k by omega]
  exact ⟨⟨cheaperSide k k,by simpa using cheaper_cost k k⟩,
    fun s => by simpa using subdivision_optimal pos pos s⟩

def SameCut (xs : List Nat) (s t : Nat → Bool) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, cutGraph s i j = cutGraph t i j

theorem same_from_anchor {xs : List Nat} {s t : Nat → Bool} (v : Nat)
    (row : ∀ i ∈ xs, cutGraph s v i = cutGraph t v i) : SameCut xs s t := by
  intro i hi j hj
  have a := row i hi
  have b := row j hj
  unfold cutGraph at *
  cases u : s v <;> cases w : t v <;> simp [u,w] at a b <;> simp [a,b]

theorem same_cost {xs : List Nat} {s t : Nat → Bool} (h : SameCut xs s t) (g : Graph) :
    edges (edits g s) xs = edges (edits g t) xs := by
  apply edges_congr
  intro i hi j hj
  rw [edits,edits,h i hi j hj]

def endpointSide (i : Nat) : Bool := decide (i = 1 ∨ i = 2)

theorem endpoint_row (a i : Nat) :
    subdivided a 0 i = cutGraph endpointSide 0 i := by
  simp only [subdivided,show cycleClass a 0 = 0 by rfl,cutGraph,endpointSide]
  unfold cycleClass
  repeat' split
  all_goals simp [pentagon] <;> omega

theorem zero_vertex_cost {a b : Nat} {s : Nat → Bool}
    (zero : degree (edits (subdivided a) s) (core a b) 0 = 0) :
    SameCut (List.range (3+a+b)) s endpointSide := by
  apply same_from_anchor 0
  intro i hi
  rw [block_range] at hi
  rcases List.mem_cons.mp hi with rfl | mem
  · simp [cutGraph]
  · have empty := List.eq_nil_of_length_eq_zero zero
    have e := List.filter_eq_nil_iff.mp empty i mem
    rw [edits,endpoint_row] at e
    symm; simpa using e

theorem block_not_endpoint {a b i : Nat} (h : i ∈ leftBlock a ++ rightBlock a b) :
    endpointSide i = false := by
  have le : 3 ≤ i := by
    rcases List.mem_append.mp h with l | r
    · exact (left_limits l).1
    · have := right_limits r; omega
  simp [endpointSide]; omega

theorem endpoint_core_cost (a b : Nat) :
    edges (edits (subdivided a) endpointSide) (core a b) = a+b+a*b := by
  let g := edits (subdivided a) endpointSide
  let rest := leftBlock a ++ rightBlock a b
  have base : edges g rest = a*b := by
    rw [← block_edges a b]
    apply edges_congr
    intro i hi j hj
    simp [g,edits,cutGraph,block_not_endpoint hi,block_not_endpoint hj]
  have complementary : ∀ i ∈ rest, (g 1 i).toNat + (g 2 i).toNat = 1 := by
    intro i hi
    simp only [g,edits,cutGraph,block_not_endpoint hi,subdivided]
    rcases ordinary_classes hi with eq | eq <;> rw [eq] <;> rfl
  have sum (xs : List Nat) (sub : xs ⊆ rest) :
      degree g xs 1 + degree g xs 2 = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have here := complementary i (sub List.mem_cons_self)
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      rw [degree_cons,degree_cons,List.length_cons]
      omega
  have total := sum rest (fun _ h => h)
  have size : rest.length = a+b := by simp [rest,leftBlock,rightBlock]
  change edges g (1 :: 2 :: rest) = _
  rw [edges,edges,degree_cons,base,show g 1 2 = false by rfl,Bool.toNat_false]
  omega

theorem changed_split_lower {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    {s : Nat → Bool} (diff : ¬ agreesCore a b s) :
    a+b+1 ≤ edges (edits (subdivided a) s) (List.range (3+a+b)) := by
  have lower := different_core_cost a b s diff
  by_cases zero : degree (edits (subdivided a) s) (core a b) 0 = 0
  · rw [same_cost (zero_vertex_cost zero),block_range]
    change _ ≤ edges _ (0 :: core a b)
    rw [edges,endpoint_core_cost]
    have pos := Nat.mul_pos ha hb
    omega
  · rw [block_range]
    change _ ≤ edges _ (0 :: core a b)
    rw [edges]
    omega

def OptimalSplit (a b : Nat) (s : Nat → Bool) : Prop :=
  edges (edits (subdivided a) s) (List.range (3+a+b)) = min a b + 2

theorem optimal_keeps_core {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (big : 2 ≤ max a b) {s : Nat → Bool} (opt : OptimalSplit a b s) :
    agreesCore a b s := by
  apply Classical.byContradiction
  intro diff
  have lower := changed_split_lower ha hb diff
  unfold OptimalSplit at opt
  omega

theorem optimal_split_iff {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (big : 2 ≤ max a b) (s : Nat → Bool) :
    OptimalSplit a b s ↔ agreesCore a b s ∧
      (if s 0 = s 1 then b else a) = min a b := by
  constructor
  · intro opt
    have h := optimal_keeps_core ha hb big opt
    exact ⟨h,Nat.add_right_cancel ((aligned_cost a b s h).symm.trans opt)⟩
  · rintro ⟨h,eq⟩
    unfold OptimalSplit
    rw [aligned_cost _ _ _ h,eq]

theorem same_extension {a b : Nat} {s t : Nat → Bool}
    (hs : agreesCore a b s) (ht : agreesCore a b t)
    (same : cutGraph s 1 0 = cutGraph t 1 0) :
    SameCut (List.range (3+a+b)) s t := by
  apply same_from_anchor 1
  intro i hi
  rw [block_range] at hi
  rcases List.mem_cons.mp hi with rfl | mem
  · exact same
  · have one : 1 ∈ core a b := List.mem_cons_self
    exact (hs 1 one i mem).trans (ht 1 one i mem).symm

theorem unequal_unique {a b : Nat} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b)
    {s : Nat → Bool} (opt : OptimalSplit a b s) :
    SameCut (List.range (3+a+b)) s (cheaperSide a b) := by
  obtain ⟨h,eq⟩ := (optimal_split_iff ha hb (by omega) s).mp opt
  apply same_extension h (cheaper_agrees a b)
  change (s 1 != s 0) = (true != decide (b ≤ a))
  split at eq
  · next e =>
      rw [e,decide_eq_true (show b ≤ a by omega)]
      simp
  · next e =>
      rw [decide_eq_false (show ¬ b ≤ a by omega)]
      simp [Ne.symm e]

theorem equal_optimal (k : Nat) (s : Nat → Bool) (h : agreesCore k k s) :
    OptimalSplit k k s := by
  unfold OptimalSplit
  rw [aligned_cost _ _ _ h]
  simp

theorem equal_distinct (k : Nat) :
    ¬ SameCut (List.range (3+k+k)) (naturalSide k) (cheaperSide k k) := by
  intro eq
  have h := eq 0 (by simp; omega) 1 (by simp; omega)
  change (false != true) = (decide (k ≤ k) != true) at h
  simp at h

theorem optimal_unique_iff {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (∀ s, OptimalSplit a b s → SameCut (List.range (3+a+b)) s (cheaperSide a b)) ↔ a ≠ b := by
  constructor
  · intro all eq
    subst b
    exact equal_distinct a (all _ (equal_optimal a _ (fun _ _ _ _ => rfl)))
  · intro ne _ opt
    exact unequal_unique ha hb ne opt

theorem equal_two_cuts {k : Nat} (big : 2 ≤ k) {s : Nat → Bool}
    (opt : OptimalSplit k k s) :
    SameCut (List.range (3+k+k)) s (naturalSide k) ∨
    SameCut (List.range (3+k+k)) s (cheaperSide k k) := by
  have h := optimal_keeps_core (by omega) (by omega) (by omega) opt
  cases e : cutGraph s 1 0 with
  | false =>
    right
    apply same_extension h (cheaper_agrees k k)
    rw [e]
    change false = (true != decide (k ≤ k))
    simp
  | true =>
    left
    exact same_extension h (fun _ _ _ _ => rfl) e

def fiveAssignments : List (Bool × Bool × Bool × Bool) :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].flatMap fun c => [false,true].map fun d => (a,b,c,d)

def anchoredFive (p : Bool × Bool × Bool × Bool) : Nat → Bool :=
  coloring false p.1 p.2.1 p.2.2.1 p.2.2.2

def bestFive := fiveAssignments.filter fun p =>
  decide (edges (edits (subdivided 1) (anchoredFive p)) (List.range 5) = 3)

theorem bestFive_count : bestFive.length = 5 ∧ bestFive.Nodup := by decide

def encodeFive (s : Nat → Bool) :=
  (cutGraph s 0 1,cutGraph s 0 2,cutGraph s 0 3,cutGraph s 0 4)

theorem anchored_rep (s : Nat → Bool) :
    SameCut (List.range 5) s (anchoredFive (encodeFive s)) := by
  apply same_from_anchor 0
  intro i hi
  have lt := List.mem_range.mp hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [cutGraph,anchoredFive,encodeFive,coloring]

theorem anchored_injective (p q : Bool × Bool × Bool × Bool)
    (h : SameCut (List.range 5) (anchoredFive p) (anchoredFive q)) : p = q := by
  have a := h 0 (by decide) 1 (by decide)
  have b := h 0 (by decide) 2 (by decide)
  have c := h 0 (by decide) 3 (by decide)
  have d := h 0 (by decide) 4 (by decide)
  simp [cutGraph,anchoredFive,coloring] at a b c d
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

theorem bestFive_spec (p : Bool × Bool × Bool × Bool) :
    p ∈ bestFive ↔ OptimalSplit 1 1 (anchoredFive p) := by
  have all : ∀ q : Bool × Bool × Bool × Bool, q ∈ fiveAssignments := by
    rintro ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [bestFive,List.mem_filter,decide_eq_true_eq,and_iff_right (all p)]
  rfl

theorem bestFive_complete (s : Nat → Bool) :
    OptimalSplit 1 1 s ↔ encodeFive s ∈ bestFive := by
  rw [bestFive_spec]
  unfold OptimalSplit
  rw [same_cost (anchored_rep s)]

def SecondCost (g : Graph) (xs : List Nat) (best next : Nat) : Prop :=
  best < next ∧ (∃ s, edges (edits g s) xs = next) ∧
    ∀ s, best < edges (edits g s) xs → next ≤ edges (edits g s) xs

def placeZero (a : Nat) (side : Bool) (i : Nat) :=
  if i = 0 then side else naturalSide a i

theorem place_agrees (a b : Nat) (side : Bool) : agreesCore a b (placeZero a side) := by
  have same (i : Nat) (hi : i ∈ core a b) : placeZero a side i = naturalSide a i := by
    have ne : i ≠ 0 := by
      simp only [core,List.mem_cons,List.mem_append] at hi
      rcases hi with h | h | h | h
      · omega
      · omega
      · have := left_limits h; omega
      · have := right_limits h; omega
    simp [placeZero,ne]
  intro i hi j hj
  rw [cutGraph,cutGraph,same i hi,same j hj]

theorem unequal_second {a b : Nat} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b) :
    SecondCost (subdivided a) (List.range (3+a+b)) (min a b + 2) (max a b + 2) := by
  refine ⟨by omega,⟨placeZero a (decide (a ≤ b)),?_⟩,?_⟩
  · rw [aligned_cost _ _ _ (place_agrees _ _ _)]
    change (if decide (a ≤ b) = true then b else a) + 2 = _
    simp only [decide_eq_true_eq]
    split <;> omega
  · intro s above
    by_cases h : agreesCore a b s
    · rw [aligned_cost _ _ _ h] at above ⊢
      by_cases eq : s 0 = s 1 <;> simp only [eq,if_true,if_false] at above ⊢ <;> omega
    · have low := changed_split_lower ha hb h
      omega

theorem degree_triangle (g : Graph) (s t : Nat → Bool) (x : Nat) (xs : List Nat) :
    degree (edits g t) xs x ≤ degree (edits g s) xs x +
      (xs.filter (fun i => cutGraph s x i != cutGraph t x i)).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [degree_cons,degree_cons,List.filter_cons]
    unfold edits at *
    cases g x i <;> cases cutGraph s x i <;> cases cutGraph t x i <;>
      simp [Bool.toNat] <;> omega

theorem disagreement_product (s t : Nat → Bool) (xs : List Nat) (x : Nat) :
    let diff := fun i => cutGraph s x i != cutGraph t x i
    edges (edits (cutGraph s) t) xs =
      (xs.filter diff).length * (xs.filter (fun i => !diff i)).length := by
  dsimp only
  rw [← cut_size]
  apply edges_congr
  intro i _ j _
  have parity : ∀ a b c d u v : Bool,
      ((a != b) != (c != d)) = (((u != a) != (v != c)) != ((u != b) != (v != d))) := by decide
  exact parity _ _ _ _ _ _

theorem changed_balanced_lower (k : Nat) (s : Nat → Bool) (h : ¬ agreesCore k k s) :
    3*k ≤ edges (edits (subdivided k) s) (List.range (3+k+k)) := by
  let t := naturalSide k
  let diff := fun i => cutGraph s 0 i != cutGraph t 0 i
  let a := ((core k k).filter diff).length
  let b := ((core k k).filter (fun i => !diff i)).length
  have size : a+b = k+k+2 := (split_count diff _).trans (core_size k k)
  have product : edges (edits (cutGraph s) t) (core k k) = a*b :=
    disagreement_product s t _ 0
  have pos : 0 < a*b := by
    apply Nat.pos_of_ne_zero
    intro eq
    have sym : SymmetricOn (edits (cutGraph s) t) (core k k) := by
      intro i _ j _
      simp only [edits,cutGraph]
      cases s i <;> cases s j <;> cases t i <;> cases t j <;> rfl
    have diag : ∀ i ∈ core k k, edits (cutGraph s) t i i = false := by
      intro i _
      simp [edits,cutGraph]
    apply h
    intro i hi j hj
    simpa [edits] using zero_edges sym diag (product.trans eq) i hi j hj
  have pa : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have pb : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have coreBound := edit_triangle (subdivided k) s t (core k k)
  rw [product,show edges (edits (subdivided k) t) (core k k) = 1 from natural_core_cost _ _] at coreBound
  have vertex := degree_triangle (subdivided k) s t 0 (core k k)
  have row : degree (edits (subdivided k) t) (core k k) 0 = 1+k := by
    rw [aligned_degree k k t (fun _ _ _ _ => rfl)]
    simp
  rw [row] at vertex
  change 1+k ≤ _ + a at vertex
  rw [block_range]
  change 3*k ≤ edges _ (0 :: core k k)
  rw [edges]
  by_cases small : b = 1
  · have old := different_core_cost k k s h
    have other := degree_triangle (subdivided k) s (placeZero k true) 0 (core k k)
    rw [aligned_degree k k _ (place_agrees _ _ _)] at other
    simp only [ite_self] at other
    have flip : ((core k k).filter (fun i => cutGraph s 0 i != cutGraph (placeZero k true) 0 i)).length = b := by
      apply congrArg List.length
      apply List.filter_congr
      intro i hi
      have e := place_agrees k k true 1 (by simp [core]) i hi
      change (true != placeZero k true i) = (true != t i) at e
      have same : placeZero k true i = t i := by simpa using e
      unfold diff
      simp only [cutGraph,same,show placeZero k true 0 = true by rfl,show t 0 = false by rfl]
      cases s 0 <;> cases s i <;> cases t i <;> rfl
    rw [flip] at other
    omega
  · have m := Nat.mul_le_mul_right (b-2) (show 1 ≤ a from pa)
    have aux := Nat.mul_sub a b 2
    rw [Nat.mul_two] at aux
    have ge := Nat.mul_le_mul_left a (show 2 ≤ b by omega)
    rw [Nat.mul_two] at ge
    omega

def moveEndpoint (k i : Nat) : Bool :=
  if i = 0 then true else if i = 1 then false else naturalSide k i

theorem moved_cost (k : Nat) :
    edges (edits (subdivided k) (moveEndpoint k)) (List.range (3+k+k)) = 3*k := by
  let g := edits (subdivided k) (moveEndpoint k)
  let rest := leftBlock k ++ rightBlock k k
  have ordinary (i : Nat) (hi : i ∈ rest) : moveEndpoint k i = naturalSide k i := by
    have le : 3 ≤ i := by
      rcases List.mem_append.mp hi with a | b
      · exact (left_limits a).1
      · have := right_limits b; omega
    simp [moveEndpoint,show i ≠ 0 by omega,show i ≠ 1 by omega]
  have tail : edges g (2 :: rest) = 0 := by
    apply independent_edges
    intro i hi j hj
    have eq (x : Nat) (hx : x ∈ 2 :: rest) : moveEndpoint k x = naturalSide k x := by
      rcases List.mem_cons.mp hx with rfl | m
      · rfl
      · exact ordinary _ m
    unfold g edits cutGraph
    rw [eq i hi,eq j hj]
    rcases List.mem_cons.mp hj with rfl | m
    · rcases List.mem_cons.mp hi with rfl | m
      · rfl
      · unfold naturalSide subdivided
        rcases ordinary_classes m with e | e <;> rw [e] <;> rfl
    · exact natural_match (List.mem_cons_of_mem _ hi) m
  have one := uniform_degree g rest 1 true (by
    intro i hi
    simp only [g,edits,cutGraph,ordinary i hi,subdivided,naturalSide]
    rcases ordinary_classes hi with e | e <;> rw [e] <;> rfl)
  have zero : degree g rest 0 = k := by
    have l := uniform_degree g (leftBlock k) 0 false (by
      intro i hi
      simp only [g,edits,cutGraph,ordinary i (List.mem_append.mpr (Or.inl hi)),
        naturalSide,subdivided,left_class hi]
      rfl)
    have r := uniform_degree g (rightBlock k k) 0 true (by
      intro i hi
      simp only [g,edits,cutGraph,ordinary i (List.mem_append.mpr (Or.inr hi)),
        naturalSide,subdivided,right_class hi]
      rfl)
    unfold degree at *
    unfold rest
    rw [List.filter_append,List.length_append,l,r]
    simp [rightBlock]
  rw [block_range]
  change edges g (0 :: 1 :: 2 :: rest) = _
  rw [edges,edges,tail,degree_cons,degree_cons,degree_cons,zero,one,
    show g 0 1 = false by rfl,show g 0 2 = false by rfl,show g 1 2 = false by rfl]
  simp [rest,leftBlock,rightBlock]
  omega

theorem balanced_second {k : Nat} (big : 2 ≤ k) :
    SecondCost (subdivided k) (List.range (3+k+k)) (k+2) (3*k) := by
  refine ⟨by omega,⟨moveEndpoint k,moved_cost k⟩,?_⟩
  intro s above
  apply changed_balanced_lower
  intro h
  rw [aligned_cost _ _ _ h] at above
  simp at above

theorem small_second : SecondCost (subdivided 1) (List.range 5) 3 5 := by
  refine ⟨by decide,⟨fun _ => false,by decide⟩,?_⟩
  have check : ∀ a b c d : Bool,
      edges (edits (subdivided 1) (anchoredFive (a,b,c,d))) (List.range 5) ≠ 4 := by decide
  intro s above
  have ne := check (cutGraph s 0 1) (cutGraph s 0 2) (cutGraph s 0 3) (cutGraph s 0 4)
  change edges (edits (subdivided 1) (anchoredFive (encodeFive s))) (List.range 5) ≠ 4 at ne
  rw [← same_cost (anchored_rep s)] at ne
  omega

def switched (a : Nat) (s : Nat → Bool) (i : Nat) := naturalSide a i != s i

def switchCount (a b : Nat) (s : Nat → Bool) :=
  ((core a b).filter (switched a s)).length

def centerCost (a b : Nat) (s : Nat → Bool) :=
  degree (edits (subdivided a) s) (core a b) 0

def splitPenalty (s : Nat → Bool) := 2 * (cutGraph s 1 2).toNat

theorem core_correction (a b : Nat) (s : Nat → Bool) :
    edges (edits (subdivided a) s) (core a b) + 1 =
      edges (edits (cutGraph (naturalSide a)) s) (core a b) + splitPenalty s := by
  let rest := leftBlock a ++ rightBlock a b
  let f := edits (subdivided a) s
  let g := edits (cutGraph (naturalSide a)) s
  have matchRow : ∀ i ∈ core a b, ∀ j ∈ rest, f i j = g i j := by
    intro i hi j hj
    have eq := natural_match hi hj
    simp only [edits,bne_eq_false_iff_eq] at eq
    unfold f g edits
    rw [eq]
  have same (i : Nat) (hi : i ∈ core a b) : degree f rest i = degree g rest i :=
    congrArg List.length (List.filter_congr (matchRow i hi))
  have tail : edges f rest = edges g rest :=
    edges_congr (fun i hi => matchRow i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
  change edges f (1 :: 2 :: rest) + 1 = edges g (1 :: 2 :: rest) + splitPenalty s
  have one : 1 ∈ core a b := by simp [core]
  have two : 2 ∈ core a b := by simp [core]
  simp only [edges,degree_cons,tail,same 1 one,same 2 two]
  have pair : (f 1 2).toNat + 1 = (g 1 2).toNat + splitPenalty s := by
    change (false != cutGraph s 1 2).toNat + 1 =
      (true != cutGraph s 1 2).toNat + 2 * (cutGraph s 1 2).toNat
    cases cutGraph s 1 2 <;> rfl
  omega

theorem switch_bound (a b : Nat) (s : Nat → Bool) :
    switchCount a b s ≤ a+b+2 := by
  rw [← core_size]
  exact List.length_filter_le _ _

theorem subdivision_formula (a b : Nat) (s : Nat → Bool) :
    edges (edits (subdivided a) s) (List.range (3+a+b)) + 1 =
      switchCount a b s * (a+b+2 - switchCount a b s) + centerCost a b s + splitPenalty s := by
  have eq := core_correction a b s
  rw [cut_disagreement,cut_size] at eq
  have sizes := split_count (switched a s) (core a b)
  rw [core_size] at sizes
  have complement : ((core a b).filter (fun i => !switched a s i)).length =
      a+b+2 - switchCount a b s := by
    unfold switchCount
    omega
  change edges (edits (subdivided a) s) (core a b) + 1 =
    switchCount a b s * ((core a b).filter (fun i => !switched a s i)).length +
      splitPenalty s at eq
  rw [complement] at eq
  rw [block_range]
  change centerCost a b s + edges (edits (subdivided a) s) (core a b) + 1 = _
  omega

def scoreSplit (a b : Nat) (s : Nat → Bool) :=
  let d := switchCount a b s
  d * (a+b+2-d) + centerCost a b s + splitPenalty s - 1

theorem score_exact (a b : Nat) (s : Nat → Bool) :
    scoreSplit a b s = edges (edits (subdivided a) s) (List.range (3+a+b)) := by
  unfold scoreSplit
  dsimp only
  rw [← subdivision_formula,Nat.add_sub_cancel]

theorem two_switch_bound {d n : Nat} (lo : 2 ≤ d) (hi : d+2 ≤ n) :
    2*(n-2) ≤ d*(n-d) := by
  have h := Nat.mul_le_mul_right (n-d-2) lo
  have e := Nat.mul_sub d (n-d) 2
  have m := Nat.mul_le_mul_left d (show 2 ≤ n-d by omega)
  rw [Nat.mul_two] at e m
  omega

theorem multiple_switch_cost {a b : Nat} {s : Nat → Bool}
    (lo : 2 ≤ switchCount a b s) (hi : switchCount a b s ≤ a+b) :
    2*(a+b) ≤ edges (edits (subdivided a) s) (List.range (3+a+b)) + 1 := by
  have lower := two_switch_bound (n:=a+b+2) lo (by omega)
  rw [subdivision_formula]
  omega

theorem switch_zero_agrees {a b : Nat} {s : Nat → Bool}
    (extreme : switchCount a b s = 0 ∨ switchCount a b s = a+b+2) :
    agreesCore a b s := by
  have eq : edges (cutGraph (switched a s)) (core a b) = 0 := by
    have size := split_count (switched a s) (core a b)
    rw [core_size] at size
    unfold switchCount at extreme
    rw [cut_size]
    rcases extreme with h | h
    · rw [h,Nat.zero_mul]
    · rw [show ((core a b).filter (fun i => !switched a s i)).length = 0 by omega,
        Nat.mul_zero]
  have sym : SymmetricOn (cutGraph (switched a s)) (core a b) := by
    intro i _ j _
    unfold cutGraph
    cases switched a s i <;> cases switched a s j <;> rfl
  have diag : ∀ i ∈ core a b, cutGraph (switched a s) i i = false := by
    intro i _
    simp [cutGraph]
  intro i hi j hj
  have same := zero_edges sym diag eq i hi j hj
  simp only [cutGraph,switched] at same ⊢
  cases u : naturalSide a i <;> cases v : naturalSide a j <;>
    cases x : s i <;> cases y : s j <;> simp [u,v,x,y] at same ⊢

theorem single_switch_product {a b : Nat} {s : Nat → Bool}
    (one : switchCount a b s = 1 ∨ switchCount a b s = a+b+1) :
    switchCount a b s * (a+b+2-switchCount a b s) = a+b+1 := by
  rcases one with h | h
  · rw [h,Nat.one_mul]; omega
  · rw [h,show a+b+2-(a+b+1) = 1 by omega,Nat.mul_one]

theorem balanced_runner_shape {k : Nat} (big : 2 ≤ k) (s : Nat → Bool)
    (cost : scoreSplit k k s = 3*k) :
    switchCount k k s = 1 ∨ switchCount k k s = k+k+1 := by
  rw [score_exact] at cost
  have bound := switch_bound k k s
  have no : ¬ (switchCount k k s = 0 ∨ switchCount k k s = k+k+2) := by
    intro extreme
    rw [aligned_cost _ _ _ (switch_zero_agrees extreme)] at cost
    simp only [ite_self] at cost
    omega
  by_cases lo : 2 ≤ switchCount k k s
  · by_cases hi : switchCount k k s ≤ k+k
    · have h := multiple_switch_cost lo hi
      omega
    · omega
  · omega

theorem balanced_runner_iff {k : Nat} (big : 2 ≤ k) (s : Nat → Bool) :
    scoreSplit k k s = 3*k ↔
      (switchCount k k s = 1 ∨ switchCount k k s = k+k+1) ∧
        centerCost k k s + splitPenalty s = k := by
  have eq := subdivision_formula k k s
  constructor
  · intro cost
    have shape := balanced_runner_shape big s cost
    rw [single_switch_product shape] at eq
    rw [score_exact] at cost
    exact ⟨shape,by omega⟩
  · rintro ⟨shape,extra⟩
    rw [single_switch_product shape] at eq
    rw [score_exact]
    omega

theorem unequal_runner_iff {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (s : Nat → Bool) :
    scoreSplit a b s = max a b + 2 ↔
      agreesCore a b s ∧ (if s 0 = s 1 then b else a) = max a b := by
  rw [score_exact]
  constructor
  · intro eq
    have h : agreesCore a b s := by
      apply Classical.byContradiction
      intro diff
      have lower := changed_split_lower (by omega : 0 < a) (by omega : 0 < b) diff
      omega
    rw [aligned_cost _ _ _ h] at eq
    exact ⟨h,by omega⟩
  · rintro ⟨h,eq⟩
    rw [aligned_cost _ _ _ h,eq]

def opposite (s : Nat → Bool) (i : Nat) := !(s i)

theorem opposite_cut (xs : List Nat) (s : Nat → Bool) : SameCut xs s (opposite s) := by
  intro i _ j _
  simp [cutGraph,opposite]

theorem opposite_switches (a b : Nat) (s : Nat → Bool) :
    switchCount a b s + switchCount a b (opposite s) = a+b+2 := by
  have eq : switched a (opposite s) = fun i => !(switched a s i) := by
    funext i
    unfold switched opposite
    cases naturalSide a i <;> cases s i <;> rfl
  unfold switchCount
  rw [eq,split_count,core_size]

theorem normalize_runner {k : Nat} (big : 2 ≤ k) (s : Nat → Bool)
    (cost : scoreSplit k k s = 3*k) :
    ∃ t, SameCut (List.range (3+k+k)) s t ∧ switchCount k k t = 1 ∧
      scoreSplit k k t = 3*k := by
  rcases balanced_runner_shape big s cost with one | many
  · exact ⟨s,fun _ _ _ _ => rfl,one,cost⟩
  · have eq := opposite_switches k k s
    refine ⟨opposite s,opposite_cut _ _,by omega,?_⟩
    rw [score_exact,← same_cost (opposite_cut _ s),← score_exact,cost]

theorem core_positive {a b i : Nat} (hi : i ∈ core a b) : 0 < i := by
  simp only [core,List.mem_cons,List.mem_append] at hi
  rcases hi with h | h | h | h
  · omega
  · omega
  · have := left_limits h; omega
  · have := right_limits h; omega

theorem center_switch_bound (k : Nat) (s : Nat → Bool) :
    1+k ≤ centerCost k k s + switchCount k k s := by
  let t := placeZero k (s 0)
  have old := aligned_degree k k t (place_agrees _ _ _)
  simp only [ite_self] at old
  have d := degree_triangle (subdivided k) s t 0 (core k k)
  rw [old] at d
  have eq : (core k k).filter (fun i => cutGraph s 0 i != cutGraph t 0 i) =
      (core k k).filter (switched k s) := by
    apply List.filter_congr
    intro i hi
    have ne := Nat.ne_of_gt (core_positive hi)
    simp only [cutGraph,t,placeZero,ne,if_false,if_true,switched]
    cases s 0 <;> cases s i <;> cases naturalSide k i <;> rfl
  rw [eq] at d
  exact d

theorem runner_endpoints {k : Nat} (big : 2 ≤ k) {s : Nat → Bool}
    (one : switchCount k k s = 1) (cost : scoreSplit k k s = 3*k) :
    s 1 = s 2 ∧ centerCost k k s = k := by
  have bound := center_switch_bound k s
  have eq := ((balanced_runner_iff big s).mp cost).2
  unfold splitPenalty cutGraph at eq
  cases a : s 1 <;> cases b : s 2 <;> simp [a,b] at eq ⊢ <;> omega

theorem endpoint_switches {a b : Nat} {s : Nat → Bool} (same : s 1 = s 2) :
    switchCount a b s =
      1 + ((leftBlock a ++ rightBlock a b).filter (switched a s)).length := by
  unfold switchCount core
  have x : switched a s 1 = !s 2 := by
    rw [switched,same,show naturalSide a 1 = true by rfl]
    cases s 2 <;> rfl
  have y : switched a s 2 = s 2 := by
    rw [switched,show naturalSide a 2 = false by rfl]
    cases s 2 <;> rfl
  rw [List.filter_cons,List.filter_cons,x,y]
  cases s 2 <;> simp [Nat.add_comm]

theorem unchanged_blocks {a b : Nat} {s : Nat → Bool} (same : s 1 = s 2)
    (one : switchCount a b s = 1) :
    ∀ i ∈ leftBlock a ++ rightBlock a b, s i = naturalSide a i := by
  rw [endpoint_switches same] at one
  have empty := List.eq_nil_of_length_eq_zero (show
    ((leftBlock a ++ rightBlock a b).filter (switched a s)).length = 0 by omega)
  intro i hi
  have eq := List.filter_eq_nil_iff.mp empty i hi
  symm
  simpa [switched] using eq

theorem ordinary_center_general (a b : Nat) (s : Nat → Bool)
    (old : ∀ i ∈ leftBlock a ++ rightBlock a b, s i = naturalSide a i) :
    degree (edits (subdivided a) s) (leftBlock a ++ rightBlock a b) 0 = (if s 0 then b else a) := by
  let g := edits (subdivided a) s
  have l := uniform_degree g (leftBlock a) 0 (!s 0) (by
    intro i hi
    simp only [g,edits,cutGraph,old i (List.mem_append.mpr (Or.inl hi)),
      naturalSide,subdivided,left_class hi]
    cases s 0 <;> rfl)
  have r := uniform_degree g (rightBlock a b) 0 (s 0) (by
    intro i hi
    simp only [g,edits,cutGraph,old i (List.mem_append.mpr (Or.inr hi)),
      naturalSide,subdivided,right_class hi]
    cases s 0 <;> rfl)
  change degree g _ _ = _
  unfold degree at *
  rw [List.filter_append,List.length_append,l,r]
  cases s 0 <;> simp [leftBlock,rightBlock]

theorem ordinary_center (k : Nat) (s : Nat → Bool)
    (old : ∀ i ∈ leftBlock k ++ rightBlock k k, s i = naturalSide k i) :
    degree (edits (subdivided k) s) (leftBlock k ++ rightBlock k k) 0 = k := by
  simpa using ordinary_center_general k k s old

theorem center_endpoints (k : Nat) (s : Nat → Bool)
    (same : s 1 = s 2) (one : switchCount k k s = 1) :
    centerCost k k s = k ↔ s 0 ≠ s 1 := by
  have old := unchanged_blocks same one
  unfold centerCost core
  rw [degree_cons,degree_cons,ordinary_center k s old]
  simp only [edits,cutGraph,show subdivided k 0 1 = true by rfl,
    show subdivided k 0 2 = true by rfl,← same]
  cases s 0 <;> cases s 1 <;> simp [Bool.toNat] <;> omega

def endpointRunner (k : Nat) (side : Bool) (i : Nat) :=
  if i = 0 then !side else if endpointSide i then side else naturalSide k i

theorem runner_on_blocks {k b i : Nat} (side : Bool)
    (hi : i ∈ leftBlock k ++ rightBlock k b) :
    endpointRunner k side i = naturalSide k i := by
  have mem : i ∈ core k b := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
  simp [endpointRunner,Nat.ne_of_gt (core_positive mem),block_not_endpoint hi]

theorem runner_attains {k : Nat} (big : 2 ≤ k) (side : Bool) :
    scoreSplit k k (endpointRunner k side) = 3*k := by
  let s := endpointRunner k side
  have same : s 1 = s 2 := rfl
  have empty : (leftBlock k ++ rightBlock k k).filter (switched k s) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    rw [switched,show s i = naturalSide k i from runner_on_blocks side hi]
    simp
  have one : switchCount k k s = 1 := by rw [endpoint_switches same,empty]; rfl
  have ne : s 0 ≠ s 1 := by change (!side) ≠ side; cases side <;> decide
  apply (balanced_runner_iff big s).mpr
  refine ⟨Or.inl one,?_⟩
  rw [(center_endpoints k s same one).mpr ne]
  simp [splitPenalty,cutGraph,same]

theorem normalized_runner_eq {k : Nat} (big : 2 ≤ k) {s : Nat → Bool}
    (one : switchCount k k s = 1) (cost : scoreSplit k k s = 3*k) :
    ∀ i ∈ List.range (3+k+k), s i = endpointRunner k (s 1) i := by
  obtain ⟨same,center⟩ := runner_endpoints big one cost
  have ne := (center_endpoints k s same one).mp center
  intro i hi
  rw [block_range] at hi
  simp only [List.mem_cons] at hi
  rcases hi with rfl | rfl | rfl | mem
  · change s 0 = !(s 1)
    cases a : s 0 <;> cases b : s 1 <;> simp [a,b] at ne ⊢
  · rfl
  · exact same.symm
  · rw [runner_on_blocks _ mem,unchanged_blocks same one _ mem]

theorem runner_classification {k : Nat} (big : 2 ≤ k) (s : Nat → Bool) :
    scoreSplit k k s = 3*k ↔
      ∃ side : Bool, SameCut (List.range (3+k+k)) s (endpointRunner k side) := by
  constructor
  · intro cost
    obtain ⟨t,eq,one,val⟩ := normalize_runner big s cost
    have old := normalized_runner_eq big one val
    refine ⟨t 1,?_⟩
    intro i hi j hj
    rw [eq i hi j hj,cutGraph,old i hi,old j hj]
    rfl
  · rintro ⟨side,eq⟩
    rw [score_exact,same_cost eq,← score_exact,runner_attains big]

theorem runner_distinct {k : Nat} (pos : 0 < k) :
    ¬ SameCut (List.range (3+k+k)) (endpointRunner k false) (endpointRunner k true) := by
  intro same
  have mem : 3 ∈ leftBlock k ++ rightBlock k k := by
    apply List.mem_append.mpr
    exact Or.inl (List.mem_range'.mpr ⟨0,pos,rfl⟩)
  have eq := same 1 (List.mem_range.mpr (by omega)) 3 (List.mem_range.mpr (by omega))
  rw [cutGraph,cutGraph,runner_on_blocks _ mem,runner_on_blocks _ mem] at eq
  change (false != naturalSide k 3) = (true != naturalSide k 3) at eq
  cases h : naturalSide k 3 <;> simp [h] at eq

def longPlacement (a b : Nat) := placeZero a (decide (a < b))
def shortMove (a b : Nat) := endpointRunner a (decide (a < b))

theorem long_score (a b : Nat) : scoreSplit a b (longPlacement a b) = max a b + 2 := by
  rw [longPlacement,score_exact,aligned_cost _ _ _ (place_agrees _ _ _)]
  change (if decide (a < b) = true then b else a) + 2 = _
  simp only [decide_eq_true_eq]
  split <;> omega

theorem short_score (a b : Nat) :
    scoreSplit a b (shortMove a b) = a+b+min a b := by
  let s := shortMove a b
  have same : s 1 = s 2 := rfl
  have old : ∀ i ∈ leftBlock a ++ rightBlock a b, s i = naturalSide a i :=
    fun _ hi => runner_on_blocks _ hi
  have empty : (leftBlock a ++ rightBlock a b).filter (switched a s) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [switched,old i hi]
  have one : switchCount a b s = 1 := by rw [endpoint_switches same,empty]; rfl
  have center : centerCost a b s = min a b := by
    unfold centerCost core
    rw [degree_cons,degree_cons,ordinary_center_general a b s old]
    simp only [edits,cutGraph,show subdivided a 0 1 = true by rfl,
      show subdivided a 0 2 = true by rfl,← same,
      show s 0 = !decide (a < b) by rfl,show s 1 = decide (a < b) by rfl]
    by_cases h : a < b <;> simp [h,Bool.toNat] <;> omega
  have penalty : splitPenalty s = 0 := by simp [splitPenalty,cutGraph,same]
  change scoreSplit a b s = _
  unfold scoreSplit
  dsimp only
  rw [one,center,penalty,Nat.one_mul]
  omega

theorem thin_normalize {a b : Nat} (thin : min a b = 1) (ne : a ≠ b)
    (s : Nat → Bool) (diff : ¬ agreesCore a b s)
    (cost : scoreSplit a b s = max a b + 2) :
    ∃ t, SameCut (List.range (3+a+b)) s t ∧ switchCount a b t = 1 ∧
      centerCost a b t + splitPenalty t = 1 := by
  have no : ¬ (switchCount a b s = 0 ∨ switchCount a b s = a+b+2) :=
    fun h => diff (switch_zero_agrees h)
  have size := opposite_switches a b s
  have shape : switchCount a b s = 1 ∨ switchCount a b (opposite s) = 1 := by
    by_cases h : 2 ≤ switchCount a b s ∧ switchCount a b s ≤ a+b
    · have low := multiple_switch_cost h.1 h.2
      rw [score_exact] at cost
      omega
    · omega
  have normalized : ∃ t, SameCut (List.range (3+a+b)) s t ∧ switchCount a b t = 1 := by
    rcases shape with l | r
    · exact ⟨s,fun _ _ _ _ => rfl,l⟩
    · exact ⟨opposite s,opposite_cut _ _,r⟩
  obtain ⟨t,eq,one⟩ := normalized
  refine ⟨t,eq,one,?_⟩
  rw [score_exact,same_cost eq] at cost
  have formula := subdivision_formula a b t
  rw [single_switch_product (Or.inl one)] at formula
  omega

theorem thin_moved_shape {a b : Nat} (thin : min a b = 1) (ne : a ≠ b)
    {t : Nat → Bool} (one : switchCount a b t = 1)
    (extra : centerCost a b t + splitPenalty t = 1) :
    ∀ i ∈ List.range (3+a+b), t i = shortMove a b i := by
  have same : t 1 = t 2 := by
    unfold splitPenalty cutGraph at extra
    cases x : t 1 <;> cases y : t 2 <;> simp [x,y,Bool.toNat] at extra ⊢ <;> omega
  have old := unchanged_blocks same one
  have center : centerCost a b t = 1 := by simpa [splitPenalty,cutGraph,same] using extra
  unfold centerCost core at center
  rw [degree_cons,degree_cons,ordinary_center_general a b t old] at center
  simp only [edits,cutGraph,show subdivided a 0 1 = true by rfl,
    show subdivided a 0 2 = true by rfl,← same] at center
  have forced : t 0 = !decide (a < b) ∧ t 1 = decide (a < b) := by
    cases x : t 0 <;> cases y : t 1 <;> simp [x,y,Bool.toNat] at center ⊢ <;> omega
  intro i hi
  rw [block_range] at hi
  simp only [List.mem_cons] at hi
  rcases hi with rfl | rfl | rfl | mem
  · exact forced.1
  · exact forced.2
  · exact same.symm.trans forced.2
  · exact (old _ mem).trans (runner_on_blocks _ mem).symm

theorem aligned_runner_unique {a b : Nat} (ne : a ≠ b) {s : Nat → Bool}
    (h : agreesCore a b s) (cost : scoreSplit a b s = max a b + 2) :
    SameCut (List.range (3+a+b)) s (longPlacement a b) := by
  rw [score_exact,aligned_cost _ _ _ h] at cost
  apply same_extension h (place_agrees _ _ _)
  change (s 1 != s 0) = (true != decide (a < b))
  by_cases eq : s 0 = s 1
  · rw [if_pos eq] at cost
    rw [eq,decide_eq_true (show a < b by omega)]
    simp
  · rw [if_neg eq] at cost
    rw [decide_eq_false (show ¬ a < b by omega)]
    simp [Ne.symm eq]

theorem short_tie_iff {a b : Nat} :
    scoreSplit a b (shortMove a b) = max a b + 2 ↔ min a b = 1 := by
  rw [short_score]
  omega

theorem unequal_runner_class {a b : Nat} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b)
    (s : Nat → Bool) :
    scoreSplit a b s = max a b + 2 ↔
      SameCut (List.range (3+a+b)) s (longPlacement a b) ∨
      (min a b = 1 ∧ SameCut (List.range (3+a+b)) s (shortMove a b)) := by
  constructor
  · intro cost
    by_cases h : agreesCore a b s
    · exact Or.inl (aligned_runner_unique ne h cost)
    have thin : min a b = 1 := by
      have low := changed_split_lower ha hb h
      rw [score_exact] at cost
      omega
    obtain ⟨t,eq,one,extra⟩ := thin_normalize thin ne s h cost
    have forced := thin_moved_shape thin ne one extra
    refine Or.inr ⟨thin,?_⟩
    intro i hi j hj
    rw [eq i hi j hj,cutGraph,forced i hi,forced j hj]
    rfl
  · rintro (eq | ⟨thin,eq⟩)
    · rw [score_exact,same_cost eq,← score_exact,long_score]
    · rw [score_exact,same_cost eq,← score_exact]
      exact (short_tie_iff (a:=a) (b:=b)).mpr thin

theorem runner_types_distinct (a b : Nat) :
    ¬ SameCut (List.range (3+a+b)) (longPlacement a b) (shortMove a b) := by
  intro same
  have eq := same 1 (List.mem_range.mpr (by omega)) 2 (List.mem_range.mpr (by omega))
  change (true != false) = (decide (a < b) != decide (a < b)) at eq
  simp at eq

theorem unequal_runner_unique_iff {a b : Nat} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b) :
    (∀ s, scoreSplit a b s = max a b + 2 →
      SameCut (List.range (3+a+b)) s (longPlacement a b)) ↔ 2 ≤ min a b := by
  constructor
  · intro all
    by_cases thin : min a b = 1
    · have eq := all _ ((short_tie_iff (a:=a) (b:=b)).mpr thin)
      exact False.elim (runner_types_distinct a b (fun i hi j hj => (eq i hi j hj).symm))
    · omega
  · intro big s cost
    rcases (unequal_runner_class ha hb ne s).mp cost with eq | ⟨thin,_⟩
    · exact eq
    · omega

def fiveAtCost (n : Nat) := fiveAssignments.filter fun p =>
  decide (edges (edits (subdivided 1) (anchoredFive p)) (List.range 5) = n)

theorem five_histogram : (fiveAtCost 3).length = 5 ∧ (fiveAtCost 5).length = 6 ∧
    (fiveAtCost 7).length = 5 ∧ fiveAssignments.Nodup := by decide

theorem five_cost_spec (s : Nat → Bool) (n : Nat) :
    encodeFive s ∈ fiveAtCost n ↔ edges (edits (subdivided 1) s) (List.range 5) = n := by
  have full : ∀ p : Bool × Bool × Bool × Bool, p ∈ fiveAssignments := by
    rintro ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [same_cost (anchored_rep s)]
  simp [fiveAtCost,full]

theorem five_support (s : Nat → Bool) :
    edges (edits (subdivided 1) s) (List.range 5) ∈ [3,5,7] := by
  rw [same_cost (anchored_rep s)]
  generalize encodeFive s = p
  obtain ⟨a,b,c,d⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def paint (x : Nat) (b : Bool) (s : Nat → Bool) (y : Nat) :=
  if y = x then b else s y

def cutTotal (w : (Nat → Bool) → Nat) : List Nat → Nat
  | [] => w (fun _ => false)
  | x::xs => cutTotal (fun s => w (paint x false s) + w (paint x true s)) xs

theorem total_add (w z : (Nat → Bool) → Nat) (xs : List Nat) :
    cutTotal (fun s => w s + z s) xs = cutTotal w xs + cutTotal z xs := by
  induction xs generalizing w z with
  | nil => rfl
  | cons x xs ih =>
    rw [cutTotal,cutTotal,cutTotal,← ih]
    congr 1
    funext s
    omega

theorem total_const (c : Nat) (xs : List Nat) :
    cutTotal (fun _ => c) xs = 2^xs.length*c := by
  induction xs generalizing c with
  | nil => simp [cutTotal]
  | cons x xs ih =>
    rw [cutTotal,ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]

theorem row_pair (g : Graph) (s : Nat → Bool) (x : Nat) (xs : List Nat) (h : x ∉ xs) :
    degree (edits g (paint x false s)) xs x +
      degree (edits g (paint x true s)) xs x = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at h
    specialize ih h.2
    rw [degree_cons,degree_cons,List.length_cons]
    have one : (edits g (paint x false s) x y).toNat +
        (edits g (paint x true s) x y).toNat = 1 := by
      cases hg : g x y <;> cases hs : s y <;>
        simp [edits,cutGraph,paint,Ne.symm h.1,hg,hs]
    omega

theorem paint_outside (g : Graph) (s : Nat → Bool) (x : Nat) (b : Bool)
    (xs : List Nat) (h : x ∉ xs) :
    edges (edits g (paint x b s)) xs = edges (edits g s) xs := by
  apply edges_congr
  intro i hi j hj
  have ni : i ≠ x := fun e => h (e ▸ hi)
  have nj : j ≠ x := fun e => h (e ▸ hj)
  simp [edits,cutGraph,paint,ni,nj]

def pairCount : Nat → Nat
  | 0 => 0
  | n+1 => n + pairCount n

theorem pair_formula (n : Nat) : 2 * pairCount n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairCount,Nat.mul_add,ih,Nat.succ_sub_one,Nat.succ_mul,Nat.mul_sub,Nat.mul_one]
    have : n ≤ n*n := by cases n with
      | zero => exact Nat.le_refl _
      | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.succ_mul n n]
    omega

theorem mean_cost (g : Graph) (vs : List Nat) (h : vs.Nodup) :
    2 * cutTotal (fun s => edges (edits g s) vs) vs = 2^vs.length * pairCount vs.length := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    specialize ih nd
    have split : (fun s => edges (edits g (paint x false s)) (x::xs) +
        edges (edits g (paint x true s)) (x::xs)) =
        (fun s => xs.length + (edges (edits g s) xs + edges (edits g s) xs)) := by
      funext s
      rw [edges,edges,paint_outside g s x false xs out,paint_outside g s x true xs out]
      have := row_pair g s x xs out
      omega
    rw [cutTotal,split,total_add,total_const,total_add,List.length_cons,pairCount,
        Nat.pow_succ,Nat.mul_two,Nat.add_mul,Nat.mul_add]
    simp only [Nat.mul_add]
    omega

def energy (a : Int) : Nat := (a*a).toNat

theorem energy_pair (a b : Int) :
    energy (a+b) + energy (a-b) = energy a + energy a + (energy b + energy b) := by
  have pos (z : Int) : 0 ≤ z*z := by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · have hp : 0 ≤ -z := by omega
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg hp hp
  have eq : (a+b)*(a+b) + (a-b)*(a-b) = a*a + a*a + (b*b + b*b) := by
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
    omega
  unfold energy
  have := pos (a+b)
  have := pos (a-b)
  have := pos a
  have := pos b
  omega

def signedRow (f s : Nat → Bool) : List Nat → Int
  | [] => 0
  | y::ys => (if f y = s y then -1 else 1) + signedRow f s ys

theorem row_ignore (f s : Nat → Bool) (x : Nat) (b : Bool) (xs : List Nat)
    (out : x ∉ xs) : signedRow f (paint x b s) xs = signedRow f s xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at out
    rw [signedRow,signedRow,ih out.2]
    simp [paint,Ne.symm out.1]

theorem row_energy_step (f s : Nat → Bool) (x : Nat) (xs : List Nat) (out : x ∉ xs) :
    energy (signedRow f (paint x false s) (x::xs)) +
    energy (signedRow f (paint x true s) (x::xs)) =
    2 + (energy (signedRow f s xs) + energy (signedRow f s xs)) := by
  rw [signedRow,signedRow,row_ignore f s x false xs out,row_ignore f s x true xs out]
  have e := energy_pair (signedRow f s xs) 1
  rw [Int.sub_eq_add_neg,Int.add_comm _ (-1),Int.add_comm _ 1] at e
  have u : energy 1 = 1 := rfl
  cases h : f x <;> simp [paint] <;> omega

theorem row_energy (f : Nat → Bool) (xs : List Nat) (h : xs.Nodup) :
    cutTotal (fun s => energy (signedRow f s xs)) xs = 2^xs.length * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    rw [cutTotal, funext (fun s => row_energy_step f s x xs out),total_add,total_const,
      total_add,ih nd,List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_two]
    omega

theorem row_centered (g : Graph) (s : Nat → Bool) (x : Nat) (xs : List Nat)
    (out : x ∉ xs) :
    2 * (degree (edits g (paint x false s)) xs x : Int) - (xs.length : Int) =
      signedRow (g x) s xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at out
    specialize ih out.2
    rw [degree_cons,List.length_cons,signedRow]
    have t : 2 * ((edits g (paint x false s) x y).toNat : Int) - 1 =
        (if g x y = s y then (-1 : Int) else 1) := by
      cases hg : g x y <;> cases hs : s y <;>
        simp [edits,cutGraph,paint,Ne.symm out.1,hg,hs]
    omega

def imbalance (g : Graph) (xs : List Nat) (s : Nat → Bool) : Int :=
  2 * (edges (edits g s) xs : Int) - (pairCount xs.length : Int)

theorem imbalance_split (g : Graph) (x : Nat) (xs : List Nat) (out : x ∉ xs)
    (s : Nat → Bool) :
    imbalance g (x::xs) (paint x false s) = imbalance g xs s + signedRow (g x) s xs ∧
    imbalance g (x::xs) (paint x true s) = imbalance g xs s - signedRow (g x) s xs := by
  unfold imbalance
  rw [edges,edges,paint_outside g s x false xs out,paint_outside g s x true xs out,
    List.length_cons,pairCount]
  have := row_centered g s x xs out
  have := row_pair g s x xs out
  omega

theorem imbalance_energy_step (g : Graph) (x : Nat) (xs : List Nat) (out : x ∉ xs)
    (s : Nat → Bool) :
    energy (imbalance g (x::xs) (paint x false s)) +
    energy (imbalance g (x::xs) (paint x true s)) =
    energy (imbalance g xs s) + energy (imbalance g xs s) +
    (energy (signedRow (g x) s xs) + energy (signedRow (g x) s xs)) := by
  obtain ⟨a,b⟩ := imbalance_split g x xs out s
  rw [a,b,energy_pair]

theorem variance_cost (g : Graph) (xs : List Nat) (h : xs.Nodup) :
    cutTotal (fun s => energy (imbalance g xs s)) xs =
      2^xs.length * pairCount xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    rw [cutTotal, funext (imbalance_energy_step g x xs out),total_add,total_add,total_add,
      ih nd,row_energy _ xs nd,List.length_cons,pairCount,Nat.pow_succ,Nat.mul_two,
      Nat.add_mul,Nat.mul_add]
    omega

end Extremal

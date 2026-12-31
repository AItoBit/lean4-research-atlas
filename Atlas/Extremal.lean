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

theorem internal_cost (sym : SymmetricOn e vs) (cov : Cover e vs c) :
    edges e vs + edges e (vs.filter c) ≤ charge e c vs vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have tail := ih (fun i hi j hj => sym i (by simp [hi]) j (by simp [hj]))
      (fun i hi j hj => cov i (by simp [hi]) j (by simp [hj]))
    have eq : xs.filter (fun y => c y && e y x) = (xs.filter c).filter (e x) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro y hy
      rw [sym y (by simp [hy]) x (by simp), Bool.and_comm]
    rw [edges,charge,charge_insert,eq,List.filter_cons]
    cases cx : c x with
    | true =>
      simp only [if_true,edges]
      have le : degree e xs x ≤ degree e (x :: xs) x := by
        cases eq : e x x <;> simp [degree,List.filter_cons,eq]
      unfold degree at *
      omega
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
      simp only [Bool.false_eq_true,if_false]
      unfold degree at *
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

end Extremal

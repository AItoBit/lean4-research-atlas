namespace Operators

variable {X Y : Type} (e : X → Y) (a b : X → X) (c d : Y → Y)

theorem transfer_on_image
    (ha : ∀ x, e (a x) = c (e x))
    (hb : ∀ x, e (b x) = d (e x))
    (comm : ∀ x, a (b x) = b (a x)) {y : Y} (mem : ∃ x, e x = y) :
    c (d y) = d (c y) := by
  obtain ⟨x,rfl⟩ := mem
  rw [← hb, ← ha, comm, hb, ha]

theorem transfer (surj : ∀ y, ∃ x, e x = y)
    (ha : ∀ x, e (a x) = c (e x))
    (hb : ∀ x, e (b x) = d (e x))
    (comm : ∀ x, a (b x) = b (a x)) (y : Y) :
    c (d y) = d (c y) :=
  transfer_on_image e a b c d ha hb comm (surj y)

variable {I : Type}

def act (A : I → X → X) : List I → X → X
  | [], x => x
  | i :: is, x => A i (act A is x)

def Intertwines (f : X → Y) (A : I → X → X) (B : I → Y → Y) : Prop :=
  ∀ i x, f (A i x) = B i (f x)

variable {A : I → X → X} {B : I → Y → Y} {f : X → Y}

theorem act_append (A : I → X → X) (u v : List I) (x : X) :
    act A (u ++ v) x = act A u (act A v x) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, act, ih]

theorem Intertwines.word (h : Intertwines f A B) (u : List I) (x : X) :
    f (act A u x) = act B u (f x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [act, act, h i, ih]

theorem Intertwines.compose {Z : Type} {g : Y → Z} {C : I → Z → Z}
    (h : Intertwines f A B) (k : Intertwines g B C) : Intertwines (g ∘ f) A C := by
  intro i x
  simp only [Function.comp_apply, h i, k i]

theorem image_stable (h : Intertwines f A B) (u : List I) {y : Y}
    (mem : ∃ x, f x = y) : ∃ z, f z = act B u y := by
  obtain ⟨x,rfl⟩ := mem
  exact ⟨act A u x,h.word u x⟩

def RelationHolds (A : I → X → X) (u v : List I) : Prop :=
  ∀ x, act A u x = act A v x

theorem descend_image (h : Intertwines f A B) {u v : List I}
    (rel : RelationHolds A u v) {y : Y} (mem : ∃ x, f x = y) :
    act B u y = act B v y := by
  obtain ⟨x,rfl⟩ := mem
  rw [← h.word, ← h.word, rel x]

theorem descend (h : Intertwines f A B) (onto : ∀ y, ∃ x, f x = y)
    {u v : List I} (rel : RelationHolds A u v) : RelationHolds B u v :=
  fun y => descend_image h rel (onto y)

theorem reflect_relation (h : Intertwines f A B)
    (inj : ∀ x z, f x = f z → x = z)
    {u v : List I} (rel : RelationHolds B u v) : RelationHolds A u v := by
  intro x
  apply inj
  rw [h.word, h.word, rel (f x)]

theorem in_context {u v : List I} (rel : RelationHolds A u v) (l r : List I) :
    RelationHolds A (l ++ u ++ r) (l ++ v ++ r) := by
  intro x
  simp only [act_append, rel (act A r x)]

theorem commute_word (A : I → X → X) (i : I) (u : List I)
    (comm : ∀ j ∈ u, ∀ x, A i (A j x) = A j (A i x)) (x : X) :
    A i (act A u x) = act A u (A i x) := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    rw [act, act, comm j List.mem_cons_self, ih]
    exact fun k hk => comm k (List.mem_cons_of_mem _ hk)

theorem permutation_relation (A : I → X → X)
    (comm : ∀ i j x, A i (A j x) = A j (A i x))
    {u v : List I} (perm : u.Perm v) : RelationHolds A u v := by
  intro x
  induction perm with
  | nil => rfl
  | cons i p ih => rw [act, act, ih]
  | swap i j l => exact comm j i (act A l x)
  | trans p q ih jk => exact ih.trans jk

theorem outside_image_counterexample :
    ∃ (f : Unit → Bool) (A : Unit → Unit → Unit) (B : Unit → Bool → Bool),
      Intertwines f A B ∧ RelationHolds A [()] [] ∧ ¬ RelationHolds B [()] [] := by
  refine ⟨fun _ => false, fun _ x => x, fun _ _ => false, ?_, ?_, ?_⟩
  · intro i x; rfl
  · intro x; rfl
  · intro h
    have impossible : false = true := h true
    contradiction

end Operators

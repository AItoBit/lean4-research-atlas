namespace Discovery

def best : List Nat → Nat
  | [] => 0
  | x :: xs => max x (best xs)

theorem dominates {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : x ≤ best xs := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.mem_cons] at h
    rw [best]
    rcases h with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

theorem attained (x : Nat) (xs : List Nat) :
    best (x :: xs) ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    rw [best]
    cases Nat.le_total x (best (y :: ys)) with
    | inl h => rw [Nat.max_eq_right h]; exact List.mem_cons_of_mem _ (ih y)
    | inr h => rw [Nat.max_eq_left h]; exact List.mem_cons_self


variable {α : Type}

def pick (score : α → Nat) (x : α) : List α → α
  | [] => x
  | y :: ys =>
    let z := pick score y ys
    if score z ≤ score x then x else z

theorem pick_mem (score : α → Nat) (x : α) (xs : List α) :
    pick score x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [pick]
  | cons y ys ih =>
    simp only [pick]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih y)

theorem pick_score (score : α → Nat) (x : α) (xs : List α) :
    score (pick score x xs) = best ((x :: xs).map score) := by
  induction xs generalizing x with
  | nil => simp [pick,best]
  | cons y ys ih =>
    rw [List.map_cons, best, ← ih y]
    simp only [pick]
    split
    · exact (Nat.max_eq_left (by assumption)).symm
    · exact (Nat.max_eq_right (by omega)).symm

theorem pick_max (score : α → Nat) (x : α) (xs : List α)
    {z : α} (hz : z ∈ x :: xs) : score z ≤ score (pick score x xs) := by
  rw [pick_score score x xs]
  exact dominates (List.mem_map_of_mem hz)

def search (ok : α → Bool) (score : α → Nat) (xs : List α) : Option α :=
  match xs.filter ok with
  | [] => none
  | y :: ys => some (pick score y ys)

theorem search_none (ok : α → Bool) (score : α → Nat) (xs : List α) :
    search ok score xs = none ↔ ∀ x ∈ xs, ok x = false := by
  unfold search
  cases h : xs.filter ok with
  | nil =>
    refine ⟨fun _ x hx => ?_, fun _ => rfl⟩
    cases eq : ok x with
    | false => rfl
    | true =>
      have mem := List.mem_filter.mpr ⟨hx,eq⟩
      rw [h] at mem
      contradiction
  | cons y ys =>
    have mem : y ∈ xs.filter ok := by rw [h]; simp
    obtain ⟨hy,pass⟩ := List.mem_filter.mp mem
    simp [show ¬ (∀ x ∈ xs, ok x = false) from fun f => by
      have fail := f y hy
      simp [fail] at pass]

theorem search_spec {ok : α → Bool} {score : α → Nat} {xs : List α} {x : α}
    (h : search ok score xs = some x) :
    x ∈ xs ∧ ok x = true ∧ ∀ z ∈ xs, ok z = true → score z ≤ score x := by
  unfold search at h
  cases eq : xs.filter ok with
  | nil => simp [eq] at h
  | cons y ys =>
    simp only [eq, Option.some.injEq] at h
    subst x
    have mem := pick_mem score y ys
    rw [← eq] at mem
    obtain ⟨inside,pass⟩ := List.mem_filter.mp mem
    refine ⟨inside,pass,fun z hz good => pick_max score y ys ?_⟩
    rw [← eq]
    exact List.mem_filter.mpr ⟨hz,good⟩

end Discovery

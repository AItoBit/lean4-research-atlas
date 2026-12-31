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

end Discovery

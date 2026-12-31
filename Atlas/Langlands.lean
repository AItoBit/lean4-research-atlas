namespace Operators

variable {X Y : Type} (e : X → Y) (a b : X → X) (c d : Y → Y)

theorem transfer (surj : ∀ y, ∃ x, e x = y)
    (ha : ∀ x, e (a x) = c (e x))
    (hb : ∀ x, e (b x) = d (e x))
    (comm : ∀ x, a (b x) = b (a x)) (y : Y) :
    c (d y) = d (c y) := by
  obtain ⟨x, rfl⟩ := surj y
  rw [← hb, ← ha, comm, hb, ha]

end Operators

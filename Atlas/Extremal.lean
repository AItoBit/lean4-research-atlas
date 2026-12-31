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

end Extremal

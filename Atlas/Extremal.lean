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

end Extremal

namespace Fluids

def balance (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => balance f n + (f (n+1) - f n)

theorem boundary (f : Nat → Int) (n : Nat) :
    balance f n = f n - f 0 := by
  induction n with
  | zero => simp [balance]
  | succ n ih => rw [balance, ih]; omega

theorem conservation (f : Nat → Int) (n : Nat) (h : f n = f 0) :
    balance f n = 0 := by
  rw [boundary, h]; omega

end Fluids

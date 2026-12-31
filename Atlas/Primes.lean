namespace Primes

def prime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all
    (fun d => decide (d < 2 ∨ n % d ≠ 0))

def consecutive (p q : Nat) : Bool :=
  prime p && prime q && decide (p < q) &&
    (List.range q).all (fun n => decide (n ≤ p) || !prime n)

theorem twins : consecutive 41 43 = true := by decide
theorem skipped : consecutive 41 47 = false := by decide

theorem noDivisor {n d : Nat} (h : prime n = true)
    (lo : 2 ≤ d) (hi : d < n) : n % d ≠ 0 := by
  simp only [prime, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  exact (h.2 d hi).resolve_left (Nat.not_lt.mpr lo)

end Primes

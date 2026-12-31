namespace Approximation

def within (a b p q k : Int) : Bool :=
  decide (0 < b ∧ 0 < q ∧ 0 < k ∧
    -(b*q) < k*(a*q-b*p) ∧ k*(a*q-b*p) < b*q)

theorem exampleBound : within 355 113 22 7 790 = true := by decide
theorem sharp : within 355 113 22 7 791 = false := by decide

theorem symmetric (a b p q k : Int) :
    within a b p q k = within p q a b k := by
  simp only [within, Int.mul_sub]
  rw [Int.mul_comm p b, Int.mul_comm q a, Int.mul_comm q b]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

end Approximation

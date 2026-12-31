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


theorem relax {a b p q k l : Int} (ok : within a b p q k = true)
    (pos : 0 < l) (le : l ≤ k) : within a b p q l = true := by
  simp only [within, decide_eq_true_eq] at ok ⊢
  obtain ⟨hb,hq,_,low,high⟩ := ok
  refine ⟨hb,hq,pos,?_⟩
  have prod := Int.mul_pos hb hq
  by_cases h : 0 ≤ a*q-b*p
  · have upper := Int.mul_le_mul_of_nonneg_right le h
    have lower := Int.mul_le_mul_of_nonneg_right (show 0 ≤ l by omega) h
    rw [Int.zero_mul] at lower
    omega
  · have lower := Int.mul_le_mul_of_nonpos_right le (show a*q-b*p ≤ 0 by omega)
    have upper := Int.mul_le_mul_of_nonpos_right (show 0 ≤ l by omega)
      (show a*q-b*p ≤ 0 by omega)
    rw [Int.zero_mul] at upper
    omega

theorem rejection_persists {a b p q k l : Int}
    (bad : within a b p q k = false) (pos : 0 < k) (le : k ≤ l) :
    within a b p q l = false := by
  cases h : within a b p q l with
  | false => rfl
  | true =>
    have pass := relax h pos le
    simp [bad] at pass

theorem exact_at_product {a b p q : Int} (hb : 0 < b) (hq : 0 < q) :
    within a b p q (b*q) = true ↔ a*q = b*p := by
  have pos := Int.mul_pos hb hq
  simp only [within, decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,_,lo,hi⟩
    rcases Int.lt_trichotomy (a*q) (b*p) with lt | eq | gt
    · have h := Int.mul_le_mul_of_nonneg_left (show a*q-b*p ≤ -1 by omega)
        (show 0 ≤ b*q by omega)
      rw [Int.mul_neg_one] at h
      omega
    · exact eq
    · have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a*q-b*p by omega)
        (show 0 ≤ b*q by omega)
      rw [Int.mul_one] at h
      omega
  · intro eq
    rw [eq,Int.sub_self,Int.mul_zero]
    omega

theorem all_precisions {a b p q : Int} (hb : 0 < b) (hq : 0 < q) :
    (∀ k, 0 < k → within a b p q k = true) ↔ a*q = b*p := by
  constructor
  · intro pass
    exact (exact_at_product hb hq).mp (pass (b*q) (Int.mul_pos hb hq))
  · intro eq k pos
    have prod := Int.mul_pos hb hq
    simp only [within,decide_eq_true_eq,eq,Int.sub_self,Int.mul_zero]
    omega

theorem example_cutoff (k : Int) :
    within 355 113 22 7 k = true ↔ 0 < k ∧ k ≤ 790 := by
  constructor
  · intro h
    have positive : 0 < k := by
      simp only [within,decide_eq_true_eq] at h
      exact h.2.2.1
    refine ⟨positive,?_⟩
    by_cases le : 791 ≤ k
    · have bad := rejection_persists sharp (by decide) le
      simp [bad] at h
    · omega
  · rintro ⟨pos,le⟩
    exact relax exampleBound pos le

end Approximation

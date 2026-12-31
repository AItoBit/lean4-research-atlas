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


def Factor (n d : Nat) : Prop := 2 ≤ d ∧ d < n ∧ n % d = 0

theorem prime_iff (n : Nat) :
    prime n = true ↔ 2 ≤ n ∧ ¬ ∃ d, Factor n d := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simp only [prime, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    · rintro ⟨d, lo, hi, divides⟩
      exact noDivisor h lo hi divides
  · rintro ⟨lo, none⟩
    simp only [prime, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq]
    refine ⟨lo, fun d hi => ?_⟩
    by_cases small : d < 2
    · exact Or.inl small
    · exact Or.inr (fun eq => none ⟨d, by omega, hi, eq⟩)

theorem composite_iff {n : Nat} (lo : 2 ≤ n) :
    prime n = false ↔ ∃ d, Factor n d := by
  rw [← Bool.not_eq_true, prime_iff]
  simp [lo]

theorem gap_iff (p q : Nat) :
    consecutive p q = true ↔ prime p = true ∧ prime q = true ∧ p < q ∧
      ∀ n, p < n → n < q → ∃ d, Factor n d := by
  simp only [consecutive, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hp,hq⟩,lt⟩,inside⟩
    refine ⟨hp,hq,lt,fun n pn nq => ?_⟩
    have low := ((prime_iff p).mp hp).1
    exact (composite_iff (by omega : 2 ≤ n)).mp ((inside n nq).resolve_left (by omega))
  · rintro ⟨hp,hq,lt,factors⟩
    refine ⟨⟨⟨hp,hq⟩,lt⟩,fun n nq => ?_⟩
    by_cases pn : p < n
    · have low := ((prime_iff p).mp hp).1
      exact Or.inr ((composite_iff (by omega : 2 ≤ n)).mpr (factors n pn nq))
    · exact Or.inl (by omega)

theorem no_middle {p q n : Nat} (h : consecutive p q = true)
    (pn : p < n) (nq : n < q) : prime n = false := by
  obtain ⟨hp,_,_,cert⟩ := (gap_iff p q).mp h
  have low := ((prime_iff p).mp hp).1
  exact (composite_iff (by omega : 2 ≤ n)).mpr (cert n pn nq)

theorem next_unique {p q r : Nat} (hq : consecutive p q = true)
    (hr : consecutive p r = true) : q = r := by
  obtain ⟨_,pq,lq,_⟩ := (gap_iff p q).mp hq
  obtain ⟨_,pr,lr,_⟩ := (gap_iff p r).mp hr
  rcases Nat.lt_trichotomy q r with lt | eq | gt
  · exact False.elim (Bool.noConfusion (pq.symm.trans (no_middle hr lq lt)))
  · exact eq
  · exact False.elim (Bool.noConfusion (pr.symm.trans (no_middle hq lr gt)))

def certificate (p q : Nat) (w : Nat → Nat) : Bool :=
  prime p && prime q && decide (p < q) &&
    (List.range q).all (fun n => decide (n ≤ p ∨
      (2 ≤ w n ∧ w n < n ∧ n % w n = 0)))

theorem certificate_iff (p q : Nat) (w : Nat → Nat) :
    certificate p q w = true ↔ prime p = true ∧ prime q = true ∧ p < q ∧
      ∀ n, p < n → n < q → Factor n (w n) := by
  simp only [certificate, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Factor]
  constructor
  · rintro ⟨⟨⟨hp,hq⟩,lt⟩,f⟩
    exact ⟨hp,hq,lt,fun n pn nq => (f n nq).resolve_left (by omega)⟩
  · rintro ⟨hp,hq,lt,f⟩
    refine ⟨⟨⟨hp,hq⟩,lt⟩,fun n nq => ?_⟩
    by_cases pn : p < n
    · exact Or.inr (f n pn nq)
    · exact Or.inl (by omega)

theorem certified_iff (p q : Nat) :
    consecutive p q = true ↔ ∃ w, certificate p q w = true := by
  rw [gap_iff]
  constructor
  · rintro ⟨hp,hq,lt,f⟩
    classical
    let w := fun n => if h : p < n ∧ n < q then
      Classical.choose (f n h.1 h.2) else 0
    refine ⟨w,(certificate_iff p q w).mpr ⟨hp,hq,lt,?_⟩⟩
    intro n pn nq
    simp only [w, dif_pos (And.intro pn nq)]
    exact Classical.choose_spec (f n pn nq)
  · rintro ⟨w,ok⟩
    obtain ⟨hp,hq,lt,f⟩ := (certificate_iff p q w).mp ok
    exact ⟨hp,hq,lt,fun n pn nq => ⟨w n,f n pn nq⟩⟩

theorem gap_89_97 : consecutive 89 97 = true := by
  apply (certified_iff 89 97).mpr
  exact ⟨fun n => if n % 2 = 0 then 2 else if n = 91 then 7
    else if n = 93 then 3 else 5, by decide⟩

end Primes

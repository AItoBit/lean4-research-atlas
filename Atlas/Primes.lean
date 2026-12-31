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

theorem complementary {n d : Nat} (h : Factor n d) : Factor n (n / d) := by
  obtain ⟨lo,hi,rem⟩ := h
  have eq := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero rem)
  refine ⟨?_,Nat.div_lt_self (by omega) (by omega),Nat.mod_eq_zero_of_dvd ⟨d,eq.symm⟩⟩
  by_cases small : n / d ≤ 1
  · have le := Nat.mul_le_mul_right d small
    rw [Nat.one_mul] at le
    omega
  · omega

theorem small_factor {n : Nat} (composite : ∃ d, Factor n d) :
    ∃ d, Factor n d ∧ d*d ≤ n := by
  obtain ⟨d,h⟩ := composite
  have eq := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2.2)
  by_cases le : d ≤ n / d
  · exact ⟨d,h,Nat.le_trans (Nat.mul_le_mul_right d le) (Nat.le_of_eq eq)⟩
  · exact ⟨n/d,complementary h,Nat.le_trans
      (Nat.mul_le_mul_left (n/d) (by omega : n/d ≤ d)) (Nat.le_of_eq eq)⟩

theorem square_below {d n : Nat} (lo : 2 ≤ d) (sq : d*d ≤ n) : d < n := by
  have le := Nat.mul_le_mul_right d lo
  rw [Nat.two_mul] at le
  omega

def trial (n d : Nat) : Option Nat :=
  if h : 2 ≤ d ∧ d*d ≤ n then
    if n % d = 0 then some d else trial n (d+1)
  else none
termination_by n-d
decreasing_by
  have := square_below h.1 h.2
  omega

theorem trial_none (n d : Nat) (lo : 2 ≤ d) :
    trial n d = none ↔ ∀ m, d ≤ m → m*m ≤ n → n % m ≠ 0 := by
  rw [trial]
  by_cases sq : d*d ≤ n
  · rw [dif_pos ⟨lo,sq⟩]
    by_cases rem : n % d = 0
    · rw [if_pos rem]
      exact ⟨fun h => by contradiction,fun h => False.elim (h d (by omega) sq rem)⟩
    · rw [if_neg rem,trial_none n (d+1) (by omega)]
      constructor
      · intro h m dm bound
        by_cases eq : d = m
        · exact eq ▸ rem
        · exact h m (by omega) bound
      · exact fun h m dm => h m (by omega)
  · rw [dif_neg (by simp [sq])]
    refine ⟨fun _ m dm bound => ?_,fun _ => rfl⟩
    exact False.elim (sq (Nat.le_trans (Nat.mul_le_mul dm dm) bound))
termination_by n-d
decreasing_by
  have := square_below lo sq
  omega

theorem trial_some {n d p : Nat} (lo : 2 ≤ d) (result : trial n d = some p) :
    d ≤ p ∧ p*p ≤ n ∧ Factor n p ∧ ∀ m, d ≤ m → m < p → n % m ≠ 0 := by
  rw [trial] at result
  split at result
  next h =>
    split at result
    next rem =>
      injection result with eq
      subst p
      exact ⟨by omega,h.2,⟨lo,square_below lo h.2,rem⟩,fun m a b => by omega⟩
    next rem =>
      obtain ⟨le,sq,fac,least⟩ := trial_some (d := d+1) (by omega) result
      refine ⟨by omega,sq,fac,?_⟩
      intro m dm mp
      by_cases eq : d = m
      · exact eq ▸ rem
      · exact least m (by omega) mp
  next => contradiction
termination_by n-d
decreasing_by
  rename_i h _
  have := square_below lo h.2
  omega

def fastPrime (n : Nat) : Bool := decide (2 ≤ n) && (trial n 2).isNone

theorem fast_correct (n : Nat) : fastPrime n = prime n := by
  apply Bool.eq_iff_iff.mpr
  rw [prime_iff,fastPrime,Bool.and_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none,trial_none n 2 (by decide)]
  constructor
  · rintro ⟨lo,pass⟩
    refine ⟨lo,?_⟩
    intro composite
    obtain ⟨d,h,sq⟩ := small_factor composite
    exact pass d h.1 sq h.2.2
  · rintro ⟨lo,none⟩
    exact ⟨lo,fun m hm sq rem => none ⟨m,hm,square_below hm sq,rem⟩⟩

theorem trial_prime {n p : Nat} (result : trial n 2 = some p) : prime p = true := by
  obtain ⟨lo,_,fac,least⟩ := trial_some (by decide) result
  apply (prime_iff p).mpr
  refine ⟨lo,?_⟩
  rintro ⟨d,hd,lt,rem⟩
  have dvd := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero rem)
    (Nat.dvd_of_mod_eq_zero fac.2.2)
  exact least d hd lt (Nat.mod_eq_zero_of_dvd dvd)

theorem trial_absent {n : Nat} (lo : 2 ≤ n) :
    trial n 2 = none ↔ prime n = true := by
  rw [← fast_correct,fastPrime,Bool.and_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none]
  simp [lo]

def factors (n : Nat) : List Nat :=
  if n < 2 then []
  else match _h : trial n 2 with
    | none => [n]
    | some p => p :: factors (n/p)
termination_by n
decreasing_by
  have hp := (trial_some (by decide) _h).2.2
  exact Nat.div_lt_self (by omega) hp.1.1

def product : List Nat → Nat
  | [] => 1
  | p :: ps => p * product ps

theorem member_dvd {p : Nat} {ps : List Nat} (h : p ∈ ps) : p ∣ product ps := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rw [product]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih mem) (Nat.dvd_mul_left _ _)

theorem factorization (n : Nat) (pos : 0 < n) :
    product (factors n) = n ∧ (∀ p ∈ factors n, prime p = true) ∧
      (factors n).Pairwise (· ≤ ·) := by
  rw [factors]
  split
  next small =>
    have : n = 1 := by omega
    simp [this,product]
  next large =>
    split
    next none =>
      have hn := (trial_absent (by omega)).mp none
      simp [hn,product]
    next p result =>
      obtain ⟨hp,_,fac,least⟩ := trial_some (by decide) result
      have comp := complementary fac
      have low := comp.1
      obtain ⟨prod,primes,sorted⟩ := factorization (n/p) (by omega)
      have eq := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero fac.2.2)
      refine ⟨?_,?_,?_⟩
      · rw [product,prod,Nat.mul_comm,eq]
      · rw [List.forall_mem_cons]
        exact ⟨trial_prime result,primes⟩
      · rw [List.pairwise_cons]
        refine ⟨?_,sorted⟩
        intro q hq
        have hlow := ((prime_iff q).mp (primes q hq)).1
        have divides : q ∣ n/p := by
          rw [← prod]
          exact member_dvd hq
        have rem := Nat.mod_eq_zero_of_dvd
          (Nat.dvd_trans divides (Nat.dvd_of_mod_eq_zero comp.2.2))
        by_cases lt : q < p
        · exact False.elim (least q hlow lt rem)
        · omega
termination_by n
decreasing_by
  exact Nat.div_lt_self pos hp

theorem prime_divisor {n : Nat} (lo : 2 ≤ n) : ∃ p, prime p = true ∧ p ∣ n := by
  obtain ⟨prod,primes,_⟩ := factorization n (by omega)
  cases eq : factors n with
  | nil =>
    rw [eq,product] at prod
    omega
  | cons p ps =>
    have mem : p ∈ factors n := by rw [eq]; simp
    have div := member_dvd mem
    rw [prod] at div
    exact ⟨p,primes p mem,div⟩

theorem product_positive {xs : List Nat} (h : ∀ x ∈ xs, 0 < x) : 0 < product xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [product]
    exact Nat.mul_pos (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem outside_list (xs : List Nat) (positive : ∀ x ∈ xs, 0 < x) :
    ∃ p, prime p = true ∧ p ∣ product xs + 1 ∧ p ∉ xs := by
  have pos := product_positive positive
  obtain ⟨p,hp,div⟩ := prime_divisor (n := product xs + 1) (by omega)
  refine ⟨p,hp,div,?_⟩
  intro mem
  have one : p ∣ 1 := (Nat.dvd_add_iff_right (member_dvd mem)).mpr div
  have le := Nat.le_of_dvd (by decide : 0 < 1) one
  have lo := ((prime_iff p).mp hp).1
  omega

theorem arbitrarily_large (n : Nat) : ∃ p, n < p ∧ prime p = true := by
  let xs := (List.range (n+1)).filter (fun i => decide (0 < i))
  have pos : ∀ x ∈ xs, 0 < x := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨p,hp,_,fresh⟩ := outside_list xs pos
  have lo := ((prime_iff p).mp hp).1
  refine ⟨p,?_,hp⟩
  by_cases le : p ≤ n
  · exact False.elim (fresh (List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩))
  · omega

end Primes

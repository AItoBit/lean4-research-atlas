import Atlas.Discovery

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

def AllPrime (xs : List Nat) : Prop := ∀ p ∈ xs, prime p = true

theorem divisor_cases {p d : Nat} (hp : prime p = true) (dv : d ∣ p) :
    d = 1 ∨ d = p := by
  have lo := ((prime_iff p).mp hp).1
  have le := Nat.le_of_dvd (by omega : 0 < p) dv
  have pos := Nat.pos_of_dvd_of_pos dv (by omega : 0 < p)
  by_cases small : d < 2
  · exact Or.inl (by omega)
  · by_cases lt : d < p
    · exact False.elim (noDivisor hp (by omega) lt (Nat.mod_eq_zero_of_dvd dv))
    · exact Or.inr (by omega)

theorem euclid_lemma {p a b : Nat} (hp : prime p = true) (dv : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  rcases divisor_cases hp (Nat.gcd_dvd_left p a) with cop | same
  · have h := Nat.dvd_gcd (Nat.dvd_mul_right p b) dv
    rw [Nat.gcd_mul_right,cop,Nat.one_mul] at h
    exact Or.inr h
  · have h := Nat.gcd_dvd_right p a
    rw [same] at h
    exact Or.inl h

theorem prime_not_one {p : Nat} (hp : prime p = true) : ¬ p ∣ 1 := by
  intro dv
  have h := Nat.le_of_dvd (by decide : 0 < 1) dv
  have lo := ((prime_iff p).mp hp).1
  omega

theorem prime_mem_iff {p : Nat} {xs : List Nat} (hp : prime p = true)
    (pr : AllPrime xs) : p ∈ xs ↔ p ∣ product xs := by
  refine ⟨member_dvd,?_⟩
  induction xs with
  | nil => exact fun h => False.elim (prime_not_one hp h)
  | cons q qs ih =>
    rw [product]
    intro dv
    rcases euclid_lemma hp dv with divides | tail
    · have lo := ((prime_iff p).mp hp).1
      have eq := (divisor_cases (pr q List.mem_cons_self) divides).resolve_left (by omega)
      exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (ih (fun r hr => pr r (List.mem_cons_of_mem _ hr)) tail)

theorem product_perm {xs ys : List Nat} (perm : xs.Perm ys) : product xs = product ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [product,product,ih]
  | swap x y xs => simp only [product]; rw [← Nat.mul_assoc,Nat.mul_comm y x,Nat.mul_assoc]
  | trans _ _ a b => exact a.trans b

theorem product_unique {xs ys : List Nat} (px : AllPrime xs) (py : AllPrime ys)
    (eq : product xs = product ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons q qs =>
      have dv := member_dvd (show q ∈ q :: qs from List.mem_cons_self)
      rw [← eq] at dv
      exact False.elim (prime_not_one (py q List.mem_cons_self) dv)
  | cons p ps ih =>
    have hp := px p List.mem_cons_self
    have dv := member_dvd (show p ∈ p :: ps from List.mem_cons_self)
    rw [eq] at dv
    have mem := (prime_mem_iff hp py).mpr dv
    have perm := List.perm_cons_erase mem
    have lo := ((prime_iff p).mp hp).1
    rw [product_perm perm,product,product] at eq
    have tail := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) eq
    have pr : AllPrime (ys.erase p) :=
      fun q hq => py q (perm.mem_iff.mpr (List.mem_cons_of_mem _ hq))
    have step := ih (fun q hq => px q (List.mem_cons_of_mem _ hq)) pr tail
    exact (step.cons p).trans perm.symm

theorem ordered_perm {xs ys : List Nat} (perm : xs.Perm ys)
    (sx : xs.Pairwise (· ≤ ·)) (sy : ys.Pairwise (· ≤ ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero perm.length_eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => have := perm.length_eq; simp at this
    | cons y ys =>
      obtain ⟨lx,tx⟩ := List.pairwise_cons.mp sx
      obtain ⟨ly,ty⟩ := List.pairwise_cons.mp sy
      have xy : x ≤ y := by
        rcases List.mem_cons.mp (perm.mem_iff.mpr (List.mem_cons_self (a := y))) with eq | mem
        · omega
        · exact lx y mem
      have yx : y ≤ x := by
        rcases List.mem_cons.mp (perm.mem_iff.mp (List.mem_cons_self (a := x))) with eq | mem
        · omega
        · exact ly x mem
      have eq := Nat.le_antisymm xy yx
      subst y
      exact congrArg (List.cons x) (ih (List.Perm.cons_inv perm) tx ty)

theorem factors_unique {n : Nat} (pos : 0 < n) {xs : List Nat}
    (pr : AllPrime xs) (sorted : xs.Pairwise (· ≤ ·)) (rebuild : product xs = n) :
    xs = factors n := by
  obtain ⟨prod,primes,order⟩ := factorization n pos
  exact ordered_perm (product_unique pr primes (rebuild.trans prod.symm)) sorted order

theorem product_append (xs ys : List Nat) :
    product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => rw [List.cons_append,product,ih,product,Nat.mul_assoc]

theorem factors_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (factors (a*b)).Perm (factors a ++ factors b) := by
  obtain ⟨pa,qa,_⟩ := factorization a ha
  obtain ⟨pb,qb,_⟩ := factorization b hb
  obtain ⟨p,q,_⟩ := factorization (a*b) (Nat.mul_pos ha hb)
  apply product_unique q
  · intro r hr
    exact (List.mem_append.mp hr).elim (qa r) (qb r)
  · rw [product_append,pa,pb,p]

def multiplicity (p n : Nat) : Nat := (factors n).count p

theorem multiplicity_mul (p : Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    multiplicity p (a*b) = multiplicity p a + multiplicity p b := by
  unfold multiplicity
  rw [(factors_mul ha hb).count_eq p,List.count_append]

theorem multiplicity_pow (p : Nat) {n : Nat} (pos : 0 < n) (k : Nat) :
    multiplicity p (n^k) = k * multiplicity p n := by
  induction k with
  | zero =>
    have one : factors 1 = [] := by rw [factors]; simp
    simp [multiplicity,one]
  | succ k ih =>
    rw [Nat.pow_succ,multiplicity_mul p (Nat.pow_pos pos) pos,ih,Nat.succ_mul]

theorem multiplicity_dvd (p : Nat) {a b : Nat} (pos : 0 < b) (dv : a ∣ b) :
    multiplicity p a ≤ multiplicity p b := by
  obtain ⟨k,rfl⟩ := dv
  have ha := Nat.pos_of_mul_pos_right pos
  have hk := Nat.pos_of_mul_pos_left pos
  rw [multiplicity_mul p ha hk]
  omega

theorem singleton_prime {p : Nat} (hp : prime p = true) : factors p = [p] := by
  have lo := ((prime_iff p).mp hp).1
  apply Eq.symm
  apply factors_unique (by omega)
  · intro q hq
    simp at hq
    exact hq.symm ▸ hp
  · simp
  · simp [product]

theorem prime_power_count {p : Nat} (hp : prime p = true) (k : Nat) :
    multiplicity p (p^k) = k := by
  have lo := ((prime_iff p).mp hp).1
  rw [multiplicity_pow p (by omega)]
  simp [multiplicity,singleton_prime hp]

theorem power_dvd_product (p : Nat) (xs : List Nat) :
    p ^ (xs.count p) ∣ product xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    by_cases h : x = p
    · subst x
      rw [List.count_cons_self,Nat.pow_succ,product,Nat.mul_comm]
      exact Nat.mul_dvd_mul (Nat.dvd_refl p) ih
    · rw [List.count_cons_of_ne h,product]
      exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)

theorem power_dvd_iff {p n : Nat} (hp : prime p = true) (pos : 0 < n) (k : Nat) :
    p^k ∣ n ↔ k ≤ multiplicity p n := by
  constructor
  · intro dv
    rw [← prime_power_count hp k]
    exact multiplicity_dvd p pos dv
  · intro le
    have div := power_dvd_product p (factors n)
    rw [(factorization n pos).1] at div
    exact Nat.dvd_trans (Nat.pow_dvd_pow p le) div

theorem multiplicity_ext {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (same : ∀ p, prime p = true → multiplicity p a = multiplicity p b) : a = b := by
  obtain ⟨pa,qa,_⟩ := factorization a ha
  obtain ⟨pb,qb,_⟩ := factorization b hb
  have perm : (factors a).Perm (factors b) := by
    apply List.perm_iff_count.mpr
    intro p
    by_cases hp : prime p = true
    · exact same p hp
    · rw [List.count_eq_zero.mpr (fun h => hp (qa p h)),
          List.count_eq_zero.mpr (fun h => hp (qb p h))]
  exact pa.symm.trans ((product_perm perm).trans pb)

theorem no_rational_square_root {p : Nat} (hp : prime p = true)
    (a b : Nat) (hb : 0 < b) : a^2 ≠ p * b^2 := by
  intro eq
  have lo := ((prime_iff p).mp hp).1
  have pp : 0 < p := by omega
  have ha : 0 < a := by
    have pos := Nat.mul_pos pp (Nat.pow_pos hb (n := 2))
    rw [← eq] at pos
    by_cases h : a = 0
    · simp [h] at pos
    · omega
  have counts := congrArg (multiplicity p) eq
  rw [multiplicity_pow p ha,multiplicity_mul p pp (Nat.pow_pos hb),
      multiplicity_pow p hb] at counts
  have one : multiplicity p p = 1 := by simp [multiplicity,singleton_prime hp]
  omega

section Exponents

variable {a b c p : Nat}

theorem gcd_exponent (hp : prime p = true) (ha : 0 < a) (hb : 0 < b) :
    multiplicity p (Nat.gcd a b) = min (multiplicity p a) (multiplicity p b) := by
  apply Nat.le_antisymm
  · have x := multiplicity_dvd p ha (Nat.gcd_dvd_left a b)
    have y := multiplicity_dvd p hb (Nat.gcd_dvd_right a b)
    omega
  · apply (power_dvd_iff hp (Nat.gcd_pos_of_pos_left b ha) _).mp
    exact Nat.dvd_gcd ((power_dvd_iff hp ha _).mpr (Nat.min_le_left _ _))
      ((power_dvd_iff hp hb _).mpr (Nat.min_le_right _ _))

theorem lcm_positive (ha : 0 < a) (hb : 0 < b) : 0 < Nat.lcm a b := by
  have pos := Nat.mul_pos ha hb
  rw [← Nat.gcd_mul_lcm] at pos
  exact Nat.pos_of_mul_pos_left pos

theorem lcm_exponent (hp : prime p = true) (ha : 0 < a) (hb : 0 < b) :
    multiplicity p (Nat.lcm a b) = max (multiplicity p a) (multiplicity p b) := by
  have eq := congrArg (multiplicity p) (Nat.gcd_mul_lcm a b)
  rw [multiplicity_mul p (Nat.gcd_pos_of_pos_left b ha) (lcm_positive ha hb),
      gcd_exponent hp ha hb,multiplicity_mul p ha hb] at eq
  omega

theorem dvd_by_exponents (ha : 0 < a) (hb : 0 < b) :
    a ∣ b ↔ ∀ q, prime q = true → multiplicity q a ≤ multiplicity q b := by
  constructor
  · exact fun dv q _ => multiplicity_dvd q hb dv
  · intro le
    have eq : Nat.gcd a b = a := by
      apply multiplicity_ext (Nat.gcd_pos_of_pos_left b ha) ha
      intro q hq
      rw [gcd_exponent hq ha hb,Nat.min_eq_left (le q hq)]
    exact eq ▸ Nat.gcd_dvd_right a b

theorem one_exponent (p : Nat) : multiplicity p 1 = 0 := by
  have eq : factors 1 = [] := by rw [factors]; simp
  simp [multiplicity,eq]

theorem prime_dvd_iff (hp : prime p = true) (ha : 0 < a) :
    p ∣ a ↔ 0 < multiplicity p a := by
  simpa using power_dvd_iff hp ha 1

theorem coprime_iff (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd a b = 1 ↔ ∀ q, prime q = true → q ∣ a → ¬ q ∣ b := by
  constructor
  · intro eq q hq da db
    have dv := Nat.dvd_gcd da db
    rw [eq] at dv
    exact prime_not_one hq dv
  · intro disjoint
    apply multiplicity_ext (Nat.gcd_pos_of_pos_left b ha) (by decide)
    intro q hq
    rw [gcd_exponent hq ha hb,one_exponent]
    have h := disjoint q hq
    rw [prime_dvd_iff hq ha,prime_dvd_iff hq hb] at h
    omega

theorem coprime_cancel (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (cop : Nat.gcd a b = 1) (dv : a ∣ b*c) : a ∣ c := by
  apply (dvd_by_exponents ha hc).mpr
  intro q hq
  have le := multiplicity_dvd q (Nat.mul_pos hb hc) dv
  rw [multiplicity_mul q hb hc] at le
  have eq := gcd_exponent hq ha hb
  rw [cop,one_exponent] at eq
  omega

theorem gcd_over_lcm (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  have ab := Nat.gcd_pos_of_pos_left b ha
  have ac := Nat.gcd_pos_of_pos_left c ha
  apply multiplicity_ext (Nat.gcd_pos_of_pos_left _ ha) (lcm_positive ab ac)
  intro q hq
  rw [gcd_exponent hq ha (lcm_positive hb hc),lcm_exponent hq hb hc,
      lcm_exponent hq ab ac,gcd_exponent hq ha hb,gcd_exponent hq ha hc]
  omega

theorem lcm_over_gcd (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.lcm a (Nat.gcd b c) = Nat.gcd (Nat.lcm a b) (Nat.lcm a c) := by
  have bc := Nat.gcd_pos_of_pos_left c hb
  have ab := lcm_positive ha hb
  have ac := lcm_positive ha hc
  apply multiplicity_ext (lcm_positive ha bc) (Nat.gcd_pos_of_pos_left _ ab)
  intro q hq
  rw [lcm_exponent hq ha bc,gcd_exponent hq hb hc,
      gcd_exponent hq ab ac,lcm_exponent hq ha hb,lcm_exponent hq ha hc]
  omega

theorem zero_exponent (p : Nat) : multiplicity p 0 = 0 := by
  have eq : factors 0 = [] := by rw [factors]; simp
  simp [multiplicity,eq]

theorem zero_boundary (hp : prime p = true) :
    multiplicity p (Nat.gcd 0 p) ≠ min (multiplicity p 0) (multiplicity p p) ∧
    multiplicity p (Nat.lcm 0 p) ≠ max (multiplicity p 0) (multiplicity p p) := by
  have ep : multiplicity p p = 1 := by simp [multiplicity,singleton_prime hp]
  rw [Nat.gcd_zero_left,Nat.lcm_zero_left,zero_exponent,ep]
  decide

theorem gcd_pow (ha : 0 < a) (hb : 0 < b) (k : Nat) :
    Nat.gcd (a^k) (b^k) = (Nat.gcd a b)^k := by
  have g := Nat.gcd_pos_of_pos_left b ha
  apply multiplicity_ext (Nat.gcd_pos_of_pos_left _ (Nat.pow_pos ha)) (Nat.pow_pos g)
  intro q hq
  rw [gcd_exponent hq (Nat.pow_pos ha) (Nat.pow_pos hb),multiplicity_pow q ha,
      multiplicity_pow q hb,multiplicity_pow q g,gcd_exponent hq ha hb,Nat.mul_min_mul_left]

theorem pow_dvd_reflect {k : Nat} (hk : 0 < k) : a^k ∣ b^k ↔ a ∣ b := by
  constructor
  · intro dv
    by_cases zero : b = 0
    · simp [zero]
    have hb : 0 < b := by omega
    have pos := Nat.pos_of_dvd_of_pos dv (Nat.pow_pos hb)
    have ha : 0 < a := by
      by_cases h : a = 0
      · rw [h,Nat.zero_pow (by omega)] at pos
        omega
      · omega
    apply (dvd_by_exponents ha hb).mpr
    intro q _
    have le := multiplicity_dvd q (Nat.pow_pos hb) dv
    rw [multiplicity_pow q ha,multiplicity_pow q hb] at le
    exact Nat.le_of_mul_le_mul_left le hk
  · rintro ⟨d,rfl⟩
    exact ⟨d^k,(Nat.mul_pow a d k)⟩

theorem integral_root {n k : Nat} (hk : 0 < k) (hb : 0 < b)
    (eq : a^k = n*b^k) : ∃ t, a = b*t ∧ n = t^k := by
  have dv : b^k ∣ a^k := by rw [eq]; exact Nat.dvd_mul_left _ _
  obtain ⟨t,rfl⟩ := (pow_dvd_reflect hk).mp dv
  rw [Nat.mul_pow,Nat.mul_comm n] at eq
  exact ⟨t,rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hb) eq.symm⟩

theorem reduced_unique {d : Nat} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (ab : Nat.gcd a b = 1) (cd : Nat.gcd c d = 1)
    (eq : a*d = c*b) : a = c ∧ b = d := by
  have ac : a ∣ c := by
    apply coprime_cancel ha hb hc ab
    rw [Nat.mul_comm b,← eq]
    exact Nat.dvd_mul_right _ _
  have ca : c ∣ a := by
    apply coprime_cancel hc hd ha cd
    rw [Nat.mul_comm d,eq]
    exact Nat.dvd_mul_right _ _
  have same := Nat.dvd_antisymm ac ca
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha eq.symm⟩

theorem reduce_fraction (ha : 0 < a) (hb : 0 < b) :
    ∃ x y, 0 < x ∧ 0 < y ∧ Nat.gcd x y = 1 ∧ a*y = x*b := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have da : g ∣ a := Nat.gcd_dvd_left a b
  have db : g ∣ b := Nat.gcd_dvd_right a b
  refine ⟨a/g,b/g,Nat.div_pos (Nat.le_of_dvd ha da) hg,
    Nat.div_pos (Nat.le_of_dvd hb db) hg,
    Nat.gcd_div_gcd_div_gcd_of_pos_left ha,?_⟩
  calc
    a * (b/g) = (a/g*g) * (b/g) := by rw [Nat.div_mul_cancel da]
    _ = a/g * b := by rw [Nat.mul_assoc,Nat.mul_comm g,Nat.div_mul_cancel db]

end Exponents
section PerfectPowers

variable {n k : Nat}

def ExponentsDivisible (n k : Nat) : Prop :=
  ∀ p, prime p = true → k ∣ multiplicity p n

theorem strip_power {p : Nat} (hn : 0 < n) (hk : 0 < k)
    (hp : prime p = true) (dv : p ∣ n) (all : ExponentsDivisible n k) :
    p^k ∣ n ∧ 0 < n / p^k ∧ n / p^k < n ∧ ExponentsDivisible (n / p^k) k := by
  have pos := (prime_dvd_iff hp hn).mp dv
  have le := Nat.le_of_dvd pos (all p hp)
  have divides := (power_dvd_iff hp hn k).mpr le
  have lo := ((prime_iff p).mp hp).1
  have large : 1 < p^k := by
    have t := Nat.pow_le_pow_right (by omega : 0 < p) hk
    rw [Nat.pow_one] at t
    omega
  have small := Nat.div_lt_self hn large
  have qpos := Nat.div_pos (Nat.le_of_dvd hn divides) (by omega : 0 < p^k)
  refine ⟨divides,qpos,small,?_⟩
  intro q hq
  have sum := all q hq
  have eq := congrArg (multiplicity q) (Nat.div_mul_cancel divides)
  rw [multiplicity_mul q qpos (by omega),multiplicity_pow q (by omega)] at eq
  rw [← eq,Nat.add_comm] at sum
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right k _)).mpr sum

theorem power_of_exponents {n : Nat} (hk : 0 < k) (hn : 0 < n) (all : ExponentsDivisible n k) :
    ∃ r, r^k = n := by
  by_cases one : n = 1
  · exact ⟨1,by simp [one]⟩
  obtain ⟨p,hp,dv⟩ := prime_divisor (by omega : 2 ≤ n)
  obtain ⟨divides,pos,lt,rest⟩ := strip_power hn hk hp dv all
  obtain ⟨r,eq⟩ := power_of_exponents hk pos rest
  exact ⟨r*p,by rw [Nat.mul_pow,eq,Nat.div_mul_cancel divides]⟩
termination_by n
decreasing_by exact lt

theorem perfect_power_iff (n : Nat) (hk : 0 < k) :
    (∃ r : Nat, r^k = n) ↔ ExponentsDivisible n k := by
  constructor
  · rintro ⟨r,rfl⟩ p _
    by_cases zero : r = 0
    · rw [zero,Nat.zero_pow (by omega),zero_exponent]
      exact Nat.dvd_zero _
    · rw [multiplicity_pow p (by omega)]
      exact Nat.dvd_mul_right _ _
  · intro all
    by_cases zero : n = 0
    · exact ⟨0,by rw [Nat.zero_pow (by omega),zero]⟩
    · exact power_of_exponents hk (by omega) all

def powerCheck (n k : Nat) : Bool :=
  (factors n).all (fun p => decide (k ∣ multiplicity p n))

theorem check_exponents (n k : Nat) :
    powerCheck n k = true ↔ ExponentsDivisible n k := by
  simp only [powerCheck,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro pass p _
    by_cases mem : p ∈ factors n
    · exact pass p mem
    · unfold multiplicity
      rw [List.count_eq_zero.mpr mem]
      exact Nat.dvd_zero _
  · intro all p mem
    by_cases zero : n = 0
    · subst n
      rw [zero_exponent]
      exact Nat.dvd_zero _
    · exact all p ((factorization n (by omega)).2.1 p mem)

theorem powerCheck_correct (n : Nat) (hk : 0 < k) :
    powerCheck n k = true ↔ ∃ r : Nat, r^k = n :=
  (check_exponents n k).trans (perfect_power_iff n hk).symm

def bisect (n k lo hi : Nat) : Nat :=
  if h : lo+1 < hi then
    let mid := (lo+hi)/2
    if mid^k ≤ n then bisect n k mid hi else bisect n k lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem bisect_spec (n k lo hi : Nat) (left : lo^k ≤ n) (right : n < hi^k)
    (lt : lo < hi) :
    (bisect n k lo hi)^k ≤ n ∧ n < (bisect n k lo hi + 1)^k := by
  rw [bisect]
  by_cases room : lo+1 < hi
  · rw [dif_pos room]
    dsimp only
    by_cases lower : ((lo+hi)/2)^k ≤ n
    · rw [if_pos lower]
      exact bisect_spec n k _ hi lower right (by omega)
    · rw [if_neg lower]
      exact bisect_spec n k lo ((lo+hi)/2) left (by omega) (by omega)
  · rw [dif_neg room,show lo+1 = hi by omega]
    exact ⟨left,right⟩
termination_by hi-lo
decreasing_by all_goals omega

def floorRoot (n k : Nat) : Nat := bisect n k 0 (n+1)

theorem floorRoot_spec (n : Nat) (hk : 0 < k) :
    (floorRoot n k)^k ≤ n ∧ n < (floorRoot n k + 1)^k := by
  apply bisect_spec
  · rw [Nat.zero_pow (by omega)]
    omega
  · have le := Nat.pow_le_pow_right (by omega : 0 < n+1) hk
    rw [Nat.pow_one] at le
    omega
  · omega

theorem floorRoot_le_iff (n r : Nat) (hk : 0 < k) :
    r ≤ floorRoot n k ↔ r^k ≤ n := by
  obtain ⟨low,high⟩ := floorRoot_spec n hk
  constructor
  · intro le
    exact Nat.le_trans (Nat.pow_le_pow_left le _) low
  · intro ok
    by_cases h : r ≤ floorRoot n k
    · exact h
    · have le := Nat.pow_le_pow_left (by omega : floorRoot n k + 1 ≤ r) k
      omega

theorem floorRoot_mono {m : Nat} (le : m ≤ n) (hk : 0 < k) :
    floorRoot m k ≤ floorRoot n k :=
  (floorRoot_le_iff n _ hk).mpr (Nat.le_trans (floorRoot_spec m hk).1 le)

theorem floorRoot_pow (r : Nat) (hk : 0 < k) : floorRoot (r^k) k = r := by
  have lower := (floorRoot_le_iff (r^k) r hk).mpr (Nat.le_refl _)
  have upper := (floorRoot_spec (r^k) hk).1
  by_cases lt : r < floorRoot (r^k) k
  · have bad := Nat.pow_lt_pow_left lt (by omega : k ≠ 0)
    omega
  · omega

def exactRoot (n k : Nat) : Option Nat :=
  let r := floorRoot n k
  if r^k = n then some r else none

theorem exactRoot_some (n r : Nat) (hk : 0 < k) :
    exactRoot n k = some r ↔ r^k = n := by
  constructor
  · unfold exactRoot
    dsimp only
    split
    next eq =>
      intro h
      injection h with same
      exact same ▸ eq
    next => intro h; contradiction
  · intro eq
    subst n
    simp [exactRoot,floorRoot_pow r hk]

theorem exactRoot_none (n : Nat) (hk : 0 < k) :
    exactRoot n k = none ↔ ¬ ∃ r : Nat, r^k = n := by
  constructor
  · rintro h ⟨r,eq⟩
    have pass := (exactRoot_some n r hk).mpr eq
    rw [h] at pass
    contradiction
  · intro absent
    cases h : exactRoot n k with
    | none => rfl
    | some r => exact False.elim (absent ⟨r,(exactRoot_some n r hk).mp h⟩)

theorem root_algorithms_agree (n : Nat) (hk : 0 < k) :
    (exactRoot n k).isSome = powerCheck n k := by
  apply Bool.eq_iff_iff.mpr
  rw [powerCheck_correct n hk,Option.isSome_iff_exists]
  exact exists_congr (fun r => exactRoot_some n r hk)

def commonExponent (n : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.gcd (multiplicity p n) (commonExponent n ps)

def maximalOrder (n : Nat) := commonExponent n (factors n)

theorem commonExponent_spec (n k : Nat) (xs : List Nat) :
    k ∣ commonExponent n xs ↔ ∀ p ∈ xs, k ∣ multiplicity p n := by
  induction xs with
  | nil => simp [commonExponent]
  | cons p ps ih =>
    rw [commonExponent,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left _ _),
      Nat.dvd_trans h (Nat.gcd_dvd_right _ _)⟩,fun h => Nat.dvd_gcd h.1 h.2⟩

theorem order_iff (n : Nat) (hk : 0 < k) :
    k ∣ maximalOrder n ↔ ∃ r : Nat, r^k = n := by
  rw [← powerCheck_correct n hk,maximalOrder,commonExponent_spec]
  simp only [powerCheck,List.all_eq_true,decide_eq_true_eq]

theorem maximalOrder_pos (hn : 1 < n) : 0 < maximalOrder n := by
  unfold maximalOrder
  cases h : factors n with
  | nil =>
    have eq := (factorization n (by omega)).1
    rw [h,product] at eq
    omega
  | cons p ps =>
    rw [commonExponent]
    apply Nat.gcd_pos_of_pos_left
    unfold multiplicity
    rw [List.count_pos_iff,h]
    exact List.mem_cons_self

theorem maximalOrder_spec (hn : 1 < n) :
    (∃ r : Nat, r^(maximalOrder n) = n) ∧
    ∀ j : Nat, 0 < j → (∃ r : Nat, r^j = n) → j ≤ maximalOrder n := by
  have pos := maximalOrder_pos hn
  exact ⟨(order_iff n pos).mp (Nat.dvd_refl _),
    fun j hj ex => Nat.le_of_dvd pos ((order_iff n hj).mpr ex)⟩

theorem primitive_base (hn : 1 < n) {r : Nat} (eq : r^(maximalOrder n) = n)
    {j t : Nat} (hj : 0 < j) (power : t^j = r) : j = 1 := by
  have pos := maximalOrder_pos hn
  have productPower : t^(j * maximalOrder n) = n := by rw [Nat.pow_mul,power,eq]
  have bound := (maximalOrder_spec hn).2 _ (Nat.mul_pos hj pos) ⟨t,productPower⟩
  have le := Nat.le_of_mul_le_mul_right
    (show j * maximalOrder n ≤ 1 * maximalOrder n by simpa using bound) pos
  omega

theorem base_gt_one {r : Nat} (hn : 1 < n) (eq : r^k = n) : 1 < r := by
  by_cases le : r ≤ 1
  · have bound := Nat.pow_le_pow_left le k
    rw [eq,Nat.one_pow] at bound
    omega
  · omega

theorem order_bound (hn : 1 < n) {r : Nat} (eq : r^k = n) : k ≤ n.log2 := by
  apply (Nat.le_log2 (by omega : n ≠ 0)).mpr
  have bound := Nat.pow_le_pow_left (base_gt_one hn eq : 2 ≤ r) k
  exact eq ▸ bound

theorem maximalOrder_bound (hn : 1 < n) : maximalOrder n ≤ n.log2 := by
  obtain ⟨_,eq⟩ := (maximalOrder_spec hn).1
  exact order_bound hn eq

inductive Trace (n k : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop {lo hi} (done : hi ≤ lo+1) : Trace n k lo hi lo 0
  | right {lo hi r steps} (room : lo+1 < hi) (test : ((lo+hi)/2)^k ≤ n)
      (tail : Trace n k ((lo+hi)/2) hi r steps) : Trace n k lo hi r (steps+1)
  | left {lo hi r steps} (room : lo+1 < hi) (test : n < ((lo+hi)/2)^k)
      (tail : Trace n k lo ((lo+hi)/2) r steps) : Trace n k lo hi r (steps+1)

theorem trace_result {lo hi r steps : Nat} (t : Trace n k lo hi r steps) :
    bisect n k lo hi = r := by
  induction t with
  | stop done => rw [bisect,dif_neg (by omega)]
  | right room test _ ih =>
    rw [bisect,dif_pos room]
    dsimp only
    rw [if_pos test,ih]
  | left room test _ ih =>
    rw [bisect,dif_pos room]
    dsimp only
    rw [if_neg (by omega),ih]

theorem trace_exists (n k lo hi : Nat) :
    ∃ steps, Trace n k lo hi (bisect n k lo hi) steps := by
  by_cases room : lo+1 < hi
  · by_cases test : ((lo+hi)/2)^k ≤ n
    · obtain ⟨steps,tail⟩ := trace_exists n k ((lo+hi)/2) hi
      have t := Trace.right room test tail
      exact ⟨steps+1,by rw [trace_result t]; exact t⟩
    · obtain ⟨steps,tail⟩ := trace_exists n k lo ((lo+hi)/2)
      have t := Trace.left room (by omega) tail
      exact ⟨steps+1,by rw [trace_result t]; exact t⟩
  · rw [bisect,dif_neg room]
    exact ⟨0,Trace.stop (by omega)⟩
termination_by hi-lo
decreasing_by all_goals omega

theorem trace_budget {lo hi r steps : Nat} (t : Trace n k lo hi r steps)
    (budget : Nat) (width : hi-lo ≤ 2^budget) : steps ≤ budget := by
  induction t generalizing budget with
  | stop => omega
  | right room _ _ ih =>
    cases budget with
    | zero => simp at width; omega
    | succ b =>
      rw [Nat.pow_succ] at width
      exact Nat.succ_le_succ (ih b (by omega))
  | left room _ _ ih =>
    cases budget with
    | zero => simp at width; omega
    | succ b =>
      rw [Nat.pow_succ] at width
      exact Nat.succ_le_succ (ih b (by omega))

theorem trace_lower {lo hi r steps : Nat} (t : Trace n k lo hi r steps)
    (budget : Nat) (width : 2^budget ≤ hi-lo) : budget ≤ steps := by
  induction t generalizing budget with
  | stop done =>
    cases budget with
    | zero => omega
    | succ b =>
      have pos := Nat.pow_pos (by decide : 0 < 2) (n := b)
      rw [Nat.pow_succ] at width
      omega
  | right room _ _ ih =>
    cases budget with
    | zero => omega
    | succ b =>
      rw [Nat.pow_succ] at width
      exact Nat.succ_le_succ (ih b (by omega))
  | left room _ _ ih =>
    cases budget with
    | zero => omega
    | succ b =>
      rw [Nat.pow_succ] at width
      exact Nat.succ_le_succ (ih b (by omega))

theorem dyadic_steps {lo hi r steps b : Nat} (t : Trace n k lo hi r steps)
    (width : hi-lo = 2^b) : steps = b :=
  Nat.le_antisymm (trace_budget t b (Nat.le_of_eq width))
    (trace_lower t b (Nat.le_of_eq width.symm))

theorem floorRoot_cost (n k : Nat) :
    ∃ steps, Trace n k 0 (n+1) (floorRoot n k) steps ∧
      (n+1).log2 ≤ steps ∧ steps ≤ n.log2+1 := by
  obtain ⟨steps,t⟩ := trace_exists n k 0 (n+1)
  have lower := Nat.log2_self_le (by omega : n+1 ≠ 0)
  have upper := Nat.lt_log2_self (n := n)
  exact ⟨steps,t,trace_lower t _ (by omega),trace_budget t _ (by omega)⟩

def rootBits (n k : Nat) : Nat := n.log2 / k + 1

def shortRoot (n k : Nat) : Nat := bisect n k 0 (2 ^ rootBits n k)

theorem short_upper (n : Nat) (hk : 0 < k) : n < (2 ^ rootBits n k)^k := by
  have lt : n.log2 < rootBits n k * k := by
    apply (Nat.div_lt_iff_lt_mul hk).mp
    unfold rootBits
    omega
  rw [← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide : 0 < 2) lt)

theorem short_spec (n : Nat) (hk : 0 < k) :
    (shortRoot n k)^k ≤ n ∧ n < (shortRoot n k+1)^k := by
  apply bisect_spec
  · rw [Nat.zero_pow (by omega)]
    omega
  · exact short_upper n hk
  · exact Nat.pow_pos (by decide)

theorem short_correct (n : Nat) (hk : 0 < k) : shortRoot n k = floorRoot n k := by
  obtain ⟨le,lt⟩ := short_spec n hk
  have lower := (floorRoot_le_iff n _ hk).mpr le
  have upper : ¬ shortRoot n k+1 ≤ floorRoot n k := fun h =>
    Nat.not_le_of_lt lt ((floorRoot_le_iff n _ hk).mp h)
  omega

theorem short_cost (n : Nat) (hk : 0 < k) :
    Trace n k 0 (2 ^ rootBits n k) (floorRoot n k) (rootBits n k) := by
  obtain ⟨steps,t⟩ := trace_exists n k 0 (2 ^ rootBits n k)
  have count := dyadic_steps t (b := rootBits n k) (by simp)
  rw [count] at t
  rw [← short_correct n hk]
  exact t

theorem optimal_dyadic_bound (hn : 0 < n) (hk : 0 < k) (b : Nat) :
    n < (2^b)^k ↔ rootBits n k ≤ b := by
  rw [← Nat.pow_mul,← Nat.log2_lt (by omega : n ≠ 0),
    ← Nat.div_lt_iff_lt_mul hk]
  exact Iff.rfl

theorem short_budget_comparison (hn : 0 < n) {steps : Nat}
    (t : Trace n k 0 (n+1) (floorRoot n k) steps) :
    rootBits n k ≤ steps + 1 := by
  have width : 2^n.log2 ≤ n+1-0 := by
    have := Nat.log2_self_le (by omega : n ≠ 0)
    omega
  have bound := trace_lower t _ width
  have le := Nat.div_le_self n.log2 k
  unfold rootBits
  omega

def shortExact (n k : Nat) : Option Nat :=
  let r := shortRoot n k
  if r^k = n then some r else none

theorem shortExact_correct (n : Nat) (hk : 0 < k) :
    shortExact n k = exactRoot n k := by
  simp only [shortExact,exactRoot,short_correct n hk]

def scanRoots (n : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | k+1 =>
    match shortExact n (k+1) with
    | some r => some (r,k+1)
    | none => scanRoots n k

theorem scan_sound {limit r : Nat} (h : scanRoots n limit = some (r,k)) :
    0 < k ∧ k ≤ limit ∧ r^k = n ∧
    ∀ j t : Nat, k < j → j ≤ limit → t^j ≠ n := by
  induction limit with
  | zero => contradiction
  | succ m ih =>
    rw [scanRoots,shortExact_correct n (by omega : 0 < m+1)] at h
    cases eq : exactRoot n (m+1) with
    | some x =>
      simp only [eq,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by omega,by omega,(exactRoot_some n x (by omega)).mp eq,
        fun j t lt le => by omega⟩
    | none =>
      rw [eq] at h
      obtain ⟨pos,le,power,above⟩ := ih h
      refine ⟨pos,by omega,power,?_⟩
      intro j t lt bound
      by_cases last : j = m+1
      · subst j
        exact fun e => (exactRoot_none n (by omega)).mp eq ⟨t,e⟩
      · exact above j t lt (by omega)

theorem scan_exists (n limit : Nat) (pos : 0 < limit) :
    ∃ r j, scanRoots n limit = some (r,j) := by
  induction limit with
  | zero => omega
  | succ m ih =>
    rw [scanRoots,shortExact_correct n (by omega : 0 < m+1)]
    cases eq : exactRoot n (m+1) with
    | some r => exact ⟨r,m+1,rfl⟩
    | none =>
      by_cases zero : m = 0
      · subst m
        exact False.elim ((exactRoot_none n (by decide)).mp eq ⟨n,Nat.pow_one n⟩)
      · exact ih (by omega)

def decompose (n : Nat) : Option (Nat × Nat) := scanRoots n n.log2

theorem decomposition_spec {r : Nat} (hn : 1 < n) :
    decompose n = some (r,k) ↔ k = maximalOrder n ∧ r^k = n := by
  have result : ∀ a b, decompose n = some (a,b) → b = maximalOrder n ∧ a^b = n := by
    intro a b h
    obtain ⟨pos,_,pow,above⟩ := scan_sound h
    have le := (maximalOrder_spec hn).2 b pos ⟨a,pow⟩
    obtain ⟨t,eq⟩ := (maximalOrder_spec hn).1
    have neg : ¬ b < maximalOrder n :=
      fun lt => above _ t lt (maximalOrder_bound hn) eq
    exact ⟨by omega,pow⟩
  refine ⟨result r k,?_⟩
  rintro ⟨rfl,eq⟩
  have positive := maximalOrder_pos hn
  have bound := maximalOrder_bound hn
  obtain ⟨a,b,h⟩ := scan_exists n n.log2 (by omega)
  obtain ⟨ord,pow⟩ := result a b h
  subst b
  have same := congrArg (fun x => floorRoot x (maximalOrder n)) (pow.trans eq.symm)
  simp only [floorRoot_pow _ positive] at same
  exact same ▸ h

theorem decomposition_none (n : Nat) : decompose n = none ↔ n ≤ 1 := by
  constructor
  · intro h
    by_cases small : n ≤ 1
    · exact small
    · obtain ⟨r,eq⟩ := (maximalOrder_spec (by omega : 1 < n)).1
      have some := (decomposition_spec (by omega : 1 < n)).mpr ⟨rfl,eq⟩
      rw [h] at some
      contradiction
  · intro le
    unfold decompose
    rw [Nat.log2,if_neg (by omega)]
    rfl

theorem maximalOrder_pow (hn : 1 < n) (hk : 0 < k) :
    maximalOrder (n^k) = k * maximalOrder n := by
  have large : 1 < n^k := by
    have le := Nat.pow_le_pow_right (by omega : 0 < n) hk
    rw [Nat.pow_one] at le
    omega
  have pos := maximalOrder_pos hn
  obtain ⟨r,eq⟩ := (maximalOrder_spec hn).1
  have root : r^(k * maximalOrder n) = n^k := by
    rw [Nat.mul_comm,Nat.pow_mul,eq]
  have lower := (maximalOrder_spec large).2 _ (Nat.mul_pos hk pos) ⟨r,root⟩
  have div := (order_iff (n^k) hk).mpr ⟨n,rfl⟩
  obtain ⟨d,hd⟩ := div
  have positive := maximalOrder_pos large
  rw [hd] at positive
  have dp := Nat.pos_of_mul_pos_left positive
  obtain ⟨t,pow⟩ := (maximalOrder_spec large).1
  rw [hd,Nat.mul_comm k d,Nat.pow_mul] at pow
  have same := congrArg (fun x => floorRoot x k) pow
  simp only [floorRoot_pow _ hk] at same
  have le := (maximalOrder_spec hn).2 d dp ⟨t,same⟩
  exact Nat.le_antisymm (by rw [hd]; exact Nat.mul_le_mul_left k le) lower

theorem primitive_iff (hn : 1 < n) :
    maximalOrder n = 1 ↔ ∀ p, prime p = true → exactRoot n p = none := by
  constructor
  · intro order p hp
    have lo := ((prime_iff p).mp hp).1
    apply (exactRoot_none n (by omega : 0 < p)).mpr
    intro ex
    have le := (maximalOrder_spec hn).2 p (by omega) ex
    omega
  · intro none
    have pos := maximalOrder_pos hn
    by_cases one : maximalOrder n = 1
    · exact one
    · obtain ⟨p,hp,dv⟩ := prime_divisor (by omega : 2 ≤ maximalOrder n)
      have lo := ((prime_iff p).mp hp).1
      have pp : 0 < p := by omega
      exact False.elim ((exactRoot_none n pp).mp (none p hp) ((order_iff n pp).mp dv))

def primitiveCheck (n : Nat) : Bool :=
  (List.range (n.log2+1)).all (fun p => !fastPrime p || (exactRoot n p).isNone)

theorem primitiveCheck_correct (hn : 1 < n) :
    primitiveCheck n = true ↔ maximalOrder n = 1 := by
  rw [primitive_iff hn]
  simp only [primitiveCheck,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    Bool.not_eq_true',fast_correct,Option.isNone_iff_eq_none]
  constructor
  · intro pass p hp
    by_cases small : p < n.log2+1
    · exact (pass p small).resolve_left (by simp [hp])
    · have lo := ((prime_iff p).mp hp).1
      apply (exactRoot_none n (by omega : 0 < p)).mpr
      rintro ⟨r,eq⟩
      have le := order_bound hn eq
      omega
  · intro all p _
    cases h : prime p with
    | false => exact Or.inl rfl
    | true => exact Or.inr (all p h)

def prefixCost (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => prefixCost n j + rootBits n (j+1)

def scanCost (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => rootBits n (j+1) +
      (if (shortExact n (j+1)).isSome then 0 else scanCost n j)

def attempts (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 1 + (if (shortExact n (j+1)).isSome then 0 else attempts n j)

theorem scan_accounting {limit r : Nat} (h : scanRoots n limit = some (r,k)) :
    scanCost n limit + prefixCost n (k-1) = prefixCost n limit ∧
    attempts n limit + k = limit+1 := by
  induction limit with
  | zero => contradiction
  | succ j ih =>
    rw [scanRoots] at h
    rw [scanCost,attempts,prefixCost]
    cases eq : shortExact n (j+1) with
    | none =>
      rw [eq] at h
      obtain ⟨cost,num⟩ := ih h
      simp only [Option.isSome_none,Bool.false_eq_true,if_false]
      omega
    | some x =>
      simp only [eq,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [Nat.add_comm]

theorem total_accounting (hn : 1 < n) :
    scanCost n n.log2 = prefixCost n n.log2 - prefixCost n (maximalOrder n-1) ∧
    attempts n n.log2 = n.log2 + 1 - maximalOrder n := by
  obtain ⟨r,eq⟩ := (maximalOrder_spec hn).1
  have h := (decomposition_spec hn).mpr ⟨rfl,eq⟩
  obtain ⟨cost,num⟩ := scan_accounting h
  omega

theorem prefix_mono (n : Nat) {a b : Nat} (le : a ≤ b) :
    prefixCost n a ≤ prefixCost n b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ j ih =>
    by_cases h : a = j+1
    · exact Nat.le_of_eq (congrArg (prefixCost n) h)
    · have step := ih (by omega)
      rw [prefixCost]
      omega

theorem cost_block (n a m : Nat) (pos : 0 < a) :
    prefixCost n (a+m) ≤ prefixCost n a + m * (n.log2/a+1) := by
  induction m with
  | zero => simp
  | succ j ih =>
    have le := Nat.div_le_div_left (a := n.log2) (by omega : a ≤ a+j+1) pos
    rw [← Nat.add_assoc,prefixCost,Nat.succ_mul]
    unfold rootBits
    omega

theorem cost_double (n a : Nat) (pos : 0 < a) :
    prefixCost n (a+a) ≤ prefixCost n a + n.log2 + a := by
  have h := cost_block n a a pos
  rw [Nat.mul_add,Nat.mul_one] at h
  have le := Nat.mul_div_le n.log2 a
  omega

theorem dyadic_prefix (n b : Nat) :
    prefixCost n (2^b) ≤ (b+1)*n.log2 + 2^b := by
  induction b with
  | zero => simp [prefixCost,rootBits]
  | succ j ih =>
    have step := cost_double n (2^j) (Nat.pow_pos (by decide))
    rw [Nat.pow_succ,Nat.mul_two,Nat.succ_mul (j+1)]
    omega

theorem full_scan_bound (n : Nat) :
    prefixCost n n.log2 ≤ (n.log2.log2 + 4) * n.log2 := by
  by_cases zero : n.log2 = 0
  · simp [zero,prefixCost]
  have low := Nat.log2_self_le zero
  have high := Nat.lt_log2_self (n := n.log2)
  have bound := Nat.le_trans (prefix_mono n (Nat.le_of_lt high))
    (dyadic_prefix n (n.log2.log2+1))
  rw [Nat.pow_succ] at bound
  rw [Nat.add_mul,Nat.add_mul] at bound
  rw [Nat.add_mul]
  omega

theorem actual_scan_bound (hn : 1 < n) :
    scanCost n n.log2 ≤ (n.log2.log2 + 4) * n.log2 := by
  rw [(total_accounting hn).1]
  exact Nat.le_trans (Nat.sub_le _ _) (full_scan_bound n)

inductive ScanTrace (n : Nat) : Nat → Option (Nat × Nat) → Nat → Prop where
  | empty : ScanTrace n 0 none 0
  | hit {j r steps}
      (t : Trace n (j+1) 0 (2 ^ rootBits n (j+1)) r steps)
      (exactPower : r^(j+1) = n) : ScanTrace n (j+1) (some (r,j+1)) (steps+1)
  | miss {j r steps result rest}
      (t : Trace n (j+1) 0 (2 ^ rootBits n (j+1)) r steps)
      (notPower : r^(j+1) ≠ n) (tail : ScanTrace n j result rest) :
      ScanTrace n (j+1) result (steps+1+rest)

theorem scan_trace (n limit : Nat) :
    ScanTrace n limit (scanRoots n limit) (scanCost n limit + attempts n limit) := by
  induction limit with
  | zero => exact ScanTrace.empty
  | succ j ih =>
    have t := short_cost n (by omega : 0 < j+1)
    rw [scanRoots,scanCost,attempts,shortExact_correct n (by omega : 0 < j+1)]
    by_cases hit : (floorRoot n (j+1))^(j+1) = n
    · have eq := (exactRoot_some n _ (by omega : 0 < j+1)).mpr hit
      simp only [eq,Option.isSome_some,if_true,Nat.add_zero]
      exact ScanTrace.hit t hit
    · have eq : exactRoot n (j+1) = none := by simp [exactRoot,hit]
      simp only [eq,Option.isSome_none,Bool.false_eq_true,if_false]
      rw [show rootBits n (j+1) + scanCost n j + (1 + attempts n j) =
        rootBits n (j+1) + 1 + (scanCost n j + attempts n j) by omega]
      exact ScanTrace.miss t hit ih

theorem trace_agrees {limit cost : Nat} {result : Option (Nat × Nat)}
    (run : ScanTrace n limit result cost) :
    result = scanRoots n limit ∧ cost = scanCost n limit + attempts n limit := by
  induction run with
  | empty => exact ⟨rfl,rfl⟩
  | @hit j r steps t power =>
    have count := dyadic_steps t (b := rootBits n (j+1)) (by simp)
    have root : shortRoot n (j+1) = r := trace_result t
    have eq : shortExact n (j+1) = some r := by simp [shortExact,root,power]
    simp [scanRoots,scanCost,attempts,eq,count]
  | @miss j r steps result rest t bad _ ih =>
    have count := dyadic_steps t (b := rootBits n (j+1)) (by simp)
    have root : shortRoot n (j+1) = r := trace_result t
    have eq : shortExact n (j+1) = none := by simp [shortExact,root,bad]
    simp only [scanRoots,scanCost,attempts,eq,Option.isSome_none,Bool.false_eq_true,if_false]
    exact ⟨ih.1,by omega⟩

theorem total_comparisons (hn : 1 < n) {result : Option (Nat × Nat)} {cost : Nat}
    (run : ScanTrace n n.log2 result cost) :
    result = decompose n ∧ cost ≤ (n.log2.log2 + 5) * n.log2 := by
  obtain ⟨output,eq⟩ := trace_agrees run
  have bound := actual_scan_bound hn
  have num := (total_accounting hn).2
  have pos := maximalOrder_pos hn
  rw [Nat.add_mul] at bound
  rw [Nat.add_mul]
  exact ⟨output,by omega⟩

theorem primitive_cost (hn : 1 < n) (primitive : maximalOrder n = 1) :
    scanCost n n.log2 + attempts n n.log2 = prefixCost n n.log2 + n.log2 := by
  obtain ⟨cost,num⟩ := total_accounting hn
  simp [cost,num,primitive,prefixCost]

def primeStep (n : Nat) : Option Nat :=
  (List.range (n.log2+1)).find? (fun p => fastPrime p && (shortExact n p).isSome)

theorem step_some {p : Nat} (h : primeStep n = some p) :
    prime p = true ∧ (shortRoot n p)^p = n := by
  have pass := List.find?_some h
  rw [Bool.and_eq_true,fast_correct] at pass
  refine ⟨pass.1,?_⟩
  have hit := pass.2
  unfold shortExact at hit
  dsimp only at hit
  split at hit
  · assumption
  · contradiction

theorem step_none (hn : 1 < n) :
    primeStep n = none ↔ maximalOrder n = 1 := by
  rw [← primitiveCheck_correct hn,primeStep,List.find?_eq_none,
    primitiveCheck,List.all_eq_true]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  by_cases hp : fastPrime p = true
  · have lo := ((prime_iff p).mp ((fast_correct p).symm.trans hp)).1
    rw [shortExact_correct n (by omega : 0 < p),hp]
    cases exactRoot n p <;> simp
  · simp [hp]

theorem step_decreases {p : Nat} (hn : 1 < n) (h : primeStep n = some p) :
    1 < shortRoot n p ∧ shortRoot n p < n := by
  obtain ⟨hp,eq⟩ := step_some h
  have lo := ((prime_iff p).mp hp).1
  have base := base_gt_one hn eq
  have lt := Nat.pow_lt_pow_of_lt base (by omega : 1 < p)
  rw [Nat.pow_one,eq] at lt
  exact ⟨base,lt⟩

def extractChain (n : Nat) : Nat × List Nat :=
  if _hn : 1 < n then
    match _h : primeStep n with
    | none => (n,[])
    | some p =>
      let tail := extractChain (shortRoot n p)
      (tail.1,p :: tail.2)
  else (n,[])
termination_by n
decreasing_by exact (step_decreases _hn _h).2

inductive Extraction : Nat → Nat → List Nat → Prop where
  | finish {r} (large : 1 < r) (done : maximalOrder r = 1) : Extraction r r []
  | take {x r p ps} (hp : prime p = true) (tail : Extraction x r ps) :
      Extraction (x^p) r (p :: ps)

theorem chain_valid (n : Nat) (hn : 1 < n) :
    Extraction n (extractChain n).1 (extractChain n).2 := by
  rw [extractChain,dif_pos hn]
  cases h : primeStep n with
  | none => exact Extraction.finish hn ((step_none hn).mp h)
  | some p =>
    obtain ⟨hp,eq⟩ := step_some h
    have tail := chain_valid (shortRoot n p) (step_decreases hn h).1
    have full := Extraction.take hp tail
    rw [eq] at full
    exact full
termination_by n
decreasing_by exact (step_decreases hn h).2

theorem extraction_spec {r : Nat} {ps : List Nat} (e : Extraction n r ps) :
    1 < n ∧ 1 < r ∧ maximalOrder r = 1 ∧ AllPrime ps ∧
    product ps = maximalOrder n ∧ r^(product ps) = n := by
  induction e with
  | finish large done => simp [large,done,AllPrime,product]
  | @take x r p ps hp tail ih =>
    obtain ⟨hx,hr,done,pr,ord,pow⟩ := ih
    have lo := ((prime_iff p).mp hp).1
    have lt := Nat.pow_lt_pow_of_lt hx (by omega : 1 < p)
    rw [Nat.pow_one] at lt
    refine ⟨by omega,hr,done,?_,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact hp
      · exact pr q mem
    · rw [product,ord,maximalOrder_pow hx (by omega)]
    · rw [product,Nat.mul_comm,Nat.pow_mul,pow]

theorem extraction_canonical {r : Nat} {ps : List Nat} (e : Extraction n r ps) :
    decompose n = some (r,product ps) ∧ ps.Perm (factors (maximalOrder n)) := by
  obtain ⟨hn,_,_,pr,ord,pow⟩ := extraction_spec e
  obtain ⟨eq,primes,_⟩ := factorization _ (maximalOrder_pos hn)
  exact ⟨(decomposition_spec hn).mpr ⟨ord,pow⟩,
    product_unique pr primes (ord.trans eq.symm)⟩

theorem path_independent {r s : Nat} {ps qs : List Nat}
    (a : Extraction n r ps) (b : Extraction n s qs) : r = s ∧ ps.Perm qs := by
  obtain ⟨ea,pa⟩ := extraction_canonical a
  obtain ⟨eb,pb⟩ := extraction_canonical b
  have pair := Option.some.inj (ea.symm.trans eb)
  exact ⟨congrArg Prod.fst pair,pa.trans pb.symm⟩

theorem chain_length {r : Nat} {ps : List Nat} (e : Extraction n r ps) :
    ps.length = (factors (maximalOrder n)).length :=
  (extraction_canonical e).2.length_eq

theorem product_lower {ps : List Nat} (pr : AllPrime ps) : 2^ps.length ≤ product ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have lo := ((prime_iff p).mp (pr p List.mem_cons_self)).1
    have le := ih (fun q hq => pr q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,product]
    exact Nat.mul_le_mul lo le

theorem successful_steps {r : Nat} {ps : List Nat} (e : Extraction n r ps) :
    ps.length ≤ n.log2.log2 := by
  obtain ⟨hn,_,_,pr,ord,_⟩ := extraction_spec e
  have bound := maximalOrder_bound hn
  have pos := maximalOrder_pos hn
  apply (Nat.le_log2 (by omega : n.log2 ≠ 0)).mpr
  rw [← ord] at bound
  exact Nat.le_trans (product_lower pr) bound

def primeDecompose (n : Nat) : Option (Nat × Nat) :=
  if 1 < n then
    let chain := extractChain n
    some (chain.1,product chain.2)
  else none

theorem primeDecompose_correct (n : Nat) : primeDecompose n = decompose n := by
  unfold primeDecompose
  split
  next hn => exact (extraction_canonical (chain_valid n hn)).1.symm
  next hn => exact ((decomposition_none n).mpr (by omega)).symm

theorem build_extraction {r : Nat} (hr : 1 < r) (done : maximalOrder r = 1)
    {ps : List Nat} (pr : AllPrime ps) : Extraction (r^(product ps)) r ps := by
  induction ps with
  | nil =>
    rw [product,Nat.pow_one]
    exact Extraction.finish hr done
  | cons p ps ih =>
    rw [product,Nat.mul_comm,Nat.pow_mul]
    exact Extraction.take (pr p List.mem_cons_self)
      (ih (fun q hq => pr q (List.mem_cons_of_mem _ hq)))

theorem reorder_extraction {r : Nat} {ps qs : List Nat}
    (e : Extraction n r ps) (perm : ps.Perm qs) : Extraction n r qs := by
  obtain ⟨_,hr,done,pr,_,pow⟩ := extraction_spec e
  have valid : AllPrime qs := fun q hq => pr q (perm.mem_iff.mpr hq)
  have built := build_extraction hr done valid
  rw [← product_perm perm,pow] at built
  exact built

theorem all_paths (hn : 1 < n) (r : Nat) (ps : List Nat) :
    Extraction n r ps ↔ r = (extractChain n).1 ∧ ps.Perm (factors (maximalOrder n)) := by
  have e := chain_valid n hn
  constructor
  · intro path
    exact ⟨(path_independent path e).1,(extraction_canonical path).2⟩
  · rintro ⟨rfl,perm⟩
    exact reorder_extraction e ((extraction_canonical e).2.trans perm.symm)

theorem failure_persists {r p : Nat} (hp : 0 < p) (eq : r^k = n)
    (miss : exactRoot n p = none) : exactRoot r p = none := by
  apply (exactRoot_none r hp).mpr
  rintro ⟨x,hx⟩
  apply (exactRoot_none n hp).mp miss
  exact ⟨x^k,by rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul,hx,eq]⟩

def ExcludedBelow (n d : Nat) : Prop :=
  ∀ p, prime p = true → p < d → exactRoot n p = none

theorem excluded_start (n : Nat) : ExcludedBelow n 2 := by
  intro p hp small
  have := ((prime_iff p).mp hp).1
  omega

theorem excluded_transfer {r d : Nat} (eq : r^k = n) (old : ExcludedBelow n d) :
    ExcludedBelow r d := by
  intro p hp lt
  have lo := ((prime_iff p).mp hp).1
  exact failure_persists (by omega) eq (old p hp lt)

def probe (n d : Nat) : Bool := fastPrime d && (shortExact n d).isSome

theorem excluded_advance {d : Nat} (old : ExcludedBelow n d) (miss : probe n d = false) :
    ExcludedBelow n (d+1) := by
  intro p hp lt
  by_cases eq : p = d
  · subst d
    have lo := ((prime_iff p).mp hp).1
    rw [probe,fast_correct,hp,shortExact_correct n (by omega : 0 < p)] at miss
    cases h : exactRoot n p <;> simp [h] at *
  · exact old p hp (by omega)

theorem excluded_finish {d : Nat} (hn : 1 < n) (old : ExcludedBelow n d)
    (done : n.log2 < d) : maximalOrder n = 1 := by
  apply (primitive_iff hn).mpr
  intro p hp
  by_cases lt : p < d
  · exact old p hp lt
  have lo := ((prime_iff p).mp hp).1
  apply (exactRoot_none n (by omega : 0 < p)).mpr
  rintro ⟨r,eq⟩
  have bound := order_bound hn eq
  omega

theorem probe_hit {d : Nat} (hn : 1 < n) (pass : probe n d = true) :
    prime d = true ∧ (shortRoot n d)^d = n ∧ 1 < shortRoot n d ∧ shortRoot n d < n := by
  rw [probe,Bool.and_eq_true,fast_correct] at pass
  have eq : (shortRoot n d)^d = n := by
    have hit := pass.2
    unfold shortExact at hit
    dsimp only at hit
    split at hit
    · assumption
    · contradiction
  have base := base_gt_one hn eq
  have lo := ((prime_iff d).mp pass.1).1
  have lt := Nat.pow_lt_pow_of_lt base (by omega : 1 < d)
  rw [Nat.pow_one,eq] at lt
  exact ⟨pass.1,eq,base,lt⟩

def forward (n d : Nat) : Nat × List Nat :=
  if _room : 1 < n ∧ d ≤ n.log2 then
    if _pass : probe n d then
      let tail := forward (shortRoot n d) d
      (tail.1,d :: tail.2)
    else forward n (d+1)
  else (n,[])
termination_by (n,n.log2+1-d)
decreasing_by
  · exact Prod.Lex.left _ _ (probe_hit _room.1 _pass).2.2.2
  · exact Prod.Lex.right _ (by omega)

theorem forward_valid (n d : Nat) (hn : 1 < n) (old : ExcludedBelow n d) :
    Extraction n (forward n d).1 (forward n d).2 ∧
    (forward n d).2.Pairwise (· ≤ ·) ∧ ∀ p ∈ (forward n d).2, d ≤ p := by
  rw [forward]
  by_cases room : d ≤ n.log2
  · rw [dif_pos ⟨hn,room⟩]
    cases pass : probe n d with
    | true =>
      obtain ⟨hp,eq,large,lt⟩ := probe_hit hn pass
      obtain ⟨valid,order,bound⟩ := forward_valid (shortRoot n d) d large
        (excluded_transfer eq old)
      have full := Extraction.take hp valid
      rw [eq] at full
      simp only [dite_true,List.pairwise_cons,List.forall_mem_cons]
      exact ⟨full,⟨bound,order⟩,Nat.le_refl _,bound⟩
    | false =>
      obtain ⟨valid,order,bound⟩ := forward_valid n (d+1) hn (excluded_advance old pass)
      simp only [Bool.false_eq_true,dif_neg (by decide : ¬ false = true)]
      exact ⟨valid,order,fun p mem => Nat.le_trans (by omega : d ≤ d+1) (bound p mem)⟩
  · rw [dif_neg (by omega)]
    exact ⟨Extraction.finish hn (excluded_finish hn old (by omega)),by simp,by simp⟩
termination_by (n,n.log2+1-d)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem forward_canonical (hn : 1 < n) :
    (forward n 2).1 = (extractChain n).1 ∧
    (forward n 2).2 = factors (maximalOrder n) := by
  obtain ⟨path,sorted,_⟩ := forward_valid n 2 hn (excluded_start n)
  obtain ⟨base,perm⟩ := (all_paths hn _ _).mp path
  have order := (factorization _ (maximalOrder_pos hn)).2.2
  exact ⟨base,ordered_perm perm sorted order⟩

def forwardDecompose (n : Nat) : Option (Nat × Nat) :=
  if 1 < n then
    let chain := forward n 2
    some (chain.1,product chain.2)
  else none

theorem forward_correct (n : Nat) : forwardDecompose n = decompose n := by
  unfold forwardDecompose
  split
  next hn => exact (extraction_canonical (forward_valid n 2 hn (excluded_start n)).1).1.symm
  next hn => exact ((decomposition_none n).mpr (by omega)).symm

inductive ForwardRun : Nat → Nat → Nat → List Nat → Nat → Prop where
  | stop {x d} (done : x.log2 < d) : ForwardRun x d x [] 0
  | advance {x d r ps count} (room : d ≤ x.log2) (miss : probe x d = false)
      (tail : ForwardRun x (d+1) r ps count) : ForwardRun x d r ps (count+1)
  | extract {x d r ps count} (room : d ≤ x.log2) (pass : probe x d = true)
      (tail : ForwardRun (shortRoot x d) d r ps count) :
      ForwardRun x d r (d :: ps) (count+1)

theorem forward_run (n d : Nat) (hn : 1 < n) :
    ∃ count, ForwardRun n d (forward n d).1 (forward n d).2 count := by
  rw [forward]
  by_cases room : d ≤ n.log2
  · rw [dif_pos ⟨hn,room⟩]
    cases pass : probe n d with
    | false =>
      obtain ⟨count,run⟩ := forward_run n (d+1) hn
      simp only [Bool.false_eq_true,dif_neg (by decide : ¬ false = true)]
      exact ⟨count+1,ForwardRun.advance room pass run⟩
    | true =>
      have hit := probe_hit hn pass
      obtain ⟨count,run⟩ := forward_run (shortRoot n d) d hit.2.2.1
      simp only [dite_true]
      exact ⟨count+1,ForwardRun.extract room pass run⟩
  · rw [dif_neg (by omega)]
    exact ⟨0,ForwardRun.stop (by omega)⟩
termination_by (n,n.log2+1-d)
decreasing_by
  all_goals first | exact Prod.Lex.right _ (by omega) |
    exact Prod.Lex.left _ _ (probe_hit hn pass).2.2.2

theorem forward_budget {d r count : Nat} {ps : List Nat} (hn : 1 < n)
    (run : ForwardRun n d r ps count) :
    count ≤ n.log2+1-d + ps.length := by
  induction run with
  | stop => omega
  | advance room _ _ ih =>
    have bound := ih hn
    omega
  | @extract x j y qs c room pass tail ih =>
    obtain ⟨_,_,large,lt⟩ := probe_hit hn pass
    have le : (shortRoot x j).log2 ≤ x.log2 := by
      apply (Nat.le_log2 (by omega : x ≠ 0)).mpr
      exact Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.le_of_lt lt)
    have bound := ih large
    rw [List.length_cons]
    omega

theorem forward_limit (hn : 1 < n) :
    ∃ count, ForwardRun n 2 (forward n 2).1 (forward n 2).2 count ∧
      count ≤ (n.log2-1) + n.log2.log2 := by
  obtain ⟨count,run⟩ := forward_run n 2 hn
  have bound := forward_budget hn run
  have steps := successful_steps (forward_valid n 2 hn (excluded_start n)).1
  exact ⟨count,run,by omega⟩

def terminalIndex (r : Nat) (ps : List Nat) : Nat :=
  max (r.log2 + 1) (Discovery.best ps)

theorem terminal_lower {d r count : Nat} {ps : List Nat}
    (run : ForwardRun n d r ps count) :
    min d (n.log2+1) ≤ terminalIndex r ps := by
  induction run with
  | stop =>
    unfold terminalIndex
    omega
  | advance room _ _ ih => omega
  | extract =>
    unfold terminalIndex
    rw [Discovery.best]
    omega

theorem exact_probe_count {d r count : Nat} {ps : List Nat}
    (run : ForwardRun n d r ps count) :
    count = ps.length + (terminalIndex r ps - d) := by
  induction run with
  | stop done =>
    simp only [terminalIndex,Discovery.best,List.length_nil]
    omega
  | advance room _ tail ih =>
    have lower := terminal_lower tail
    omega
  | extract room _ tail ih =>
    rw [List.length_cons]
    unfold terminalIndex at *
    rw [Discovery.best]
    omega

theorem log_drop {d : Nat} (hn : 1 < n) (pass : probe n d = true) :
    (shortRoot n d).log2 < n.log2 := by
  obtain ⟨hp,eq,large,_⟩ := probe_hit hn pass
  have two := ((prime_iff d).mp hp).1
  let r := shortRoot n d
  have lo : 2 ≤ r := large
  have upper : 2 * r ≤ n := by
    calc
      2 * r ≤ r * r := Nat.mul_le_mul_right r lo
      _ = r^2 := (Nat.pow_two r).symm
      _ ≤ r^d := Nat.pow_le_pow_right (by omega) two
      _ = n := eq
  apply (Nat.le_log2 (by omega : n ≠ 0)).mpr
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega : r ≠ 0))) upper

theorem forward_linear {d r count : Nat} {ps : List Nat} (hn : 1 < n)
    (run : ForwardRun n d r ps count) : count ≤ n.log2 + 1 - d := by
  induction run with
  | stop => omega
  | advance room _ _ ih =>
    have bound := ih hn
    omega
  | extract room pass _ ih =>
    have drop := log_drop hn pass
    have bound := ih (probe_hit hn pass).2.2.1
    omega

theorem forward_exact (hn : 1 < n) :
    let r := (forward n 2).1
    let ps := factors (maximalOrder n)
    ForwardRun n 2 r ps (ps.length + (terminalIndex r ps - 2)) ∧
      ps.length + (terminalIndex r ps - 2) ≤ n.log2-1 := by
  obtain ⟨count,run⟩ := forward_run n 2 hn
  have bound := forward_linear hn run
  have eq := exact_probe_count run
  rw [eq,(forward_canonical hn).2] at run bound
  exact ⟨run,by omega⟩

theorem primitive_probes (hn : 1 < n) (primitive : maximalOrder n = 1) :
    ForwardRun n 2 n [] (n.log2-1) := by
  have init := forward_valid n 2 hn (excluded_start n)
  have shape := (forward_canonical hn).2
  rw [primitive,show factors 1 = [] by rw [factors]; simp] at shape
  have pow := (extraction_spec init.1).2.2.2.2.2
  rw [shape,product,Nat.pow_one] at pow
  obtain ⟨count,run⟩ := forward_run n 2 hn
  rw [shape,pow] at run
  have eq := exact_probe_count run
  simp only [List.length_nil,terminalIndex,Discovery.best] at eq
  rw [show n.log2-1 = count by omega]
  exact run

theorem single_exponent_primitive {p : Nat} (hn : 1 < n) (hp : prime p = true)
    (once : multiplicity p n = 1) : maximalOrder n = 1 := by
  have pos := maximalOrder_pos hn
  have all := (perfect_power_iff n pos).mp (maximalOrder_spec hn).1
  have dv := all p hp
  rw [once] at dv
  have le := Nat.le_of_dvd (by decide : 0 < 1) dv
  omega

theorem sharp_family (j : Nat) :
    (2^(j+2)+2 : Nat).log2 = j+2 ∧ maximalOrder (2^(j+2)+2) = 1 := by
  have pow : (2 : Nat)^(j+2) = 4*2^j := by
    rw [Nat.pow_add,Nat.mul_comm]
  have pos := Nat.pow_pos (by decide : 0 < 2) (n := j)
  have large : 1 < (2 : Nat)^(j+2)+2 := by omega
  constructor
  · have nz : (2 : Nat)^(j+2)+2 ≠ 0 := by omega
    have low := (Nat.le_log2 nz).mpr (by omega : (2 : Nat)^(j+2) ≤ 2^(j+2)+2)
    have high : (2^(j+2)+2 : Nat).log2 < j+2+1 := by
      apply (Nat.log2_lt nz).mpr
      rw [Nat.pow_succ]
      omega
    omega
  · have hp : prime 2 = true := by decide
    have hn : 0 < (2 : Nat)^(j+2)+2 := by omega
    apply single_exponent_primitive large hp
    have low := (prime_dvd_iff hp hn).mp (by omega)
    have high : ¬ 2 ≤ multiplicity 2 (2^(j+2)+2) := by
      intro h
      have dv := (power_dvd_iff hp hn 2).mpr h
      change 4 ∣ 2^(j+2)+2 at dv
      omega
    omega

theorem sharp_forward_bound (L : Nat) (pos : 0 < L) :
    ∃ x : Nat, 1 < x ∧ x.log2 = L ∧ ForwardRun x 2 x [] (L-1) := by
  cases L with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have bits : (2 : Nat).log2 = 1 := by
        have lo := (Nat.le_log2 (by decide : (2 : Nat) ≠ 0)).mpr
          (by decide : (2 : Nat)^1 ≤ 2)
        have hi := (Nat.log2_lt (by decide : (2 : Nat) ≠ 0)).mpr
          (by decide : (2 : Nat) < 2^2)
        omega
      exact ⟨2,by decide,bits,ForwardRun.stop (by omega)⟩
    | succ j =>
      obtain ⟨bits,primitive⟩ := sharp_family j
      have large : 1 < (2 : Nat)^(j+2)+2 := by exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 1) (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left _ _))
      have run := primitive_probes large primitive
      rw [bits] at run
      exact ⟨_,large,bits,run⟩

def prefixWeight (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => prefixWeight w d + w d

def hitsWeight (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => w p + hitsWeight w ps

def probeWeight (w : Nat → Nat) (n d : Nat) : Nat :=
  if _room : 1 < n ∧ d ≤ n.log2 then
    w d + if _pass : probe n d then probeWeight w (shortRoot n d) d
          else probeWeight w n (d+1)
  else 0
termination_by (n,n.log2+1-d)
decreasing_by
  · exact Prod.Lex.left _ _ (probe_hit _room.1 _pass).2.2.2
  · exact Prod.Lex.right _ (by omega)

theorem weight_identity {d r count : Nat} {ps : List Nat} (hn : 1 < n)
    (run : ForwardRun n d r ps count) (w : Nat → Nat) :
    probeWeight w n d + prefixWeight w d =
      hitsWeight w ps + prefixWeight w (max d (terminalIndex r ps)) := by
  induction run with
  | stop done =>
    rw [probeWeight,dif_neg (by omega),hitsWeight]
    unfold terminalIndex
    rw [Discovery.best,Nat.max_eq_left (by omega)]
  | @advance x j r ps count room miss tail ih =>
    have lower := terminal_lower tail
    have le : j+1 ≤ terminalIndex r ps := by omega
    have rest := ih hn
    rw [Nat.max_eq_right le,prefixWeight] at rest
    rw [probeWeight,dif_pos ⟨hn,room⟩,dif_neg (by simp [miss]),
        Nat.max_eq_right (by omega : j ≤ terminalIndex r ps)]
    omega
  | @extract x j r ps count room pass tail ih =>
    have rest := ih (probe_hit hn pass).2.2.1
    have eq : max j (terminalIndex r (j :: ps)) = max j (terminalIndex r ps) := by
      unfold terminalIndex
      rw [Discovery.best]
      omega
    rw [probeWeight,dif_pos ⟨hn,room⟩,dif_pos pass,hitsWeight,eq]
    omega

def primeWeight (p : Nat) := (prime p).toNat

def primeBelow (b : Nat) := ((List.range b).filter prime).length

theorem prefix_primes (b : Nat) : prefixWeight primeWeight b = primeBelow b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [prefixWeight,ih]
    unfold primeBelow primeWeight
    rw [List.range_succ,List.filter_append,List.length_append]
    cases h : prime k <;> simp [h]

theorem hits_prime {ps : List Nat} (pr : AllPrime ps) :
    hitsWeight primeWeight ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := pr p List.mem_cons_self
    have rest := ih (fun q hq => pr q (List.mem_cons_of_mem _ hq))
    rw [hitsWeight,rest,List.length_cons,primeWeight,hp]
    exact Nat.add_comm 1 ps.length

theorem weight_one {d r count : Nat} {ps : List Nat} (hn : 1 < n)
    (run : ForwardRun n d r ps count) :
    probeWeight (fun _ => 1) n d = count := by
  induction run with
  | stop done => rw [probeWeight,dif_neg (by omega)]
  | advance room miss _ ih =>
    rw [probeWeight,dif_pos ⟨hn,room⟩,dif_neg (by simp [miss]),ih hn,Nat.add_comm]
  | extract room pass _ ih =>
    rw [probeWeight,dif_pos ⟨hn,room⟩,dif_pos pass,ih (probe_hit hn pass).2.2.1,Nat.add_comm]

theorem root_test_count (hn : 1 < n) :
    let r := (forward n 2).1
    let ps := (forward n 2).2
    probeWeight primeWeight n 2 = ps.length + primeBelow (terminalIndex r ps) := by
  obtain ⟨count,run⟩ := forward_run n 2 hn
  have spec := extraction_spec (forward_valid n 2 hn (excluded_start n)).1
  have large := spec.2.1
  have bits := (Nat.le_log2 (by omega : (forward n 2).1 ≠ 0)).mpr
    (by simpa using large : 2^1 ≤ (forward n 2).1)
  have lower : 2 ≤ terminalIndex (forward n 2).1 (forward n 2).2 := by
    unfold terminalIndex
    omega
  have eq := weight_identity hn run primeWeight
  rw [hits_prime spec.2.2.2.1,Nat.max_eq_right lower,prefix_primes,prefix_primes,
      show primeBelow 2 = 0 by decide,Nat.add_zero] at eq
  exact eq

theorem tests_le_probes {d r count : Nat} {ps : List Nat} (hn : 1 < n)
    (run : ForwardRun n d r ps count) : probeWeight primeWeight n d ≤ count := by
  induction run with
  | stop done => rw [probeWeight,dif_neg (by omega)]; omega
  | @advance x j r ps count room miss tail ih =>
    rw [probeWeight,dif_pos ⟨hn,room⟩,dif_neg (by simp [miss]),primeWeight]
    have bound := ih hn
    cases prime j
    · change 0 + _ ≤ _
      omega
    · change 1 + _ ≤ _
      omega
  | extract room pass _ ih =>
    have hit := probe_hit hn pass
    rw [probeWeight,dif_pos ⟨hn,room⟩,dif_pos pass,primeWeight,hit.1]
    have bound := ih hit.2.2.1
    change 1 + _ ≤ _
    omega

theorem composite_count (hn : 1 < n) :
    let t := terminalIndex (forward n 2).1 (forward n 2).2
    probeWeight (fun _ => 1) n 2 - probeWeight primeWeight n 2 =
      t - 2 - primeBelow t := by
  obtain ⟨count,run⟩ := forward_run n 2 hn
  have roots := root_test_count hn
  dsimp only at roots ⊢
  rw [weight_one hn run,exact_probe_count run,roots]
  omega

theorem primitive_tests (hn : 1 < n) (primitive : maximalOrder n = 1) :
    probeWeight primeWeight n 2 = primeBelow (n.log2+1) := by
  have h := weight_identity hn (primitive_probes hn primitive) primeWeight
  have lo : 1 ≤ n.log2 :=
    (Nat.le_log2 (by omega : n ≠ 0)).mpr (by simpa using hn)
  have last : max 2 (terminalIndex n []) = n.log2+1 := by
    unfold terminalIndex
    rw [Discovery.best]
    omega
  rw [last,hitsWeight,prefix_primes,prefix_primes,show primeBelow 2 = 0 by decide,
      Nat.add_zero,Nat.zero_add] at h
  exact h

def primeSchedule (start len : Nat) : List Nat :=
  (List.range' start len).filter fastPrime

theorem schedule_succ (d len : Nat) :
    primeSchedule d (len+1) =
      if fastPrime d then d :: primeSchedule (d+1) len else primeSchedule (d+1) len := by
  simp only [primeSchedule,List.range'_succ,List.filter_cons,Nat.add_comm d 1]

theorem schedule_primes (d len : Nat) : AllPrime (primeSchedule d len) := by
  intro p hp
  exact (fast_correct p).symm.trans (List.mem_filter.mp hp).2

theorem schedule_lower {d len p : Nat} (mem : p ∈ primeSchedule d len) : d ≤ p := by
  induction len generalizing d with
  | zero => simp [primeSchedule] at mem
  | succ j ih =>
    rw [schedule_succ] at mem
    split at mem
    · rcases List.mem_cons.mp mem with eq | tail
      · omega
      · have := ih tail
        omega
    · have := ih mem
      omega

def scheduled : Nat → Nat → List Nat → Nat × List Nat
  | 0, x, _ => (x,[])
  | _+1, x, [] => (x,[])
  | fuel+1, x, p :: ps =>
    if 1 < x ∧ p ≤ x.log2 then
      match shortExact x p with
      | none => scheduled fuel x ps
      | some r =>
        let tail := scheduled fuel r (p :: ps)
        (tail.1,p :: tail.2)
    else (x,[])

theorem scheduled_stop (fuel n d len : Nat) (stop : ¬ (1 < n ∧ d ≤ n.log2)) :
    scheduled fuel n (primeSchedule d len) = (n,[]) := by
  cases fuel with
  | zero => rfl
  | succ f =>
    cases h : primeSchedule d len with
    | nil => rfl
    | cons p ps =>
      have le := schedule_lower (show p ∈ primeSchedule d len by rw [h]; simp)
      rw [scheduled,if_neg (by omega)]

theorem scheduled_agrees (n d len fuel : Nat)
    (wide : n.log2+1-d ≤ len) (enough : n.log2+1-d ≤ fuel) :
    scheduled fuel n (primeSchedule d len) = forward n d := by
  rw [forward]
  by_cases room : 1 < n ∧ d ≤ n.log2
  · rw [dif_pos room]
    cases len with
    | zero => omega
    | succ m =>
      rw [schedule_succ]
      cases hp : fastPrime d with
      | false =>
        have miss : probe n d = false := by simp [probe,hp]
        rw [dif_neg (by simp [miss]),if_neg (by decide : ¬ false = true)]
        exact scheduled_agrees n (d+1) m fuel (by omega) (by omega)
      | true =>
        cases fuel with
        | zero => omega
        | succ f =>
          rw [if_pos rfl,scheduled,if_pos room]
          cases h : shortExact n d with
          | none =>
            have miss : probe n d = false := by simp [probe,h]
            rw [dif_neg (by simp [miss])]
            exact scheduled_agrees n (d+1) m f (by omega) (by omega)
          | some r =>
            have pass : probe n d = true := by simp [probe,hp,h]
            have drop := log_drop room.1 pass
            have eq : shortRoot n d = r := by
              unfold shortExact at h
              dsimp only at h
              split at h
              · exact Option.some.inj h
              · contradiction
            rw [dif_pos pass]
            have ih := scheduled_agrees (shortRoot n d) d (m+1) f (by omega) (by omega)
            rw [schedule_succ,hp,if_pos rfl,eq] at ih
            simp only [eq,ih]
  · rw [dif_neg room]
    exact scheduled_stop fuel n d len room
termination_by len + fuel
decreasing_by all_goals omega

def planSize (upper : Nat) : Nat := upper.log2 - 1

def applyPlan (ps : List Nat) (x : Nat) : Option (Nat × Nat) :=
  if 1 < x then
    let chain := scheduled (planSize x) x ps
    some (chain.1,product chain.2)
  else none

theorem plan_mono {x upper : Nat} (le : x ≤ upper) : planSize x ≤ planSize upper := by
  unfold planSize
  by_cases zero : x = 0
  · have := Nat.log2_le_self x
    omega
  · have bound := Nat.le_trans (Nat.log2_self_le zero) le
    have := (Nat.le_log2 (by omega : upper ≠ 0)).mpr bound
    omega

theorem applyPlan_correct {x upper : Nat} (le : x ≤ upper) :
    applyPlan (primeSchedule 2 (planSize upper)) x = decompose x := by
  have bound := plan_mono le
  have agree := scheduled_agrees x 2 (planSize upper) (planSize x)
    (by unfold planSize at *; omega) (by unfold planSize; omega)
  rw [← forward_correct]
  unfold applyPlan forwardDecompose
  rw [agree]

def batch (upper : Nat) (xs : List Nat) : List (Option (Nat × Nat)) :=
  let plan := primeSchedule 2 (planSize upper)
  xs.map (applyPlan plan)

theorem batch_correct (upper : Nat) (xs : List Nat) (bound : ∀ x ∈ xs, x ≤ upper) :
    batch upper xs = xs.map decompose := by
  unfold batch
  apply List.map_congr_left
  intro x mem
  exact applyPlan_correct (bound x mem)

def autoBatch (xs : List Nat) := batch (Discovery.best xs) xs

theorem autoBatch_correct (xs : List Nat) : autoBatch xs = xs.map decompose :=
  batch_correct _ xs (fun _ h => Discovery.dominates h)

theorem autoBatch_append (xs ys : List Nat) :
    autoBatch (xs ++ ys) = autoBatch xs ++ autoBatch ys := by
  rw [autoBatch_correct,autoBatch_correct,autoBatch_correct,List.map_append]

theorem insufficient_plan : batch 1 [4] ≠ autoBatch [4] := by
  have two : maximalOrder 2 = 1 := by
    have low := maximalOrder_pos (by decide : 1 < 2)
    have high := maximalOrder_bound (by decide : 1 < 2)
    have lt := (Nat.log2_lt (by decide : 2 ≠ 0)).mpr (by decide : 2 < 2^2)
    omega
  have order : maximalOrder 4 = 2 := by
    have h := maximalOrder_pow (by decide : 1 < 2) (by decide : 0 < 2)
    rw [two] at h
    exact h
  have full : decompose 4 = some (2,2) :=
    (decomposition_spec (by decide : 1 < 4)).mpr ⟨order.symm,by decide⟩
  have short : planSize 1 = 0 := by
    unfold planSize
    have := Nat.log2_le_self 1
    omega
  have empty : primeSchedule 2 (planSize 1) = [] := by rw [short]; rfl
  have stop : scheduled (planSize 4) 4 [] = (4,[]) := by cases planSize 4 <;> rfl
  rw [autoBatch_correct,List.map_cons,full]
  simp [batch,empty,applyPlan,stop,product]

end PerfectPowers

structure Candidates (upper : Nat) (xs : List Nat) : Prop where
  sorted : xs.Pairwise (· < ·)
  bounds : ∀ x ∈ xs, 2 ≤ x ∧ x ≤ upper
  closed : ∀ x ∈ xs, ∀ d, Factor x d → d ∈ xs

def survivors (p : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun x => decide (x % p ≠ 0))

theorem initial_candidates (len : Nat) :
    Candidates (len+1) (List.range' 2 len) := by
  refine ⟨List.pairwise_lt_range' 1,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hx
    omega
  · intro x hx d hd
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hx
    obtain ⟨lo,lt,_⟩ := hd
    exact List.mem_range'.mpr ⟨d-2,by omega,by omega⟩

namespace Candidates

variable {upper p : Nat} {xs : List Nat}

theorem head_prime (h : Candidates upper (p :: xs)) : prime p = true := by
  apply (prime_iff p).mpr
  refine ⟨(h.bounds p List.mem_cons_self).1,?_⟩
  rintro ⟨d,hd⟩
  have lt := hd.2.1
  rcases List.mem_cons.mp (h.closed p List.mem_cons_self d hd) with eq | mem
  · omega
  · have := (List.pairwise_cons.mp h.sorted).1 d mem
    omega

theorem prune (h : Candidates upper (p :: xs)) :
    Candidates upper (survivors p xs) := by
  refine ⟨List.Pairwise.filter _ (List.pairwise_cons.mp h.sorted).2,?_,?_⟩
  · intro x hx
    exact h.bounds x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
  · intro x hx d hd
    obtain ⟨mem,pass⟩ := List.mem_filter.mp hx
    have nonzero : x % p ≠ 0 := of_decide_eq_true pass
    have dx := Nat.dvd_of_mod_eq_zero hd.2.2
    have notDiv : ¬ p ∣ d := fun dv => nonzero (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv dx))
    have present := h.closed x (List.mem_cons_of_mem _ mem) d hd
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (fun eq => notDiv (Nat.dvd_of_mod_eq_zero eq))⟩
    exact (List.mem_cons.mp present).resolve_left (fun eq => notDiv (eq ▸ Nat.dvd_refl p))

theorem primes_survive (h : Candidates upper (p :: xs)) :
    (survivors p xs).filter prime = xs.filter prime := by
  rw [survivors,List.filter_filter]
  apply List.filter_congr
  intro x hx
  have lo := (h.bounds p List.mem_cons_self).1
  have lt := (List.pairwise_cons.mp h.sorted).1 x hx
  cases eq : prime x with
  | false => rfl
  | true => simp [noDivisor eq lo lt]

theorem square_stop (h : Candidates upper (p :: xs)) (cut : upper < p*p) :
    AllPrime (p :: xs) := by
  intro x hx
  obtain ⟨lo,hi⟩ := h.bounds x hx
  apply (prime_iff x).mpr
  refine ⟨lo,fun comp => ?_⟩
  obtain ⟨d,fac,sq⟩ := small_factor comp
  have le : p ≤ d := by
    rcases List.mem_cons.mp (h.closed x hx d fac) with eq | mem
    · omega
    · exact Nat.le_of_lt ((List.pairwise_cons.mp h.sorted).1 d mem)
  have := Nat.mul_le_mul le le
  omega

end Candidates

theorem survivors_shorter (p : Nat) (xs : List Nat) :
    (survivors p xs).length < (p :: xs).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

def sieve (upper : Nat) : List Nat → List Nat
  | [] => []
  | p :: xs =>
    if upper < p*p then p :: xs
    else p :: sieve upper (survivors p xs)
termination_by xs => xs.length
decreasing_by exact survivors_shorter _ _

theorem sieve_correct {upper : Nat} (xs : List Nat) (h : Candidates upper xs) :
    sieve upper xs = xs.filter prime := by
  cases xs with
  | nil => rw [sieve]; rfl
  | cons p xs =>
    rw [sieve]
    split
    next cut => exact (List.filter_eq_self.mpr (h.square_stop cut)).symm
    next =>
      rw [sieve_correct (survivors p xs) h.prune,h.primes_survive,
        List.filter_cons,if_pos h.head_prime]
termination_by xs.length
decreasing_by
  have le := survivors_shorter p xs
  subst_vars
  exact le

def sievedPlan (len : Nat) := sieve (len+1) (List.range' 2 len)

theorem sievedPlan_eq (len : Nat) : sievedPlan len = primeSchedule 2 len := by
  rw [sievedPlan,sieve_correct _ (initial_candidates len),primeSchedule]
  exact List.filter_congr (fun p _ => (fast_correct p).symm)

theorem sievedPlan_mem (len p : Nat) :
    p ∈ sievedPlan len ↔ prime p = true ∧ p ≤ len+1 := by
  rw [sievedPlan_eq,primeSchedule,List.mem_filter,fast_correct,List.mem_range']
  constructor
  · rintro ⟨⟨i,hi,eq⟩,hp⟩
    exact ⟨hp,by omega⟩
  · rintro ⟨hp,le⟩
    have lo := ((prime_iff p).mp hp).1
    exact ⟨⟨p-2,by omega,by omega⟩,hp⟩

theorem sievedPlan_sorted (len : Nat) : (sievedPlan len).Pairwise (· < ·) := by
  rw [sievedPlan_eq,primeSchedule]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 1)

def sieveBatch (xs : List Nat) :=
  let plan := sievedPlan (planSize (Discovery.best xs))
  xs.map (applyPlan plan)

theorem sieveBatch_eq (xs : List Nat) : sieveBatch xs = autoBatch xs := by
  unfold sieveBatch
  rw [sievedPlan_eq]
  rfl

theorem sieveBatch_correct (xs : List Nat) : sieveBatch xs = xs.map decompose :=
  (sieveBatch_eq xs).trans (autoBatch_correct xs)

def basePrimes (upper : Nat) : List Nat :=
  sievedPlan (shortRoot upper 2 - 1)

theorem basePrimes_mem (upper p : Nat) :
    p ∈ basePrimes upper ↔ prime p = true ∧ p*p ≤ upper := by
  rw [basePrimes,sievedPlan_mem,short_correct upper (by decide : 0 < 2),
    ← Nat.pow_two,← floorRoot_le_iff upper p (by decide : 0 < 2)]
  constructor
  · rintro ⟨hp,le⟩
    have := ((prime_iff p).mp hp).1
    exact ⟨hp,by omega⟩
  · rintro ⟨hp,le⟩
    exact ⟨hp,by omega⟩

theorem small_prime_factor {n : Nat} (lo : 2 ≤ n) (bad : prime n = false) :
    ∃ p, prime p = true ∧ p*p ≤ n ∧ n % p = 0 := by
  obtain ⟨d,hd,sq⟩ := small_factor ((composite_iff lo).mp bad)
  obtain ⟨p,hp,dv⟩ := prime_divisor hd.1
  have pos := hd.1
  have le := Nat.le_of_dvd (by omega : 0 < d) dv
  exact ⟨p,hp,Nat.le_trans (Nat.mul_le_mul le le) sq,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv (Nat.dvd_of_mod_eq_zero hd.2.2))⟩

def markBlock : List Nat → List Nat → List Nat
  | [], xs => xs
  | p :: ps, xs =>
    markBlock ps (xs.filter (fun x => decide (x < p*p ∨ x % p ≠ 0)))

def survivesBlock (ps : List Nat) (x : Nat) : Bool :=
  ps.all (fun p => decide (x < p*p ∨ x % p ≠ 0))

theorem markBlock_filter (ps xs : List Nat) :
    markBlock ps xs = xs.filter (survivesBlock ps) := by
  induction ps generalizing xs with
  | nil => exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons p ps ih =>
    rw [markBlock,ih,List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [survivesBlock,Bool.and_comm]

theorem survives_iff {upper x : Nat} (lo : 2 ≤ x) (hi : x ≤ upper) :
    survivesBlock (basePrimes upper) x = prime x := by
  apply Bool.eq_iff_iff.mpr
  rw [survivesBlock,List.all_eq_true]
  constructor
  · intro pass
    cases eq : prime x with
    | true => rfl
    | false =>
      obtain ⟨p,hp,sq,rem⟩ := small_prime_factor lo eq
      have mem := (basePrimes_mem upper p).mpr ⟨hp,by omega⟩
      have test := of_decide_eq_true (pass p mem)
      omega
  · intro hp p mem
    have primeP := ((basePrimes_mem upper p).mp mem).1
    have low := ((prime_iff p).mp primeP).1
    apply decide_eq_true
    by_cases small : x < p*p
    · exact Or.inl small
    · exact Or.inr (noDivisor hp low (square_below low (by omega)))

def segment (ps : List Nat) (start len : Nat) :=
  markBlock ps (List.range' start len)

theorem segment_correct {upper start len : Nat} (lo : 2 ≤ start)
    (hi : start+len ≤ upper+1) :
    segment (basePrimes upper) start len = primeSchedule start len := by
  rw [segment,markBlock_filter,primeSchedule]
  apply List.filter_congr
  intro x hx
  obtain ⟨i,lt,eq⟩ := List.mem_range'.mp hx
  rw [fast_correct]
  exact survives_iff (by omega) (by omega)

theorem split_segment (ps : List Nat) (start a b : Nat) :
    segment ps start (a+b) = segment ps start a ++ segment ps (start+a) b := by
  unfold segment
  rw [← List.range'_append,Nat.one_mul]
  simp only [markBlock_filter,List.filter_append]

def blocks (ps : List Nat) (start : Nat) : List Nat → List Nat
  | [] => []
  | len :: rest => segment ps start len ++ blocks ps (start+len) rest

theorem blocks_eq (ps : List Nat) (start : Nat) (sizes : List Nat) :
    blocks ps start sizes = segment ps start sizes.sum := by
  induction sizes generalizing start with
  | nil => simp [blocks,segment,markBlock_filter]
  | cons len rest ih =>
    rw [blocks,ih,List.sum_cons,split_segment]

def partitionPlan (sizes : List Nat) :=
  blocks (basePrimes (sizes.sum+1)) 2 sizes

theorem partitionPlan_eq (sizes : List Nat) :
    partitionPlan sizes = sievedPlan sizes.sum := by
  rw [partitionPlan,blocks_eq,sievedPlan_eq]
  exact segment_correct (by decide) (by omega)

theorem partitionPlan_nodup (sizes : List Nat) : (partitionPlan sizes).Nodup := by
  rw [partitionPlan_eq]
  exact (sievedPlan_sorted _).imp (fun h => Nat.ne_of_lt h)

theorem partition_invariant {xs ys : List Nat} (same : xs.sum = ys.sum) :
    partitionPlan xs = partitionPlan ys := by
  rw [partitionPlan_eq,partitionPlan_eq,same]

def chunkSizes (width len : Nat) : List Nat :=
  if _h : 0 < width ∧ width < len then
    width :: chunkSizes width (len-width)
  else [len]
termination_by len
decreasing_by omega

theorem chunk_sum (width len : Nat) : (chunkSizes width len).sum = len := by
  rw [chunkSizes]
  split
  next h =>
    rw [List.sum_cons,chunk_sum width (len-width)]
    omega
  next => simp
termination_by len
decreasing_by omega

theorem chunk_bound (width len : Nat) (pos : 0 < width) :
    ∀ x ∈ chunkSizes width len, x ≤ width := by
  rw [chunkSizes]
  split
  next h =>
    intro x hx
    rcases List.mem_cons.mp hx with eq | tail
    · omega
    · exact chunk_bound width (len-width) pos x tail
  next h =>
    intro x hx
    simp at hx
    omega
termination_by len
decreasing_by omega

def segmentedBatch (width : Nat) (xs : List Nat) :=
  let sizes := chunkSizes width (planSize (Discovery.best xs))
  xs.map (applyPlan (partitionPlan sizes))

theorem segmentedBatch_correct (width : Nat) (xs : List Nat) :
    segmentedBatch width xs = xs.map decompose := by
  unfold segmentedBatch
  dsimp only
  rw [partitionPlan_eq,chunk_sum]
  exact sieveBatch_correct xs

def selectBlock (ps : List Nat) (start : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | len :: rest, i =>
    let part := segment ps start len
    if i < part.length then part[i]?
    else selectBlock ps (start+len) rest (i-part.length)

theorem selectBlock_eq (ps : List Nat) (start : Nat) (sizes : List Nat) (i : Nat) :
    selectBlock ps start sizes i = (blocks ps start sizes)[i]? := by
  induction sizes generalizing start i with
  | nil => simp [selectBlock,blocks]
  | cons len rest ih =>
    rw [selectBlock,blocks]
    split
    next lt => exact (List.getElem?_append_left lt).symm
    next ge => rw [List.getElem?_append_right (by omega),ih]

def selectPrime (sizes : List Nat) (i : Nat) :=
  selectBlock (basePrimes (sizes.sum+1)) 2 sizes i

theorem selectPrime_eq (sizes : List Nat) (i : Nat) :
    selectPrime sizes i = (sievedPlan sizes.sum)[i]? := by
  rw [selectPrime,selectBlock_eq,← partitionPlan_eq]
  rfl

theorem primes_prefix (len : Nat) :
    sievedPlan len = (List.range (len+2)).filter prime := by
  rw [sievedPlan,sieve_correct _ (initial_candidates len),Nat.add_comm len,
      List.range_eq_range',← List.range'_append,List.filter_append]
  have empty : (List.range' 0 2).filter prime = [] := by decide
  rw [empty,List.nil_append]

theorem selectPrime_none (sizes : List Nat) (i : Nat) :
    selectPrime sizes i = none ↔ primeBelow (sizes.sum+2) ≤ i := by
  rw [selectPrime_eq,primes_prefix,List.getElem?_eq_none_iff]
  rfl

theorem primeBelow_mono {a b : Nat} (le : a ≤ b) : primeBelow a ≤ primeBelow b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold primeBelow
  rw [List.range_add,List.filter_append,List.length_append]
  omega

theorem primeBelow_succ (n : Nat) :
    primeBelow (n+1) = primeBelow n + (prime n).toNat := by
  rw [← prefix_primes,prefixWeight,prefix_primes]
  rfl

theorem primeBelow_strict {p q : Nat} (hp : prime p = true) (lt : p < q) :
    primeBelow p < primeBelow q := by
  have bound := primeBelow_mono (a := p+1) (b := q) lt
  rw [primeBelow_succ,hp] at bound
  exact bound

theorem prefix_rank (b i p : Nat) :
    ((List.range b).filter prime)[i]? = some p ↔
      prime p = true ∧ p < b ∧ primeBelow p = i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ,List.filter_append]
    by_cases small : i < primeBelow b
    · rw [List.getElem?_append_left small,ih]
      constructor
      · rintro ⟨hp,lt,rank⟩
        exact ⟨hp,by omega,rank⟩
      · rintro ⟨hp,lt,rank⟩
        have ne : p ≠ b := by intro eq; subst p; omega
        exact ⟨hp,by omega,rank⟩
    · rw [List.getElem?_append_right (by exact Nat.le_of_not_gt small)]
      change ([b].filter prime)[i - primeBelow b]? = some p ↔ _
      constructor
      · intro h
        have mem := List.mem_filter.mp (List.mem_of_getElem? h)
        have eq : p = b := by simpa using mem.1
        subst p
        rw [List.filter_eq_self.mpr (by simpa using mem.2)] at h
        obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
        simp only [List.length_singleton] at lt
        exact ⟨mem.2,by omega,by omega⟩
      · rintro ⟨hp,lt,rank⟩
        have eq : p = b := by
          by_cases h : p < b
          · have := primeBelow_strict hp h
            omega
          · omega
        subst p
        simp [hp,rank]

theorem selectPrime_some (sizes : List Nat) (i p : Nat) :
    selectPrime sizes i = some p ↔
      prime p = true ∧ p ≤ sizes.sum+1 ∧ primeBelow p = i := by
  rw [selectPrime_eq,primes_prefix,prefix_rank]
  simp only [Nat.lt_succ_iff]

theorem rank_unique {p q : Nat} (hp : prime p = true) (hq : prime q = true)
    (eq : primeBelow p = primeBelow q) : p = q := by
  rcases Nat.lt_trichotomy p q with lt | same | gt
  · have := primeBelow_strict hp lt
    omega
  · exact same
  · have := primeBelow_strict hq gt
    omega

theorem rank_unbounded (i : Nat) : ∃ bound, i < primeBelow bound := by
  induction i with
  | zero => exact ⟨3,by decide⟩
  | succ i ih =>
    obtain ⟨b,lt⟩ := ih
    obtain ⟨p,bp,hp⟩ := arbitrarily_large b
    have le := primeBelow_mono (Nat.le_of_lt bp)
    have more := primeBelow_strict hp (Nat.lt_succ_self p)
    exact ⟨p.succ,by omega⟩

noncomputable def rankBound (i : Nat) := Classical.choose (rank_unbounded i)

theorem failed_prefix_short {sizes : List Nat} {i : Nat}
    (miss : selectPrime sizes i = none) : sizes.sum+2 < rankBound i := by
  have high : i < primeBelow (rankBound i) := Classical.choose_spec (rank_unbounded i)
  have low := (selectPrime_none sizes i).mp miss
  by_cases le : rankBound i ≤ sizes.sum+2
  · have := primeBelow_mono le
    omega
  · omega

def growSearch (width i len : Nat) : Nat :=
  match _h : selectPrime (chunkSizes width len) i with
  | some p => p
  | none => growSearch width i (2*len+1)
termination_by rankBound i - len
decreasing_by
  have lt := failed_prefix_short _h
  rw [chunk_sum] at lt
  omega

theorem growSearch_spec (width i len : Nat) :
    prime (growSearch width i len) = true ∧ primeBelow (growSearch width i len) = i := by
  rw [growSearch]
  split
  next p h =>
    obtain ⟨hp,_,eq⟩ := (selectPrime_some _ _ _).mp h
    exact ⟨hp,eq⟩
  next h => exact growSearch_spec width i (2*len+1)
termination_by rankBound i - len
decreasing_by
  rename_i miss
  have lt := failed_prefix_short miss
  rw [chunk_sum] at lt
  omega

def nthPrime (i : Nat) := growSearch 128 i 1

theorem nthPrime_spec (i : Nat) : prime (nthPrime i) = true ∧ primeBelow (nthPrime i) = i :=
  growSearch_spec _ _ _

theorem growSearch_independent (width i len : Nat) : growSearch width i len = nthPrime i := by
  obtain ⟨hp,eq⟩ := growSearch_spec width i len
  obtain ⟨hq,rank⟩ := nthPrime_spec i
  exact rank_unique hp hq (eq.trans rank.symm)

theorem nthPrime_strict (i j : Nat) (lt : i < j) : nthPrime i < nthPrime j := by
  have a := (nthPrime_spec i).2
  have b := (nthPrime_spec j).2
  by_cases le : nthPrime j ≤ nthPrime i
  · have := primeBelow_mono le
    omega
  · omega

theorem nthPrime_inverse {p : Nat} (hp : prime p = true) : nthPrime (primeBelow p) = p := by
  obtain ⟨primeAt,eq⟩ := nthPrime_spec (primeBelow p)
  exact rank_unique primeAt hp eq

theorem nthPrime_consecutive (i : Nat) :
    consecutive (nthPrime i) (nthPrime (i+1)) = true := by
  obtain ⟨hp,a⟩ := nthPrime_spec i
  obtain ⟨hq,b⟩ := nthPrime_spec (i+1)
  apply (gap_iff _ _).mpr
  refine ⟨hp,hq,nthPrime_strict _ _ (by omega),?_⟩
  intro x lo hi
  have two := ((prime_iff _).mp hp).1
  apply (composite_iff (by omega : 2 ≤ x)).mp
  cases h : prime x with
  | false => rfl
  | true =>
    have left := primeBelow_strict hp lo
    have right := primeBelow_strict h hi
    omega

def window (s len : Nat) := segment (basePrimes (s+len)) s len

theorem window_prefix {s : Nat} (lo : 2 ≤ s) (len : Nat) :
    (List.range s).filter prime ++ window s len =
      (List.range (s+len)).filter prime := by
  rw [window,segment_correct lo (by omega),primeSchedule,
    List.range_eq_range',List.range_eq_range',← List.range'_append,
    List.filter_append,Nat.one_mul,Nat.zero_add]
  congr 1
  exact List.filter_congr (fun p _ => fast_correct p)

theorem window_count {s : Nat} (lo : 2 ≤ s) (len : Nat) :
    primeBelow s + (window s len).length = primeBelow (s+len) := by
  have eq := congrArg List.length (window_prefix lo len)
  rw [List.length_append] at eq
  exact eq

theorem window_index {s : Nat} (lo : 2 ≤ s) (len i : Nat) :
    (window s len)[i]? =
      ((List.range (s+len)).filter prime)[primeBelow s+i]? := by
  rw [← window_prefix lo len,List.getElem?_append_right
    (by unfold primeBelow; omega)]
  unfold primeBelow
  rw [show ((List.range s).filter prime).length + i - ((List.range s).filter prime).length = i by omega]

theorem window_hit {s len i p : Nat} (lo : 2 ≤ s) :
    (window s len)[i]? = some p ↔
      prime p = true ∧ p < s+len ∧ primeBelow p = primeBelow s+i := by
  rw [window_index lo,prefix_rank]

theorem window_miss {s len i : Nat} (lo : 2 ≤ s) :
    (window s len)[i]? = none ↔ primeBelow (s+len) ≤ primeBelow s+i := by
  rw [List.getElem?_eq_none_iff]
  have := window_count lo len
  omega

theorem residual_rank {s len i : Nat} (lo : 2 ≤ s)
    (miss : (window s len)[i]? = none) :
    primeBelow (s+len) + (i-(window s len).length) = primeBelow s+i := by
  have bound := (window_miss lo).mp miss
  have eq := window_count lo len
  omega

theorem window_progress {s i : Nat} (lo : 2 ≤ s)
    (miss : (window s s)[i]? = none) :
    rankBound (primeBelow (s+s) + (i-(window s s).length)) - (s+s) <
      rankBound (primeBelow s+i) - s := by
  rw [residual_rank lo miss]
  have high : primeBelow s+i < primeBelow (rankBound (primeBelow s+i)) :=
    Classical.choose_spec (rank_unbounded _)
  have low := (window_miss lo).mp miss
  by_cases le : rankBound (primeBelow s+i) ≤ s+s
  · have := primeBelow_mono le
    omega
  · omega

def resumePrime (s i : Nat) (lo : 2 ≤ s) : Nat :=
  let part := window s s
  match _h : part[i]? with
  | some p => p
  | none => resumePrime (s+s) (i-part.length) (by omega)
termination_by rankBound (primeBelow s+i) - s
decreasing_by exact window_progress lo _h

theorem resume_spec (s i : Nat) (lo : 2 ≤ s) :
    prime (resumePrime s i lo) = true ∧
    primeBelow (resumePrime s i lo) = primeBelow s+i := by
  rw [resumePrime]
  split
  next p h =>
    obtain ⟨hp,_,rank⟩ := (window_hit lo).mp h
    exact ⟨hp,rank⟩
  next h =>
    have step := resume_spec (s+s) (i-(window s s).length) (by omega)
    rw [residual_rank lo h] at step
    exact step
termination_by rankBound (primeBelow s+i) - s
decreasing_by
  rename_i miss
  exact window_progress lo miss

def streamingPrime (i : Nat) := resumePrime 2 i (by decide)

theorem resume_eq (s i : Nat) (lo : 2 ≤ s) :
    resumePrime s i lo = nthPrime (primeBelow s+i) := by
  obtain ⟨hp,rank⟩ := resume_spec s i lo
  obtain ⟨hq,eq⟩ := nthPrime_spec (primeBelow s+i)
  exact rank_unique hp hq (rank.trans eq.symm)

theorem streaming_correct (i : Nat) : streamingPrime i = nthPrime i := by
  rw [streamingPrime,resume_eq,show primeBelow 2 = 0 by decide,Nat.zero_add]

theorem resume_lower (s i : Nat) (lo : 2 ≤ s) : s ≤ resumePrime s i lo := by
  obtain ⟨hp,rank⟩ := resume_spec s i lo
  by_cases lt : resumePrime s i lo < s
  · have := primeBelow_strict hp lt
    omega
  · omega

theorem resume_shift {s len i : Nat} (lo : 2 ≤ s)
    (miss : (window s len)[i]? = none) :
    resumePrime s i lo = resumePrime (s+len) (i-(window s len).length) (by omega) := by
  rw [resume_eq,resume_eq,residual_rank lo miss]

inductive WindowRun : Nat → Nat → Nat → Nat → Nat → Prop where
  | hit {s i p} (lo : 2 ≤ s) (found : (window s s)[i]? = some p) :
      WindowRun s i p 1 s
  | skip {s i p rounds work} (lo : 2 ≤ s) (miss : (window s s)[i]? = none)
      (tail : WindowRun (s+s) (i-(window s s).length) p rounds work) :
      WindowRun s i p (rounds+1) (s+work)

theorem window_run (s i : Nat) (lo : 2 ≤ s) :
    ∃ rounds work, WindowRun s i (resumePrime s i lo) rounds work := by
  cases h : (window s s)[i]? with
  | none =>
    obtain ⟨r,w,tail⟩ := window_run (s+s) (i-(window s s).length) (by omega)
    rw [resume_shift lo h]
    exact ⟨r+1,s+w,WindowRun.skip lo h tail⟩
  | some p =>
    obtain ⟨hp,_,rank⟩ := (window_hit lo).mp h
    obtain ⟨hq,eq⟩ := resume_spec s i lo
    rw [rank_unique hq hp (eq.trans rank.symm)]
    exact ⟨1,s,WindowRun.hit lo h⟩
termination_by rankBound (primeBelow s+i) - s
decreasing_by
  rename_i miss
  exact window_progress lo miss

theorem window_work {s i p rounds work : Nat} (run : WindowRun s i p rounds work) :
    s+work = s*2^rounds ∧ p < s+work ∧ s+work ≤ 2*p := by
  induction run with
  | @hit start idx x lo found =>
    obtain ⟨hp,upper,rank⟩ := (window_hit lo).mp found
    have le : start ≤ x := by
      by_cases lt : x < start
      · have := primeBelow_strict hp lt
        omega
      · omega
    rw [Nat.pow_one]
    omega
  | @skip start idx x r w lo miss tail ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm (start * 2^r),← Nat.mul_assoc]
    rw [Nat.two_mul]
    omega

theorem streaming_cost (i : Nat) :
    let p := nthPrime i
    WindowRun 2 i p p.log2 (2^(p.log2+1)-2) := by
  obtain ⟨r,w,run⟩ := window_run 2 i (by decide)
  change WindowRun 2 i (streamingPrime i) r w at run
  rw [streaming_correct] at run
  obtain ⟨eq,lt,le⟩ := window_work run
  have hp := ((prime_iff _).mp (nthPrime_spec i).1).1
  have nz : nthPrime i ≠ 0 := by omega
  have lower : r ≤ (nthPrime i).log2 := (Nat.le_log2 nz).mpr (by omega)
  have upper : (nthPrime i).log2 < r+1 := by
    apply (Nat.log2_lt nz).mpr
    rw [Nat.pow_succ]
    omega
  have same : r = (nthPrime i).log2 := by omega
  subst r
  have size : w = 2^((nthPrime i).log2+1)-2 := by
    rw [Nat.pow_succ]
    omega
  rw [size] at run
  exact run

def frontier (s : Nat) := shortRoot s 2 + 1

theorem frontier_two {s : Nat} (lo : 2 ≤ s) : 2 ≤ frontier s := by
  have one := (floorRoot_le_iff s 1 (by decide : 0 < 2)).mpr (by simp; omega)
  rw [frontier,short_correct s (by decide : 0 < 2)]
  omega

theorem frontier_mono {a b : Nat} (le : a ≤ b) : frontier a ≤ frontier b := by
  unfold frontier
  rw [short_correct a (by decide : 0 < 2),short_correct b (by decide : 0 < 2)]
  exact Nat.succ_le_succ (floorRoot_mono le (by decide))

theorem frontier_double {s : Nat} (lo : 2 ≤ s) : frontier (s+s) ≤ s+1 := by
  have sq := (short_spec (s+s) (by decide : 0 < 2)).1
  let r := shortRoot (s+s) 2
  have small : r ≤ s := by
    by_cases large : s < r
    · have h := Nat.mul_le_mul_right r (by omega : 2 ≤ r)
      rw [Nat.two_mul] at h
      rw [Nat.pow_two] at sq
      change r*r ≤ s+s at sq
      omega
    · omega
  exact Nat.succ_le_succ small

theorem base_prefix {s : Nat} (lo : 2 ≤ s) :
    basePrimes s = (List.range (frontier s)).filter prime := by
  have h := frontier_two lo
  unfold frontier at *
  rw [basePrimes,primes_prefix,show shortRoot s 2 - 1 + 2 = shortRoot s 2 + 1 by omega]

def extendBase (s : Nat) (old : List Nat) :=
  old ++ segment old (frontier s) (frontier (s+s) - frontier s)

theorem extendBase_correct {s : Nat} (lo : 2 ≤ s) :
    extendBase s (basePrimes s) = basePrimes (s+s) := by
  let start := frontier s
  let len := frontier (s+s) - start
  have low : 2 ≤ start := frontier_two lo
  have mono := frontier_mono (by omega : s ≤ s+s)
  have last : start+len = frontier (s+s) := by unfold len start; omega
  have small := frontier_double lo
  have same : segment (basePrimes s) start len = window start len := by
    rw [segment_correct low (by omega),window,segment_correct low (by omega)]
  change basePrimes s ++ segment (basePrimes s) start len = _
  rw [same,base_prefix lo,window_prefix low,base_prefix (by omega : 2 ≤ s+s),last]

structure PrimeCache (s : Nat) where
  primes : List Nat
  valid : primes = basePrimes s

def PrimeCache.grow {s : Nat} (cache : PrimeCache s) (lo : 2 ≤ s) : PrimeCache (s+s) :=
  ⟨extendBase s cache.primes,by rw [cache.valid,extendBase_correct lo]⟩

def PrimeCache.read {s : Nat} (cache : PrimeCache s) (lo : 2 ≤ s) :=
  segment (cache.grow lo).primes s s

theorem PrimeCache.read_eq {s : Nat} (cache : PrimeCache s) (lo : 2 ≤ s) :
    cache.read lo = window s s := by
  rw [PrimeCache.read,(cache.grow lo).valid,window]

theorem cached_progress {s i : Nat} (lo : 2 ≤ s) (cache : PrimeCache s)
    (miss : (segment (cache.grow lo).primes s s)[i]? = none) :
    rankBound (primeBelow (s+s) + (i-(segment (cache.grow lo).primes s s).length)) - (s+s) <
      rankBound (primeBelow s+i) - s := by
  rw [(cache.grow lo).valid] at miss ⊢
  exact window_progress lo miss

def cachedSearch (s i : Nat) (lo : 2 ≤ s) (cache : PrimeCache s) : Nat :=
  let next := cache.grow lo
  let part := segment next.primes s s
  match _h : part[i]? with
  | some p => p
  | none => cachedSearch (s+s) (i-part.length) (by omega) next
termination_by rankBound (primeBelow s+i) - s
decreasing_by exact cached_progress lo cache _h

theorem cachedSearch_eq (s i : Nat) (lo : 2 ≤ s) (cache : PrimeCache s) :
    cachedSearch s i lo cache = resumePrime s i lo := by
  rw [cachedSearch,resumePrime]
  have part : segment (cache.grow lo).primes s s = window s s := cache.read_eq lo
  rw [part]
  cases h : (window s s)[i]? with
  | some p => rfl
  | none => exact cachedSearch_eq (s+s) (i-(window s s).length) (by omega) (cache.grow lo)
termination_by rankBound (primeBelow s+i) - s
decreasing_by
  rename_i miss
  exact window_progress lo miss

def cachedPrime (i : Nat) := cachedSearch 2 i (by decide) ⟨basePrimes 2,rfl⟩

theorem cachedPrime_correct (i : Nat) : cachedPrime i = nthPrime i := by
  rw [cachedPrime,cachedSearch_eq]
  exact streaming_correct i

def cacheCandidates (s : Nat) : Nat → List Nat
  | 0 => []
  | rounds+1 =>
    List.range' (frontier s) (frontier (s+s) - frontier s) ++
      cacheCandidates (s+s) rounds

theorem doubled_endpoint (s rounds : Nat) :
    (s+s)*2^rounds = s*2^(rounds+1) := by
  rw [Nat.pow_succ,Nat.add_mul,← Nat.mul_assoc,Nat.mul_two]

theorem endpoint_ge (s rounds : Nat) : s ≤ s*2^rounds := by
  have pos := Nat.pow_pos (by decide : 0 < 2) (n := rounds)
  have le := Nat.mul_le_mul_left s (show 1 ≤ 2^rounds by omega)
  simpa using le

theorem join_ranges {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    List.range' a (b-a) ++ List.range' b (c-b) = List.range' a (c-a) := by
  have eq := List.range'_append (s := a) (m := b-a) (n := c-b) (step := 1)
  rw [Nat.one_mul,show a+(b-a) = b by omega,show b-a+(c-b) = c-a by omega] at eq
  exact eq

theorem candidates_range (s rounds : Nat) :
    cacheCandidates s rounds =
      List.range' (frontier s) (frontier (s*2^rounds) - frontier s) := by
  induction rounds generalizing s with
  | zero => simp [cacheCandidates]
  | succ r ih =>
    rw [cacheCandidates,ih,← doubled_endpoint]
    exact join_ranges (frontier_mono (by omega)) (frontier_mono (endpoint_ge _ _))

theorem candidates_nodup (s rounds : Nat) : (cacheCandidates s rounds).Nodup := by
  rw [candidates_range]
  exact List.nodup_range' 1

theorem candidates_mem (s rounds x : Nat) :
    x ∈ cacheCandidates s rounds ↔ frontier s ≤ x ∧ x < frontier (s*2^rounds) := by
  rw [candidates_range,List.mem_range']
  constructor
  · rintro ⟨i,lt,eq⟩
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨x-frontier s,by omega,by omega⟩

theorem candidates_length (s rounds : Nat) :
    (cacheCandidates s rounds).length = shortRoot (s*2^rounds) 2 - shortRoot s 2 := by
  rw [candidates_range,List.length_range']
  unfold frontier
  omega

theorem cache_work {s i p rounds work : Nat} (run : WindowRun s i p rounds work) :
    (cacheCandidates s rounds).length + shortRoot s 2 = shortRoot (s+work) 2 ∧
    shortRoot (s+work) 2 ≤ shortRoot (2*p) 2 := by
  obtain ⟨eq,_,bound⟩ := window_work run
  have mono := frontier_mono (by omega : s ≤ s+work)
  have upper := frontier_mono bound
  unfold frontier at *
  rw [candidates_length,← eq]
  omega

theorem initial_root : shortRoot 2 2 = 1 := by
  obtain ⟨lo,hi⟩ := short_spec 2 (by decide : 0 < 2)
  have small : shortRoot 2 2 < 2 := by
    by_cases large : 2 ≤ shortRoot 2 2
    · have h := Nat.pow_le_pow_left large 2
      omega
    · omega
  by_cases zero : shortRoot 2 2 = 0
  · rw [zero] at hi
    contradiction
  · omega

theorem search_cache_bound (i : Nat) :
    let p := nthPrime i
    (cacheCandidates 2 p.log2).length + 1 ≤ shortRoot (2*p) 2 := by
  obtain ⟨eq,le⟩ := cache_work (streaming_cost i)
  rw [initial_root] at eq
  exact Nat.le_trans (Nat.le_of_eq eq) le

def cacheAdditions (s : Nat) : Nat → List Nat
  | 0 => []
  | rounds+1 =>
    segment (basePrimes s) (frontier s) (frontier (s+s)-frontier s) ++
      cacheAdditions (s+s) rounds

theorem additions_filter (s rounds : Nat) (lo : 2 ≤ s) :
    cacheAdditions s rounds = (cacheCandidates s rounds).filter prime := by
  induction rounds generalizing s with
  | zero => rfl
  | succ r ih =>
    have mono := frontier_mono (by omega : s ≤ s+s)
    have cap := frontier_double lo
    rw [cacheAdditions,ih (s+s) (by omega),cacheCandidates,List.filter_append,
        segment_correct (frontier_two lo) (by omega),primeSchedule]
    exact congrArg (fun l => l ++ _) (List.filter_congr (fun p _ => fast_correct p))

theorem cache_reconstructed (s rounds : Nat) (lo : 2 ≤ s) :
    basePrimes s ++ cacheAdditions s rounds = basePrimes (s*2^rounds) := by
  induction rounds generalizing s with
  | zero => simp [cacheAdditions]
  | succ r ih =>
    rw [cacheAdditions,← List.append_assoc,← doubled_endpoint]
    change extendBase s (basePrimes s) ++ _ = _
    rw [extendBase_correct lo,ih (s+s) (by omega)]

theorem additions_count (s rounds : Nat) (lo : 2 ≤ s) :
    primeBelow (frontier s) + (cacheAdditions s rounds).length =
      primeBelow (frontier (s*2^rounds)) := by
  have eq := cache_reconstructed s rounds lo
  have le := endpoint_ge s rounds
  rw [base_prefix lo,base_prefix (by omega : 2 ≤ s*2^rounds)] at eq
  have counted := congrArg List.length eq
  rw [List.length_append] at counted
  exact counted

def rebuildWork (s : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => (shortRoot (s+s) 2 - 1) + rebuildWork (s+s) r

def reusedPositions (s : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => (shortRoot s 2 - 1) + reusedPositions (s+s) r

theorem cache_savings (s rounds : Nat) (lo : 2 ≤ s) :
    rebuildWork s rounds = (cacheCandidates s rounds).length + reusedPositions s rounds := by
  induction rounds generalizing s with
  | zero => rfl
  | succ r ih =>
    have two := frontier_two lo
    have mono := frontier_mono (by omega : s ≤ s+s)
    rw [rebuildWork,ih (s+s) (by omega),cacheCandidates,List.length_append,
        List.length_range',reusedPositions]
    unfold frontier at *
    omega

theorem savings_positive (rounds : Nat) (h : 2 ≤ rounds) :
    (cacheCandidates 2 rounds).length < rebuildWork 2 rounds := by
  have four : 2 ≤ shortRoot 4 2 := by
    rw [short_correct 4 (by decide : 0 < 2),floorRoot_le_iff 4 2 (by decide : 0 < 2)]
    decide
  rw [cache_savings 2 rounds (by decide)]
  obtain ⟨k,eq⟩ : ∃ k, rounds = k+2 := ⟨rounds-2,by omega⟩
  rw [eq,reusedPositions,reusedPositions]
  change _ < _ + (_ + (shortRoot 4 2 - 1 + _))
  omega

theorem cache_split (s a b : Nat) :
    cacheCandidates s (a+b) = cacheCandidates s a ++ cacheCandidates (s*2^a) b := by
  rw [candidates_range,candidates_range,candidates_range,Nat.pow_add,← Nat.mul_assoc]
  exact (join_ranges (frontier_mono (endpoint_ge s a))
    (frontier_mono (endpoint_ge (s*2^a) b))).symm

theorem additions_split (s a b : Nat) (lo : 2 ≤ s) :
    cacheAdditions s (a+b) = cacheAdditions s a ++ cacheAdditions (s*2^a) b := by
  have large := endpoint_ge s a
  rw [additions_filter s _ lo,cache_split,List.filter_append,
    additions_filter s _ lo,additions_filter _ _ (by omega)]

theorem phases_disjoint (s a b x : Nat) (early : x ∈ cacheCandidates s a) :
    x ∉ cacheCandidates (s*2^a) b := by
  have lt := ((candidates_mem s a x).mp early).2
  intro late
  have le := ((candidates_mem _ b x).mp late).1
  omega

abbrev Layers := List (List Nat)

def materialize : Layers → List Nat
  | [] => []
  | block :: older => materialize older ++ block

def pushLayer (old : Layers) : List Nat → Layers
  | [] => old
  | x :: xs => (x :: xs) :: old

theorem materialize_push (old : Layers) (fresh : List Nat) :
    materialize (pushLayer old fresh) = materialize old ++ fresh := by
  cases fresh <;> simp [pushLayer,materialize]

theorem push_preserves_tail (old : Layers) (fresh : List Nat) (ne : fresh ≠ []) :
    (pushLayer old fresh).tail = old := by
  cases fresh with
  | nil => contradiction
  | cons => rfl

theorem push_size (old : Layers) (fresh : List Nat) :
    (pushLayer old fresh).length ≤ old.length + 1 := by
  cases fresh <;> simp [pushLayer]

def markLayers : Layers → List Nat → List Nat
  | [], xs => xs
  | block :: older, xs => markBlock block (markLayers older xs)

theorem mark_append (a b xs : List Nat) :
    markBlock (a ++ b) xs = markBlock b (markBlock a xs) := by
  induction a generalizing xs with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,markBlock,markBlock,ih]

theorem markLayers_eq (layers : Layers) (xs : List Nat) :
    markLayers layers xs = markBlock (materialize layers) xs := by
  induction layers with
  | nil => rfl
  | cons block old ih => rw [markLayers,materialize,mark_append,ih]

structure LayerCache (s : Nat) where
  layers : Layers
  valid : materialize layers = basePrimes s

namespace LayerCache

variable {s : Nat}

def read (cache : LayerCache s) (start len : Nat) :=
  markLayers cache.layers (List.range' start len)

theorem read_eq (cache : LayerCache s) (start len : Nat) :
    cache.read start len = segment (basePrimes s) start len := by
  rw [read,markLayers_eq,cache.valid,segment]

def additions (cache : LayerCache s) :=
  cache.read (frontier s) (frontier (s+s) - frontier s)

def grow (cache : LayerCache s) (lo : 2 ≤ s) : LayerCache (s+s) where
  layers := pushLayer cache.layers cache.additions
  valid := by
    rw [materialize_push,cache.valid,additions,read_eq]
    exact extendBase_correct lo

theorem grow_size (cache : LayerCache s) (lo : 2 ≤ s) :
    (cache.grow lo).layers.length ≤ cache.layers.length + 1 :=
  push_size _ _

theorem grow_empty (cache : LayerCache s) (lo : 2 ≤ s) (h : cache.additions = []) :
    (cache.grow lo).layers = cache.layers := by
  change pushLayer cache.layers cache.additions = _
  rw [h,pushLayer]

theorem grow_tail (cache : LayerCache s) (lo : 2 ≤ s) (h : cache.additions ≠ []) :
    (cache.grow lo).layers.tail = cache.layers :=
  push_preserves_tail _ _ h

theorem window_eq (cache : LayerCache s) (lo : 2 ≤ s) :
    (cache.grow lo).read s s = window s s :=
  (cache.grow lo).read_eq s s

def initial : LayerCache 2 where
  layers := []
  valid := by
    rw [base_prefix (by decide : 2 ≤ 2),frontier,initial_root]
    decide

end LayerCache

theorem layer_progress {s i : Nat} (lo : 2 ≤ s) (cache : LayerCache s)
    (miss : ((cache.grow lo).read s s)[i]? = none) :
    rankBound (primeBelow (s+s) + (i-((cache.grow lo).read s s).length)) - (s+s) <
      rankBound (primeBelow s+i) - s := by
  rw [cache.window_eq lo] at miss ⊢
  exact window_progress lo miss

def layerSearch (s i : Nat) (lo : 2 ≤ s) (cache : LayerCache s) : Nat :=
  let next := cache.grow lo
  let part := next.read s s
  match _h : part[i]? with
  | some p => p
  | none => layerSearch (s+s) (i-part.length) (by omega) next
termination_by rankBound (primeBelow s+i) - s
decreasing_by exact layer_progress lo cache _h

theorem layerSearch_eq (s i : Nat) (lo : 2 ≤ s) (cache : LayerCache s) :
    layerSearch s i lo cache = resumePrime s i lo := by
  rw [layerSearch,resumePrime,cache.window_eq lo]
  cases h : (window s s)[i]? with
  | some p => rfl
  | none => exact layerSearch_eq (s+s) (i-(window s s).length) (by omega) (cache.grow lo)
termination_by rankBound (primeBelow s+i) - s
decreasing_by
  rename_i miss
  exact window_progress lo miss

def layeredPrime (i : Nat) := layerSearch 2 i (by decide) LayerCache.initial

theorem layeredPrime_correct (i : Nat) : layeredPrime i = nthPrime i := by
  rw [layeredPrime,layerSearch_eq]
  exact streaming_correct i

theorem mark_commute (a b xs : List Nat) :
    markBlock a (markBlock b xs) = markBlock b (markBlock a xs) := by
  rw [← mark_append,← mark_append,markBlock_filter,markBlock_filter]
  apply List.filter_congr
  intro x _
  rw [survivesBlock,survivesBlock,List.all_append,List.all_append,Bool.and_comm]

theorem layer_permutation {a b : Layers} (perm : a.Perm b) (xs : List Nat) :
    markLayers a xs = markLayers b xs := by
  induction perm with
  | nil => rfl
  | cons block _ ih => rw [markLayers,markLayers,ih]
  | swap x y rest => exact mark_commute y x (markLayers rest xs)
  | trans _ _ left right => exact left.trans right

def newestFirst : Layers → List Nat → List Nat
  | [], xs => xs
  | block :: older, xs => newestFirst older (markBlock block xs)

theorem newestFirst_eq (layers : Layers) (xs : List Nat) :
    newestFirst layers xs = markLayers layers xs := by
  induction layers generalizing xs with
  | nil => rfl
  | cons block older ih =>
    rw [newestFirst,ih,markLayers,markLayers_eq,markLayers_eq,mark_commute]

theorem layer_split (newer older : Layers) (xs : List Nat) :
    markLayers (newer ++ older) xs = markLayers newer (markLayers older xs) := by
  induction newer with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append,markLayers,ih,markLayers]

theorem mark_idempotent (ps xs : List Nat) :
    markBlock ps (markBlock ps xs) = markBlock ps xs := by
  rw [markBlock_filter,markBlock_filter,List.filter_filter]
  apply List.filter_congr
  intro x _
  simp

theorem repeated_layer (block : List Nat) (old : Layers) (xs : List Nat) :
    markLayers (block :: block :: old) xs = markLayers (block :: old) xs :=
  mark_idempotent block (markLayers old xs)

def intersectResults (xs : List Nat) (results : List (List Nat)) :=
  xs.filter (fun x => results.all (fun ys => ys.contains x))

def independentBlocks (layers : Layers) (xs : List Nat) :=
  layers.map (fun block => markBlock block xs)

theorem survives_materialize (layers : Layers) (x : Nat) :
    survivesBlock (materialize layers) x = true ↔
      ∀ block ∈ layers, survivesBlock block x = true := by
  induction layers with
  | nil => simp [survivesBlock,materialize]
  | cons block older ih =>
    rw [materialize,List.forall_mem_cons,← ih]
    simp only [survivesBlock,List.all_append,Bool.and_eq_true]
    exact and_comm

theorem intersect_correct (layers : Layers) (xs : List Nat) :
    intersectResults xs (independentBlocks layers xs) = markLayers layers xs := by
  rw [markLayers_eq,markBlock_filter,intersectResults]
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,survives_materialize]
  constructor
  · intro test block hb
    have mem := List.contains_iff_mem.mp (test (markBlock block xs)
      (List.mem_map_of_mem hb))
    rw [markBlock_filter] at mem
    exact (List.mem_filter.mp mem).2
  · intro all ys hy
    obtain ⟨block,hb,rfl⟩ := List.mem_map.mp hy
    rw [List.contains_iff_mem,markBlock_filter]
    exact List.mem_filter.mpr ⟨hx,all block hb⟩

theorem intersection_ext {a b : List (List Nat)}
    (same : ∀ ys, ys ∈ a ↔ ys ∈ b) (xs : List Nat) :
    intersectResults xs a = intersectResults xs b := by
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,same]

theorem intersection_merge (xs : List Nat) (a b : Layers) :
    intersectResults xs (a ++ b) = intersectResults (intersectResults xs a) b := by
  unfold intersectResults
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  rw [List.all_append,Bool.and_comm]

def maskFor (block xs : List Nat) : List Bool :=
  xs.map (survivesBlock block)

def combineMasks : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a && b) :: combineMasks as bs
  | _, _ => []

def applyMask : List Bool → List Nat → List Nat
  | true :: bits, x :: xs => x :: applyMask bits xs
  | false :: bits, _ :: xs => applyMask bits xs
  | _, _ => []

theorem combine_aligned (a b xs : List Nat) :
    combineMasks (maskFor a xs) (maskFor b xs) = maskFor (a ++ b) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold maskFor at *
    rw [List.map_cons,List.map_cons,List.map_cons,combineMasks,ih]
    simp only [survivesBlock,List.all_append]

theorem apply_aligned (block xs : List Nat) :
    applyMask (maskFor block xs) xs = markBlock block xs := by
  rw [markBlock_filter]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold maskFor at *
    rw [List.map_cons,List.filter_cons]
    cases h : survivesBlock block x <;> simp [applyMask,ih]

def reduceMasks (width : Nat) : List (List Bool) → List Bool
  | [] => List.replicate width true
  | bits :: rest => combineMasks (reduceMasks width rest) bits

theorem reduce_aligned (layers : Layers) (xs : List Nat) :
    reduceMasks xs.length (layers.map (fun b => maskFor b xs)) =
      maskFor (materialize layers) xs := by
  induction layers with
  | nil =>
    simp only [List.map_nil,reduceMasks,materialize]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,List.replicate_succ,ih]
      rfl
  | cons b bs ih =>
    rw [List.map_cons,reduceMasks,ih,combine_aligned,materialize]

def maskedSieve (layers : Layers) (xs : List Nat) : List Nat :=
  applyMask (reduceMasks xs.length (layers.map (fun b => maskFor b xs))) xs

theorem masked_correct (layers : Layers) (xs : List Nat) :
    maskedSieve layers xs = markLayers layers xs := by
  rw [maskedSieve,reduce_aligned,apply_aligned,markLayers_eq]

theorem masked_intersection (layers : Layers) (xs : List Nat) :
    maskedSieve layers xs = intersectResults xs (independentBlocks layers xs) := by
  rw [masked_correct,intersect_correct]

theorem combine_length (a b : List Bool) :
    (combineMasks a b).length = min a.length b.length := by
  induction a generalizing b with
  | nil => simp [combineMasks]
  | cons x xs ih =>
    cases b with
    | nil => simp [combineMasks]
    | cons y ys =>
      rw [combineMasks,List.length_cons,ih,List.length_cons,List.length_cons]
      omega

theorem combine_assoc (a b c : List Bool) :
    combineMasks (combineMasks a b) c = combineMasks a (combineMasks b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b <;> cases c <;> simp [combineMasks,ih,Bool.and_assoc]

theorem combine_comm (a b : List Bool) : combineMasks a b = combineMasks b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b <;> simp [combineMasks,ih,Bool.and_comm]

theorem combine_self (a : List Bool) : combineMasks a a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [combineMasks,ih]

theorem reduction_permutation {a b : List (List Bool)} (perm : a.Perm b) (width : Nat) :
    reduceMasks width a = reduceMasks width b := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [reduceMasks,reduceMasks,ih]
  | swap x y rest =>
    simp only [reduceMasks,combine_assoc]
    rw [combine_comm x y]
  | trans _ _ left right => exact left.trans right

def checkedMasks (xs : List Nat) (masks : List (List Bool)) : Option (List Nat) :=
  if masks.all (fun m => decide (m.length = xs.length)) then
    some (applyMask (reduceMasks xs.length masks) xs)
  else none

theorem checked_accepts (xs : List Nat) (masks : List (List Bool)) :
    (checkedMasks xs masks).isSome = true ↔ ∀ m ∈ masks, m.length = xs.length := by
  unfold checkedMasks
  simp only [List.all_eq_true,decide_eq_true_eq]
  split <;> simp_all

theorem checked_rejects {xs : List Nat} {masks : List (List Bool)}
    {bad : List Bool} (mem : bad ∈ masks) (wrong : bad.length ≠ xs.length) :
    checkedMasks xs masks = none := by
  have neg := fun h => wrong ((checked_accepts xs masks).mp h bad mem)
  cases eq : checkedMasks xs masks with
  | none => rfl
  | some ys => exact False.elim (neg (by simp [eq]))

theorem checked_exact {xs : List Nat} {layers : Layers} {masks : List (List Bool)}
    (jobs : masks.Perm (layers.map (fun b => maskFor b xs))) :
    checkedMasks xs masks = some (markLayers layers xs) := by
  have sizes : ∀ m ∈ masks, m.length = xs.length := by
    intro m hm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (jobs.mem_iff.mp hm)
    simp [maskFor]
  rw [checkedMasks,if_pos (List.all_eq_true.mpr (fun m hm => decide_eq_true (sizes m hm))),
    reduction_permutation jobs]
  exact congrArg some (masked_correct layers xs)

theorem checked_cache_segment {upper start len : Nat} (cache : LayerCache upper)
    (lo : 2 ≤ start) (hi : start+len ≤ upper+1) {masks : List (List Bool)}
    (jobs : masks.Perm (cache.layers.map (fun b => maskFor b (List.range' start len)))) :
    checkedMasks (List.range' start len) masks = some (primeSchedule start len) := by
  rw [checked_exact jobs,markLayers_eq,cache.valid,← segment_correct lo hi]
  rfl

structure MaskResult where
  batchId : Nat
  index : Nat
  bits : List Bool
  deriving DecidableEq, Repr

def expectedResults (tag : Nat) (layers : Layers) (xs : List Nat) (start : Nat := 0) :=
  (layers.zipIdx start).map (fun job => MaskResult.mk tag job.2 (maskFor job.1 xs))

theorem expected_indices (tag : Nat) (layers : Layers) (xs : List Nat) (start : Nat) :
    (expectedResults tag layers xs start).map MaskResult.index =
      List.range' start layers.length := by
  induction layers generalizing start with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,List.range'_succ,← ih]
    rfl

theorem expected_bits (tag : Nat) (layers : Layers) (xs : List Nat) (start : Nat) :
    (expectedResults tag layers xs start).map MaskResult.bits =
      layers.map (fun b => maskFor b xs) := by
  induction layers generalizing start with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,← ih (start+1)]
    rfl

def CompleteBatch (tag count : Nat) (jobs : List MaskResult) : Prop :=
  (jobs.map MaskResult.index).Perm (List.range count) ∧
  ∀ job ∈ jobs, job.batchId = tag

def checkTags (tag count : Nat) (jobs : List MaskResult) : Bool :=
  decide ((jobs.map MaskResult.index).Perm (List.range count)) &&
    jobs.all (fun job => decide (job.batchId = tag))

theorem checkTags_iff (tag count : Nat) (jobs : List MaskResult) :
    checkTags tag count jobs = true ↔ CompleteBatch tag count jobs := by
  simp only [checkTags,CompleteBatch,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]

theorem expected_complete (tag : Nat) (layers : Layers) (xs : List Nat) :
    CompleteBatch tag layers.length (expectedResults tag layers xs) := by
  constructor
  · rw [expected_indices,List.range_eq_range']
  · intro j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    rfl

def taggedReduce (tag count : Nat) (xs : List Nat) (jobs : List MaskResult) :=
  if checkTags tag count jobs then checkedMasks xs (jobs.map MaskResult.bits) else none

theorem tagged_accepts (tag count : Nat) (xs : List Nat) (jobs : List MaskResult) :
    (taggedReduce tag count xs jobs).isSome = true ↔
      CompleteBatch tag count jobs ∧ ∀ j ∈ jobs, j.bits.length = xs.length := by
  unfold taggedReduce
  split
  next ok =>
    rw [checked_accepts]
    simp [(checkTags_iff _ _ _).mp ok]
  next bad =>
    rw [checkTags_iff] at bad
    simp [bad]

variable {tag count : Nat} {xs : List Nat} {jobs : List MaskResult}

theorem rejected_batch (bad : ¬ CompleteBatch tag count jobs) :
    taggedReduce tag count xs jobs = none := by
  rw [taggedReduce,if_neg (fun h => bad ((checkTags_iff _ _ _).mp h))]

theorem missing_job {i : Nat} (valid : i < count) (missing : i ∉ jobs.map MaskResult.index) :
    taggedReduce tag count xs jobs = none := by
  apply rejected_batch
  exact fun h => missing (h.1.mem_iff.mpr (List.mem_range.mpr valid))

theorem duplicate_job (dup : ¬ (jobs.map MaskResult.index).Nodup) :
    taggedReduce tag count xs jobs = none :=
  rejected_batch (fun h => dup (h.1.symm.nodup List.nodup_range))

theorem out_of_range {j : MaskResult} (mem : j ∈ jobs) (outside : count ≤ j.index) :
    taggedReduce tag count xs jobs = none := by
  apply rejected_batch
  intro h
  have lt := List.mem_range.mp (h.1.mem_iff.mp (List.mem_map_of_mem mem))
  omega

theorem stale_batch {j : MaskResult} (mem : j ∈ jobs) (stale : j.batchId ≠ tag) :
    taggedReduce tag count xs jobs = none :=
  rejected_batch (fun h => stale (h.2 j mem))

theorem tagged_correct {layers : Layers}
    (perm : jobs.Perm (expectedResults tag layers xs)) :
    taggedReduce tag layers.length xs jobs = some (markLayers layers xs) := by
  have complete := expected_complete tag layers xs
  have ok : CompleteBatch tag layers.length jobs :=
    ⟨(perm.map MaskResult.index).trans complete.1,
      fun j hj => complete.2 j (perm.mem_iff.mp hj)⟩
  rw [taggedReduce,if_pos ((checkTags_iff _ _ _).mpr ok)]
  apply checked_exact
  rw [← expected_bits tag layers xs 0]
  exact perm.map MaskResult.bits

def strictReduce (tag : Nat) (layers : Layers) (xs : List Nat) (jobs : List MaskResult) :=
  if jobs.Perm (expectedResults tag layers xs) then
    taggedReduce tag layers.length xs jobs
  else none

theorem strict_spec (tag : Nat) (layers : Layers) (xs : List Nat)
    (jobs : List MaskResult) (ys : List Nat) :
    strictReduce tag layers xs jobs = some ys ↔
      jobs.Perm (expectedResults tag layers xs) ∧ ys = markLayers layers xs := by
  unfold strictReduce
  split
  next ok =>
    rw [tagged_correct ok]
    simp [ok,eq_comm]
  next bad => simp [bad]

theorem strict_none (tag : Nat) (layers : Layers) (xs : List Nat)
    (jobs : List MaskResult) :
    strictReduce tag layers xs jobs = none ↔ ¬ jobs.Perm (expectedResults tag layers xs) := by
  unfold strictReduce
  split
  next ok => rw [tagged_correct ok]; simp [ok]
  next bad => simp [bad]

theorem strict_permutation {layers : Layers} {other : List MaskResult}
    (perm : jobs.Perm other) :
    strictReduce tag layers xs jobs = strictReduce tag layers xs other := by
  by_cases ok : jobs.Perm (expectedResults tag layers xs)
  · have right := perm.symm.trans ok
    exact ((strict_spec _ _ _ _ _).mpr ⟨ok,rfl⟩).trans
      ((strict_spec _ _ _ _ _).mpr ⟨right,rfl⟩).symm
  · have bad : ¬ other.Perm (expectedResults tag layers xs) := fun h => ok (perm.trans h)
    rw [(strict_none _ _ _ _).mpr ok,(strict_none _ _ _ _).mpr bad]

theorem strict_segment {upper start len : Nat} (cache : LayerCache upper)
    (lo : 2 ≤ start) (hi : start+len ≤ upper+1) {ys : List Nat}
    (ok : strictReduce tag cache.layers (List.range' start len) jobs = some ys) :
    ys = primeSchedule start len := by
  have eq := ((strict_spec _ _ _ _ _).mp ok).2
  rw [eq,markLayers_eq,cache.valid,← segment_correct lo hi]
  rfl

theorem wrong_bit_example :
    taggedReduce 7 1 [4] [⟨7,0,[true]⟩] = some [4] ∧
    markLayers [[2]] [4] = [] ∧
    strictReduce 7 [[2]] [4] [⟨7,0,[true]⟩] = none := by decide

def strikes (x p : Nat) := decide (p*p ≤ x ∧ x % p = 0)

def witnessFor (ps : List Nat) (x : Nat) := ps.find? (strikes x)

def acceptsWitness (ps : List Nat) (x : Nat) : Option Nat → Bool
  | none => survivesBlock ps x
  | some p => ps.contains p && strikes x p

theorem no_strike (ps : List Nat) (x : Nat) :
    witnessFor ps x = none ↔ survivesBlock ps x = true := by
  rw [witnessFor,List.find?_eq_none,survivesBlock,List.all_eq_true]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  simp only [strikes,decide_eq_true_eq]
  omega

theorem strike_rejects {ps : List Nat} {x p : Nat} (mem : p ∈ ps)
    (hit : strikes x p = true) : survivesBlock ps x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have none := (no_strike ps x).mpr ok
  exact List.find?_eq_none.mp none p mem hit

theorem witness_complete (ps : List Nat) (x : Nat) :
    acceptsWitness ps x (witnessFor ps x) = true := by
  cases h : witnessFor ps x with
  | none => exact (no_strike ps x).mp h
  | some p =>
    rw [acceptsWitness,Bool.and_eq_true,List.contains_iff_mem]
    exact ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩

theorem witness_sound {ps : List Nat} {x : Nat} {w : Option Nat}
    (valid : acceptsWitness ps x w = true) :
    w.isNone = survivesBlock ps x := by
  cases w with
  | none => exact valid.symm
  | some p =>
    rw [acceptsWitness,Bool.and_eq_true,List.contains_iff_mem] at valid
    exact (strike_rejects valid.1 valid.2).symm

theorem witness_factor {ps : List Nat} {x p : Nat} (pr : AllPrime ps)
    (valid : acceptsWitness ps x (some p) = true) : Factor x p := by
  rw [acceptsWitness,Bool.and_eq_true,List.contains_iff_mem,strikes,decide_eq_true_eq] at valid
  have lo := ((prime_iff p).mp (pr p valid.1)).1
  exact ⟨lo,square_below lo valid.2.1,valid.2.2⟩

def verifyRow (ps : List Nat) : List Nat → List (Option Nat) → Bool
  | [], [] => true
  | x :: xs, w :: ws => acceptsWitness ps x w && verifyRow ps xs ws
  | _, _ => false

theorem row_complete (ps xs : List Nat) :
    verifyRow ps xs (xs.map (witnessFor ps)) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,verifyRow,witness_complete,ih,Bool.and_self]

theorem row_mask {ps xs : List Nat} {ws : List (Option Nat)}
    (ok : verifyRow ps xs ws = true) :
    ws.map Option.isNone = maskFor ps xs := by
  induction xs generalizing ws with
  | nil => cases ws <;> simp [verifyRow,maskFor] at *
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [verifyRow,Bool.and_eq_true] at ok
      rw [List.map_cons,witness_sound ok.1,ih ok.2]
      rfl

theorem row_length {ps xs : List Nat} {ws : List (Option Nat)}
    (ok : verifyRow ps xs ws = true) : ws.length = xs.length := by
  have h := congrArg List.length (row_mask ok)
  simpa [maskFor] using h

def certifiedFilter (ps xs : List Nat) (ws : List (Option Nat)) : Option (List Nat) :=
  if verifyRow ps xs ws then some (applyMask (ws.map Option.isNone) xs) else none

theorem certified_spec (ps xs : List Nat) (ws : List (Option Nat)) (ys : List Nat) :
    certifiedFilter ps xs ws = some ys ↔
      verifyRow ps xs ws = true ∧ ys = markBlock ps xs := by
  unfold certifiedFilter
  split
  next ok => rw [row_mask ok,apply_aligned]; simp [ok,eq_comm]
  next bad => simp [bad]

theorem certified_complete (ps xs : List Nat) :
    certifiedFilter ps xs (xs.map (witnessFor ps)) = some (markBlock ps xs) :=
  (certified_spec _ _ _ _).mpr ⟨row_complete ps xs,rfl⟩

theorem certified_segment {upper start len : Nat} (lo : 2 ≤ start)
    (hi : start+len ≤ upper+1) {ws : List (Option Nat)} {ys : List Nat}
    (ok : certifiedFilter (basePrimes upper) (List.range' start len) ws = some ys) :
    ys = primeSchedule start len :=
  ((certified_spec _ _ _ _).mp ok).2.trans (segment_correct lo hi)

def searchTests (x : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => if strikes x p then 1 else 1 + searchTests x ps

def witnessTests (x : Nat) (ps : List Nat) : Option Nat → Nat
  | none => searchTests x ps
  | some _ => 1

theorem searchTests_pos {x p : Nat} {ps : List Nat} (mem : p ∈ ps)
    : 0 < searchTests x ps := by
  cases ps with
  | nil => contradiction
  | cons q qs => rw [searchTests]; split <;> omega

theorem searchTests_full {x : Nat} {ps : List Nat} (clear : survivesBlock ps x = true) :
    searchTests x ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have miss := List.find?_eq_none.mp ((no_strike _ _).mpr clear) p List.mem_cons_self
    rw [survivesBlock,List.all_cons,Bool.and_eq_true] at clear
    rw [searchTests,if_neg miss,ih clear.2,List.length_cons,Nat.add_comm]

theorem witness_budget {x : Nat} {ps : List Nat} {w : Option Nat}
    (valid : acceptsWitness ps x w = true) :
    witnessTests x ps w ≤ searchTests x ps := by
  cases w with
  | none => exact Nat.le_refl _
  | some p =>
    rw [acceptsWitness,Bool.and_eq_true,List.contains_iff_mem] at valid
    exact searchTests_pos valid.1

def rowTests (ps : List Nat) : List Nat → List (Option Nat) → Nat
  | x :: xs, w :: ws => witnessTests x ps w + rowTests ps xs ws
  | _, _ => 0

theorem row_budget {ps xs : List Nat} {ws : List (Option Nat)}
    (ok : verifyRow ps xs ws = true) :
    rowTests ps xs ws ≤ (xs.map (fun x => searchTests x ps)).sum := by
  induction xs generalizing ws with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [verifyRow,Bool.and_eq_true] at ok
      rw [rowTests,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (witness_budget ok.1) (ih ok.2)

theorem row_exact_cost {ps xs : List Nat} {ws : List (Option Nat)}
    (ok : verifyRow ps xs ws = true) :
    rowTests ps xs ws =
      (markBlock ps xs).length * ps.length + (xs.length - (markBlock ps xs).length) := by
  rw [markBlock_filter]
  induction xs generalizing ws with
  | nil => simp [rowTests]
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [verifyRow,Bool.and_eq_true] at ok
      rw [rowTests,ih ok.2,List.filter_cons,List.length_cons]
      have le := List.length_filter_le (survivesBlock ps) xs
      have eq := witness_sound ok.1
      cases w with
      | none =>
        have clear : survivesBlock ps x = true := eq.symm
        rw [if_pos clear,witnessTests,searchTests_full clear,List.length_cons,Nat.succ_mul]
        omega
      | some p =>
        have bad : survivesBlock ps x = false := eq.symm
        rw [if_neg (by simp [bad]),witnessTests]
        omega

inductive IndexClaim where
  | keep
  | drop (position : Nat)
  deriving DecidableEq, Repr

def indexClaim (ps : List Nat) (x : Nat) : IndexClaim :=
  let i := ps.findIdx (strikes x)
  if i < ps.length then .drop i else .keep

def checkIndex (table : Array Nat) (x : Nat) : IndexClaim → Bool
  | .keep => table.all (fun p => decide (x < p*p ∨ x % p ≠ 0))
  | .drop i =>
    match table[i]? with
    | none => false
    | some p => strikes x p

theorem bad_index {table : Array Nat} {i : Nat} (outside : table.size ≤ i) (x : Nat) :
    checkIndex table x (.drop i) = false := by
  rw [checkIndex,Array.getElem?_eq_none_iff.mpr outside]

theorem keep_iff (table : Array Nat) (x : Nat) :
    checkIndex table x .keep = survivesBlock table.toList x := by
  apply Bool.eq_iff_iff.mpr
  rw [checkIndex,Array.all_eq_true,survivesBlock,List.all_eq_true]
  constructor
  · intro test p mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at hi
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp hi
    exact test i bound
  · intro test i hi
    apply test
    apply List.mem_of_getElem? (i := i)
    rw [Array.getElem?_toList]
    exact Array.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩

theorem drop_iff (table : Array Nat) (x i : Nat) :
    checkIndex table x (.drop i) = true ↔
      ∃ p, table[i]? = some p ∧ strikes x p = true := by
  rw [checkIndex]
  cases table[i]? <;> simp

theorem index_factor {table : Array Nat} {x i : Nat} (pr : AllPrime table.toList)
    (accepted : checkIndex table x (.drop i) = true) :
    ∃ p, table[i]? = some p ∧ Factor x p := by
  obtain ⟨p,lookup,hit⟩ := (drop_iff _ _ _).mp accepted
  refine ⟨p,lookup,witness_factor pr ?_⟩
  rw [acceptsWitness,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨List.mem_of_getElem? (i := i) (by rw [Array.getElem?_toList]; exact lookup),hit⟩

theorem lookup_first (ps : List Nat) (x : Nat) :
    ps[ps.findIdx (strikes x)]? = witnessFor ps x := by
  unfold witnessFor
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.findIdx_cons,List.find?_cons]
    cases h : strikes x p <;> simp [h,ih]

theorem index_complete (ps : List Nat) (x : Nat) :
    checkIndex ps.toArray x (indexClaim ps x) = true := by
  unfold indexClaim
  dsimp only
  split
  next bound =>
    apply (drop_iff _ _ _).mpr
    have lookup := lookup_first ps x
    cases h : witnessFor ps x with
    | none =>
      rw [h] at lookup
      have := List.getElem?_eq_none_iff.mp lookup
      omega
    | some p =>
      exact ⟨p,by rw [List.getElem?_toArray,lookup,h],List.find?_some h⟩
  next outside =>
    rw [keep_iff,List.toList_toArray,← no_strike,← lookup_first]
    exact List.getElem?_eq_none_iff.mpr (by omega)

def keepBit : IndexClaim → Bool
  | .keep => true
  | .drop _ => false

theorem index_sound {table : Array Nat} {x : Nat} {claim : IndexClaim}
    (ok : checkIndex table x claim = true) : keepBit claim = survivesBlock table.toList x := by
  cases claim with
  | keep => rw [keep_iff] at ok; exact ok.symm
  | drop i =>
    obtain ⟨p,lookup,hit⟩ := (drop_iff _ _ _).mp ok
    have mem : p ∈ table.toList :=
      List.mem_of_getElem? (i := i) (by rw [Array.getElem?_toList]; exact lookup)
    exact (strike_rejects mem hit).symm

def checkClaims (table : Array Nat) : List Nat → List IndexClaim → Bool
  | [], [] => true
  | x :: xs, claim :: cs => checkIndex table x claim && checkClaims table xs cs
  | _, _ => false

theorem claims_complete (ps xs : List Nat) :
    checkClaims ps.toArray xs (xs.map (indexClaim ps)) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,checkClaims,index_complete,ih]; rfl

theorem claims_mask {table : Array Nat} {xs : List Nat} {cs : List IndexClaim}
    (ok : checkClaims table xs cs = true) :
    cs.map keepBit = maskFor table.toList xs := by
  induction xs generalizing cs with
  | nil => cases cs <;> simp [checkClaims,maskFor] at *
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [checkClaims,Bool.and_eq_true] at ok
      rw [List.map_cons,index_sound ok.1,ih ok.2]
      rfl

theorem claims_length {table : Array Nat} {xs : List Nat} {cs : List IndexClaim}
    (ok : checkClaims table xs cs = true) : cs.length = xs.length := by
  have eq := congrArg List.length (claims_mask ok)
  simpa [maskFor] using eq

def indexedFilter (table : Array Nat) (xs : List Nat) (cs : List IndexClaim) :=
  if checkClaims table xs cs then some (applyMask (cs.map keepBit) xs) else none

theorem indexed_spec (table : Array Nat) (xs : List Nat) (cs : List IndexClaim)
    (ys : List Nat) :
    indexedFilter table xs cs = some ys ↔
      checkClaims table xs cs = true ∧ ys = markBlock table.toList xs := by
  unfold indexedFilter
  split
  next ok => rw [claims_mask ok,apply_aligned]; simp [ok,eq_comm]
  next bad => simp [bad]

theorem indexed_complete (ps xs : List Nat) :
    indexedFilter ps.toArray xs (xs.map (indexClaim ps)) = some (markBlock ps xs) := by
  apply (indexed_spec _ _ _ _).mpr
  exact ⟨claims_complete ps xs,by rw [List.toList_toArray]⟩

theorem indexed_wrong_length {xs : List Nat} {cs : List IndexClaim}
    (mismatch : cs.length ≠ xs.length) (table : Array Nat) :
    indexedFilter table xs cs = none := by
  rw [indexedFilter,if_neg (fun ok => mismatch (claims_length ok))]

theorem indexed_segment {upper start len : Nat} (lo : 2 ≤ start)
    (hi : start+len ≤ upper+1) {cs : List IndexClaim} {ys : List Nat}
    (ok : indexedFilter (basePrimes upper).toArray (List.range' start len) cs = some ys) :
    ys = primeSchedule start len := by
  have eq := ((indexed_spec _ _ _ _).mp ok).2
  rw [List.toList_toArray] at eq
  exact eq.trans (segment_correct lo hi)

theorem index_agreement {ps xs ys zs : List Nat} {cs : List IndexClaim}
    {ws : List (Option Nat)}
    (a : indexedFilter ps.toArray xs cs = some ys)
    (b : certifiedFilter ps xs ws = some zs) : ys = zs := by
  have eq := ((indexed_spec _ _ _ _).mp a).2
  rw [List.toList_toArray] at eq
  exact eq.trans ((certified_spec _ _ _ _).mp b).2.symm

structure ClaimRow where
  candidates : List Nat
  claims : List IndexClaim
  deriving Repr

def certifyRows (ps : List Nat) (rows : List (List Nat)) :=
  rows.map (fun xs => ClaimRow.mk xs (xs.map (indexClaim ps)))

def sharedFilter (table : Array Nat) (rows : List ClaimRow) :=
  rows.mapM (fun row => indexedFilter table row.candidates row.claims)

def RowsValid (table : Array Nat) (rows : List ClaimRow) : Prop :=
  ∀ row ∈ rows, checkClaims table row.candidates row.claims = true

theorem shared_spec (table : Array Nat) (rows : List ClaimRow) (out : List (List Nat)) :
    sharedFilter table rows = some out ↔ RowsValid table rows ∧
      out = rows.map (fun row => markBlock table.toList row.candidates) := by
  induction rows generalizing out with
  | nil => simp [sharedFilter,RowsValid]
  | cons row rest ih =>
    unfold sharedFilter at *
    rw [List.mapM_cons]
    cases first : indexedFilter table row.candidates row.claims with
    | none =>
      have bad : checkClaims table row.candidates row.claims ≠ true := by
        intro h
        rw [indexedFilter,if_pos h] at first
        contradiction
      simp [RowsValid,bad]
    | some ys =>
      obtain ⟨ok,rfl⟩ := (indexed_spec _ _ _ _).mp first
      cases tail : rest.mapM (fun r => indexedFilter table r.candidates r.claims) with
      | none =>
        have bad : ¬ RowsValid table rest := by
          intro valid
          have h := (ih _).mpr ⟨valid,rfl⟩
          rw [tail] at h
          contradiction
        unfold RowsValid at bad
        simp [RowsValid,ok,bad]
      | some zs =>
        obtain ⟨valid,rfl⟩ := (ih zs).mp tail
        unfold RowsValid at valid
        simp [RowsValid,ok]
        exact ⟨fun h => ⟨valid,h.symm⟩,fun h => h.2.symm⟩

theorem shared_reject {table : Array Nat} {rows : List ClaimRow} {row : ClaimRow}
    (mem : row ∈ rows) (bad : checkClaims table row.candidates row.claims = false) :
    sharedFilter table rows = none := by
  cases h : sharedFilter table rows with
  | none => rfl
  | some out =>
    have pass := ((shared_spec _ _ _).mp h).1 row mem
    rw [bad] at pass
    contradiction

theorem shared_complete (ps : List Nat) (rows : List (List Nat)) :
    sharedFilter ps.toArray (certifyRows ps rows) = some (rows.map (markBlock ps)) := by
  apply (shared_spec _ _ _).mpr
  constructor
  · intro row mem
    obtain ⟨xs,_,rfl⟩ := List.mem_map.mp mem
    exact claims_complete ps xs
  · simp [certifyRows,List.map_map,Function.comp_def]

theorem shared_lengths {table : Array Nat} {rows : List ClaimRow} {out : List (List Nat)}
    (pass : sharedFilter table rows = some out) :
    out.length = rows.length ∧ ∀ row ∈ rows, row.claims.length = row.candidates.length := by
  obtain ⟨valid,rfl⟩ := (shared_spec _ _ _).mp pass
  exact ⟨List.length_map _,fun row mem => claims_length (valid row mem)⟩

theorem shared_append (table : Array Nat) (a b : List ClaimRow)
    {left right : List (List Nat)} (ha : sharedFilter table a = some left)
    (hb : sharedFilter table b = some right) :
    sharedFilter table (a ++ b) = some (left ++ right) := by
  obtain ⟨va,rfl⟩ := (shared_spec _ _ _).mp ha
  obtain ⟨vb,rfl⟩ := (shared_spec _ _ _).mp hb
  apply (shared_spec _ _ _).mpr
  exact ⟨fun row mem => (List.mem_append.mp mem).elim (va row) (vb row),
    (List.map_append).symm⟩

theorem shared_flatten {table : Array Nat} {rows : List ClaimRow} {out : List (List Nat)}
    (pass : sharedFilter table rows = some out) :
    out.flatten = markBlock table.toList (rows.map ClaimRow.candidates).flatten := by
  obtain ⟨valid,rfl⟩ := (shared_spec _ _ _).mp pass
  clear pass valid
  induction rows with
  | nil => simp [markBlock_filter]
  | cons row rest ih =>
    rw [List.map_cons,List.flatten_cons,List.map_cons,List.flatten_cons,ih]
    simp only [markBlock_filter,List.filter_append]

theorem drop_extension {ps : List Nat} {x i : Nat}
    (pass : checkIndex ps.toArray x (.drop i) = true) (extra : List Nat) :
    checkIndex (ps ++ extra).toArray x (.drop i) = true := by
  obtain ⟨p,lookup,hit⟩ := (drop_iff _ _ _).mp pass
  rw [List.getElem?_toArray] at lookup
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp lookup
  apply (drop_iff _ _ _).mpr
  exact ⟨p,by rw [List.getElem?_toArray,List.getElem?_append_left lt,lookup],hit⟩

theorem keep_extension {ps : List Nat} {x : Nat}
    (pass : checkIndex ps.toArray x .keep = true) (extra : List Nat) :
    checkIndex (ps ++ extra).toArray x .keep = true ↔ survivesBlock extra x = true := by
  rw [keep_iff,List.toList_toArray,survivesBlock] at pass
  rw [keep_iff,List.toList_toArray,survivesBlock,List.all_append,pass,Bool.true_and]
  rfl

theorem claims_extension {ps xs : List Nat} {cs : List IndexClaim}
    (pass : checkClaims ps.toArray xs cs = true) (extra : List Nat) :
    checkClaims (ps ++ extra).toArray xs cs = true ↔
      ∀ x ∈ markBlock ps xs, survivesBlock extra x = true := by
  rw [markBlock_filter]
  induction xs generalizing cs with
  | nil => cases cs <;> simp [checkClaims] at *
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [checkClaims,Bool.and_eq_true] at pass
      have bit := index_sound pass.1
      rw [List.toList_toArray] at bit
      rw [checkClaims,Bool.and_eq_true,ih pass.2,List.filter_cons,← bit]
      cases c with
      | keep => rw [keep_extension pass.1]; simp [keepBit]
      | drop i => simp [keepBit,drop_extension pass.1 extra]

theorem stable_extension {ps xs : List Nat} {cs : List IndexClaim}
    (pass : checkClaims ps.toArray xs cs = true) (extra : List Nat)
    (large : ∀ x ∈ xs, ∀ p ∈ extra, x < p*p) :
    checkClaims (ps ++ extra).toArray xs cs = true := by
  apply (claims_extension pass extra).mpr
  intro x mem
  rw [markBlock_filter] at mem
  rw [survivesBlock,List.all_eq_true]
  exact fun p hp => decide_eq_true (Or.inl (large x (List.mem_filter.mp mem).1 p hp))

theorem shared_extension {ps extra : List Nat} {rows : List ClaimRow}
    {out : List (List Nat)} (pass : sharedFilter ps.toArray rows = some out)
    (large : ∀ row ∈ rows, ∀ x ∈ row.candidates, ∀ p ∈ extra, x < p*p) :
    sharedFilter (ps ++ extra).toArray rows = some out := by
  obtain ⟨valid,rfl⟩ := (shared_spec _ _ _).mp pass
  apply (shared_spec _ _ _).mpr
  have extended : RowsValid (ps ++ extra).toArray rows :=
    fun row h => stable_extension (valid row h) extra (large row h)
  refine ⟨extended,List.map_congr_left ?_⟩
  intro row h
  have same := (claims_mask (valid row h)).symm.trans (claims_mask (extended row h))
  rw [← apply_aligned,← apply_aligned,same]

theorem invalidated_keep :
    indexedFilter #[2] [9] [.keep] = some [9] ∧
    indexedFilter #[2,3] [9] [.keep] = none := by decide

inductive ClaimFault where
  | missing
  | extra
  | invalid
  deriving DecidableEq, Repr

def faultAt (table : Array Nat) (xs : List Nat) (cs : List IndexClaim) (i : Nat) :
    Option ClaimFault :=
  match xs[i]?, cs[i]? with
  | none, none => none
  | some _, none => some .missing
  | none, some _ => some .extra
  | some x, some c => if checkIndex table x c then none else some .invalid

def diagnoseRow (table : Array Nat) : List Nat → List IndexClaim → Option (Nat × ClaimFault)
  | [], [] => none
  | _ :: _, [] => some (0,.missing)
  | [], _ :: _ => some (0,.extra)
  | x :: xs, c :: cs =>
    if checkIndex table x c then
      (diagnoseRow table xs cs).map (fun e => (e.1+1,e.2))
    else some (0,.invalid)

theorem row_clean (table : Array Nat) (xs : List Nat) (cs : List IndexClaim) :
    diagnoseRow table xs cs = none ↔ checkClaims table xs cs = true := by
  induction xs generalizing cs with
  | nil => cases cs <;> simp [diagnoseRow,checkClaims]
  | cons x xs ih =>
    cases cs with
    | nil => simp [diagnoseRow,checkClaims]
    | cons c cs =>
      cases h : checkIndex table x c <;> simp [diagnoseRow,checkClaims,h,ih]

theorem row_first {table : Array Nat} {xs : List Nat} {cs : List IndexClaim}
    {i : Nat} {f : ClaimFault} (hit : diagnoseRow table xs cs = some (i,f)) :
    faultAt table xs cs i = some f ∧ ∀ j < i, faultAt table xs cs j = none := by
  induction xs generalizing cs i f with
  | nil =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp [diagnoseRow] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨rfl,by omega⟩
  | cons x xs ih =>
    cases cs with
    | nil =>
      simp [diagnoseRow] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨rfl,by omega⟩
    | cons c cs =>
      rw [diagnoseRow] at hit
      split at hit
      next pass =>
        cases h : diagnoseRow table xs cs with
        | none => simp [h] at hit
        | some e =>
          obtain ⟨k,g⟩ := e
          simp [h] at hit
          obtain ⟨rfl,rfl⟩ := hit
          obtain ⟨atK,prior⟩ := ih h
          refine ⟨atK,?_⟩
          intro j lt
          cases j with
          | zero => simp [faultAt,pass]
          | succ t => exact prior t (by omega)
      next bad =>
        simp at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨by simp [faultAt,bad],by omega⟩

theorem clean_positions {table : Array Nat} {xs : List Nat} {cs : List IndexClaim}
    (pass : checkClaims table xs cs = true) (i : Nat) :
    faultAt table xs cs i = none := by
  induction xs generalizing cs i with
  | nil =>
    cases cs with
    | nil => simp [faultAt]
    | cons => contradiction
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [checkClaims,Bool.and_eq_true] at pass
      cases i with
      | zero => simp [faultAt,pass.1]
      | succ j => exact ih pass.2 j

theorem row_first_iff (table : Array Nat) (xs : List Nat) (cs : List IndexClaim)
    (i : Nat) (f : ClaimFault) :
    diagnoseRow table xs cs = some (i,f) ↔
      faultAt table xs cs i = some f ∧ ∀ j < i, faultAt table xs cs j = none := by
  refine ⟨row_first,?_⟩
  rintro ⟨bad,prior⟩
  cases h : diagnoseRow table xs cs with
  | none =>
    rw [clean_positions ((row_clean _ _ _).mp h) i] at bad
    contradiction
  | some e =>
    obtain ⟨k,g⟩ := e
    obtain ⟨atK,early⟩ := row_first h
    rcases Nat.lt_trichotomy k i with lt | eq | gt
    · rw [prior k lt] at atK
      contradiction
    · subst k
      rw [bad] at atK
      rw [Option.some.inj atK]
    · rw [early i gt] at bad
      contradiction

def diagnoseBatch (table : Array Nat) : List ClaimRow → Option (Nat × Nat × ClaimFault)
  | [] => none
  | row :: rest =>
    match diagnoseRow table row.candidates row.claims with
    | some e => some (0,e)
    | none => (diagnoseBatch table rest).map (fun e => (e.1+1,e.2))

theorem batch_clean (table : Array Nat) (rows : List ClaimRow) :
    diagnoseBatch table rows = none ↔ RowsValid table rows := by
  induction rows with
  | nil => simp [diagnoseBatch,RowsValid]
  | cons row rest ih =>
    rw [diagnoseBatch]
    cases h : diagnoseRow table row.candidates row.claims with
    | none =>
      have valid := (row_clean _ _ _).mp h
      unfold RowsValid at *
      simp [ih,valid]
    | some e =>
      have bad : checkClaims table row.candidates row.claims ≠ true := by
        intro valid
        rw [(row_clean _ _ _).mpr valid] at h
        contradiction
      simp [RowsValid,bad]

theorem batch_first {table : Array Nat} {rows : List ClaimRow} {r i : Nat}
    {f : ClaimFault} (hit : diagnoseBatch table rows = some (r,i,f)) :
    (∃ row, rows[r]? = some row ∧ faultAt table row.candidates row.claims i = some f ∧
      ∀ j < i, faultAt table row.candidates row.claims j = none) ∧
    ∀ k < r, ∀ prev, rows[k]? = some prev →
      checkClaims table prev.candidates prev.claims = true := by
  induction rows generalizing r with
  | nil => contradiction
  | cons row rest ih =>
    rw [diagnoseBatch] at hit
    cases h : diagnoseRow table row.candidates row.claims with
    | some e =>
      simp [h] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨⟨row,rfl,row_first h⟩,by omega⟩
    | none =>
      cases t : diagnoseBatch table rest with
      | none => simp [h,t] at hit
      | some e =>
        obtain ⟨k,j,g⟩ := e
        simp [h,t] at hit
        obtain ⟨rfl,rfl,rfl⟩ := hit
        obtain ⟨bad,earlier⟩ := ih t
        refine ⟨bad,?_⟩
        intro idx lt prev mem
        cases idx with
        | zero =>
          simp at mem
          subst prev
          exact (row_clean _ _ _).mp h
        | succ a => exact earlier a (by omega) prev mem

theorem batch_failure (table : Array Nat) (rows : List ClaimRow) :
    (diagnoseBatch table rows).isSome = true ↔ sharedFilter table rows = none := by
  cases h : diagnoseBatch table rows with
  | none =>
    have pass := (batch_clean _ _).mp h
    have result := (shared_spec table rows _).mpr ⟨pass,rfl⟩
    rw [result]
    simp
  | some e =>
    cases eq : sharedFilter table rows with
    | none => simp
    | some out =>
      have pass := ((shared_spec _ _ _).mp eq).1
      rw [(batch_clean _ _).mpr pass] at h
      contradiction

theorem certified_clean (ps : List Nat) (rows : List (List Nat)) :
    diagnoseBatch ps.toArray (certifyRows ps rows) = none :=
  (batch_clean _ _).mpr (((shared_spec _ _ _).mp (shared_complete ps rows)).1)

theorem valid_prefix {table : Array Nat} {rows : List ClaimRow} {r i : Nat}
    {f : ClaimFault} (hit : diagnoseBatch table rows = some (r,i,f)) :
    RowsValid table (rows.take r) := by
  intro row mem
  obtain ⟨k,eq⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at eq
  split at eq
  next lt => exact (batch_first hit).2 k lt row eq
  next => contradiction

theorem prefix_length {table : Array Nat} {rows : List ClaimRow} {r i : Nat}
    {f : ClaimFault} (hit : diagnoseBatch table rows = some (r,i,f)) :
    (rows.take r).length = r := by
  obtain ⟨row,mem,_⟩ := (batch_first hit).1
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp mem
  rw [List.length_take,Nat.min_eq_left (by omega)]

def replay (rows : List ClaimRow) :=
  rows.map (fun row => applyMask (row.claims.map keepBit) row.candidates)

theorem replay_valid {table : Array Nat} {rows : List ClaimRow}
    (valid : RowsValid table rows) : sharedFilter table rows = some (replay rows) := by
  apply (shared_spec _ _ _).mpr
  refine ⟨valid,List.map_congr_left ?_⟩
  intro row mem
  rw [claims_mask (valid row mem),apply_aligned]

structure Checkpoint (table : Array Nat) (prefixRows : List ClaimRow) where
  output : List (List Nat)
  verified : sharedFilter table prefixRows = some output

def beforeFailure {table : Array Nat} {rows : List ClaimRow} {r i : Nat}
    {f : ClaimFault} (hit : diagnoseBatch table rows = some (r,i,f)) :
    Checkpoint table (rows.take r) :=
  ⟨replay (rows.take r),replay_valid (valid_prefix hit)⟩

def resumeBatch {table : Array Nat} {prior : List ClaimRow}
    (saved : Checkpoint table prior) (suffixRows : List ClaimRow) :=
  (sharedFilter table suffixRows).map (fun ys => saved.output ++ ys)

theorem resumeBatch_eq {table : Array Nat} {prior : List ClaimRow}
    (saved : Checkpoint table prior) (suffixRows : List ClaimRow) :
    resumeBatch saved suffixRows = sharedFilter table (prior ++ suffixRows) := by
  unfold resumeBatch
  cases h : sharedFilter table suffixRows with
  | some ys => exact (shared_append table _ _ saved.verified h).symm
  | none =>
    cases all : sharedFilter table (prior ++ suffixRows) with
    | none => rfl
    | some out =>
      have valid := ((shared_spec _ _ _).mp all).1
      have tail : RowsValid table suffixRows :=
        fun row mem => valid row (List.mem_append.mpr (Or.inr mem))
      rw [replay_valid tail] at h
      contradiction

theorem corrected_batch {table : Array Nat} {oldRows newRows : List ClaimRow}
    {r i : Nat} {f : ClaimFault} (hit : diagnoseBatch table oldRows = some (r,i,f))
    (same : newRows.take r = oldRows.take r) :
    resumeBatch (beforeFailure hit) (newRows.drop r) = sharedFilter table newRows := by
  rw [resumeBatch_eq,← same,List.take_append_drop]

def shiftFault (offset : Nat) (e : Nat × Nat × ClaimFault) :=
  (offset+e.1,e.2)

theorem diagnose_append {table : Array Nat} {prior : List ClaimRow}
    (valid : RowsValid table prior) (suffixRows : List ClaimRow) :
    diagnoseBatch table (prior ++ suffixRows) =
      (diagnoseBatch table suffixRows).map (shiftFault prior.length) := by
  induction prior with
  | nil =>
    cases h : diagnoseBatch table suffixRows <;> simp [shiftFault,h]
  | cons row rest ih =>
    have pass := (row_clean _ _ _).mpr (valid row List.mem_cons_self)
    have tail : RowsValid table rest :=
      fun x hx => valid x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append,diagnoseBatch,pass,ih tail]
    cases h : diagnoseBatch table suffixRows <;>
      simp [shiftFault,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem corrected_diagnostic {table : Array Nat} {oldRows newRows : List ClaimRow}
    {r i : Nat} {f : ClaimFault} (hit : diagnoseBatch table oldRows = some (r,i,f))
    (same : newRows.take r = oldRows.take r) :
    diagnoseBatch table newRows =
      (diagnoseBatch table (newRows.drop r)).map (shiftFault r) := by
  have eq := diagnose_append (valid_prefix hit) (newRows.drop r)
  rw [prefix_length hit,← same,List.take_append_drop] at eq
  exact eq

structure SavedBatch (table : Array Nat) where
  prior : List ClaimRow
  saved : Checkpoint table prior

def saveProgress (table : Array Nat) (rows : List ClaimRow) : SavedBatch table :=
  match h : diagnoseBatch table rows with
  | none => ⟨rows,⟨replay rows,replay_valid ((batch_clean _ _).mp h)⟩⟩
  | some (r,_,_) => ⟨rows.take r,beforeFailure h⟩

theorem saved_failed {table : Array Nat} {rows : List ClaimRow}
    {r i : Nat} {f : ClaimFault} (hit : diagnoseBatch table rows = some (r,i,f)) :
    (saveProgress table rows).prior = rows.take r := by
  unfold saveProgress
  split
  next h => rw [hit] at h; contradiction
  next a b g h =>
    rw [hit] at h
    have eq := congrArg Prod.fst (Option.some.inj h)
    change r = a at eq
    subst a
    rfl

theorem saved_clean {table : Array Nat} {rows : List ClaimRow}
    (pass : RowsValid table rows) : (saveProgress table rows).prior = rows := by
  unfold saveProgress
  split
  next => rfl
  next h =>
    rw [(batch_clean _ _).mpr pass] at h
    contradiction

def continueWith {table : Array Nat} (state : SavedBatch table) (rest : List ClaimRow) :=
  resumeBatch state.saved rest

theorem continueWith_spec {table : Array Nat} (state : SavedBatch table)
    (rest : List ClaimRow) :
    continueWith state rest = sharedFilter table (state.prior ++ rest) :=
  resumeBatch_eq state.saved rest

theorem saved_repair {table : Array Nat} {oldRows newRows : List ClaimRow}
    {r i : Nat} {f : ClaimFault} (hit : diagnoseBatch table oldRows = some (r,i,f))
    (same : newRows.take r = oldRows.take r) :
    continueWith (saveProgress table oldRows) (newRows.drop r) = sharedFilter table newRows := by
  rw [continueWith_spec,saved_failed hit,← same,List.take_append_drop]

section PartialRows

variable {table : Array Nat} {xs : List Nat} {cs : List IndexClaim}
  {i : Nat} {f : ClaimFault}

theorem verified_part (hit : diagnoseRow table xs cs = some (i,f)) :
    checkClaims table (xs.take i) (cs.take i) = true ∧ (xs.take i).length = i := by
  induction xs generalizing cs i with
  | nil =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp [diagnoseRow] at hit
      simp [← hit.1,checkClaims]
  | cons x xs ih =>
    cases cs with
    | nil =>
      simp [diagnoseRow] at hit
      simp [← hit.1,checkClaims]
    | cons c cs =>
      rw [diagnoseRow] at hit
      split at hit
      next pass =>
        cases h : diagnoseRow table xs cs with
        | none => simp [h] at hit
        | some e =>
          obtain ⟨j,g⟩ := e
          simp [h] at hit
          obtain ⟨rfl,rfl⟩ := hit
          obtain ⟨ok,len⟩ := ih h
          simp [checkClaims,pass,ok,len]
      next bad =>
        simp at hit
        simp [← hit.1,checkClaims]

theorem check_after_prefix (ok : checkClaims table xs cs = true)
    (ys : List Nat) (ds : List IndexClaim) :
    checkClaims table (xs ++ ys) (cs ++ ds) = checkClaims table ys ds := by
  induction xs generalizing cs with
  | nil => cases cs with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [checkClaims,Bool.and_eq_true] at ok
      rw [List.cons_append,List.cons_append,checkClaims,ok.1,Bool.true_and,ih ok.2]

def shiftPosition (offset : Nat) (e : Nat × ClaimFault) := (offset+e.1,e.2)

theorem diagnose_after_prefix (ok : checkClaims table xs cs = true)
    (ys : List Nat) (ds : List IndexClaim) :
    diagnoseRow table (xs ++ ys) (cs ++ ds) =
      (diagnoseRow table ys ds).map (shiftPosition xs.length) := by
  induction xs generalizing cs with
  | nil =>
    cases cs with
    | nil => cases h : diagnoseRow table ys ds <;> simp [h,shiftPosition]
    | cons => contradiction
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [checkClaims,Bool.and_eq_true] at ok
      rw [List.cons_append,List.cons_append,diagnoseRow,if_pos ok.1,ih ok.2]
      cases h : diagnoseRow table ys ds <;>
        simp [shiftPosition,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

structure RowCheckpoint (table : Array Nat) where
  inputs : List Nat
  claims : List IndexClaim
  output : List Nat
  certified : indexedFilter table inputs claims = some output

def checkpointOfValid (ok : checkClaims table xs cs = true) : RowCheckpoint table :=
  ⟨xs,cs,applyMask (cs.map keepBit) xs,by rw [indexedFilter,if_pos ok]⟩

def saveRow (table : Array Nat) (xs : List Nat) (cs : List IndexClaim) : RowCheckpoint table :=
  match h : diagnoseRow table xs cs with
  | none => checkpointOfValid ((row_clean _ _ _).mp h)
  | some (_,_) => checkpointOfValid (verified_part h).1

def resumeRow (state : RowCheckpoint table) (ys : List Nat) (ds : List IndexClaim) :=
  (indexedFilter table ys ds).map (fun zs => state.output ++ zs)

theorem resumeRow_eq (state : RowCheckpoint table) (ys : List Nat) (ds : List IndexClaim) :
    resumeRow state ys ds =
      indexedFilter table (state.inputs ++ ys) (state.claims ++ ds) := by
  obtain ⟨ok,out⟩ := (indexed_spec _ _ _ _).mp state.certified
  unfold resumeRow
  cases h : indexedFilter table ys ds with
  | none =>
    have bad : checkClaims table ys ds ≠ true := by
      intro pass
      rw [indexedFilter,if_pos pass] at h
      contradiction
    rw [indexedFilter,check_after_prefix ok,if_neg bad]
    rfl
  | some zs =>
    obtain ⟨pass,eq⟩ := (indexed_spec _ _ _ _).mp h
    apply Eq.symm
    apply (indexed_spec _ _ _ _).mpr
    rw [check_after_prefix ok,eq,out]
    simp only [pass,markBlock_filter,List.filter_append,and_self]

theorem saveRow_failed (hit : diagnoseRow table xs cs = some (i,f)) :
    (saveRow table xs cs).inputs = xs.take i ∧
    (saveRow table xs cs).claims = cs.take i := by
  unfold saveRow
  split
  next h => rw [hit] at h; contradiction
  next j g h =>
    rw [hit] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl,rfl⟩

theorem repaired_row (hit : diagnoseRow table xs cs = some (i,f))
    {ys : List Nat} {ds : List IndexClaim}
    (values : ys.take i = xs.take i) (claims : ds.take i = cs.take i) :
    resumeRow (saveRow table xs cs) (ys.drop i) (ds.drop i) = indexedFilter table ys ds := by
  obtain ⟨a,b⟩ := saveRow_failed hit
  rw [resumeRow_eq,a,b,← values,← claims,List.take_append_drop,List.take_append_drop]

theorem repaired_position (hit : diagnoseRow table xs cs = some (i,f))
    {ys : List Nat} {ds : List IndexClaim}
    (values : ys.take i = xs.take i) (claims : ds.take i = cs.take i) :
    diagnoseRow table ys ds =
      (diagnoseRow table (ys.drop i) (ds.drop i)).map (shiftPosition i) := by
  obtain ⟨ok,len⟩ := verified_part hit
  have eq := diagnose_after_prefix ok (ys.drop i) (ds.drop i)
  rw [len,← values,← claims,List.take_append_drop,List.take_append_drop] at eq
  exact eq

def resumePartialBatch {prior : List ClaimRow} (saved : Checkpoint table prior)
    (state : RowCheckpoint table) (ys : List Nat) (ds : List IndexClaim)
    (rest : List ClaimRow) : Option (List (List Nat)) := do
  let row ← resumeRow state ys ds
  let tail ← sharedFilter table rest
  return saved.output ++ (row :: tail)

theorem resumePartialBatch_eq {prior : List ClaimRow} (saved : Checkpoint table prior)
    (state : RowCheckpoint table) (ys : List Nat) (ds : List IndexClaim)
    (rest : List ClaimRow) :
    resumePartialBatch saved state ys ds rest =
      sharedFilter table (prior ++ ⟨state.inputs ++ ys,state.claims ++ ds⟩ :: rest) := by
  rw [← resumeBatch_eq saved,resumePartialBatch,resumeRow_eq,resumeBatch]
  unfold sharedFilter
  rw [List.mapM_cons]
  cases indexedFilter table (state.inputs ++ ys) (state.claims ++ ds) <;>
    cases rest.mapM (fun row => indexedFilter table row.candidates row.claims) <;> rfl

theorem repair_inside_batch {prior : List ClaimRow} (saved : Checkpoint table prior)
    (hit : diagnoseRow table xs cs = some (i,f))
    {ys : List Nat} {ds : List IndexClaim} (values : ys.take i = xs.take i)
    (claims : ds.take i = cs.take i) (rest : List ClaimRow) :
    resumePartialBatch saved (saveRow table xs cs) (ys.drop i) (ds.drop i) rest =
      sharedFilter table (prior ++ ⟨ys,ds⟩ :: rest) := by
  obtain ⟨a,b⟩ := saveRow_failed hit
  rw [resumePartialBatch_eq,a,b,← values,← claims,List.take_append_drop,List.take_append_drop]

theorem checkpoint_valid (a : RowCheckpoint table) :
    checkClaims table a.inputs a.claims = true :=
  ((indexed_spec _ _ _ _).mp a.certified).1

theorem checkpoint_ext {a b : RowCheckpoint table} (inputs : a.inputs = b.inputs)
    (claims : a.claims = b.claims) : a = b := by
  have eq := a.certified
  rw [inputs,claims,b.certified] at eq
  have output := Option.some.inj eq
  cases a
  cases b
  simp only at inputs claims output
  subst_vars
  rfl

def joinRows (a b : RowCheckpoint table) : RowCheckpoint table where
  inputs := a.inputs ++ b.inputs
  claims := a.claims ++ b.claims
  output := a.output ++ b.output
  certified := by
    rw [← resumeRow_eq,resumeRow,b.certified]
    rfl

theorem join_assoc (a b c : RowCheckpoint table) :
    joinRows (joinRows a b) c = joinRows a (joinRows b c) := by
  apply checkpoint_ext <;> simp [joinRows,List.append_assoc]

def emptyRow (table : Array Nat) : RowCheckpoint table :=
  ⟨[],[],[],rfl⟩

theorem join_empty (a : RowCheckpoint table) :
    joinRows a (emptyRow table) = a ∧ joinRows (emptyRow table) a = a := by
  constructor <;> apply checkpoint_ext <;> simp [joinRows,emptyRow]

theorem saveRow_clean (pass : checkClaims table xs cs = true) :
    (saveRow table xs cs).inputs = xs ∧ (saveRow table xs cs).claims = cs := by
  unfold saveRow
  split
  next => exact ⟨rfl,rfl⟩
  next h => rw [(row_clean _ _ _).mpr pass] at h; contradiction

def extendRow (a : RowCheckpoint table) (ys : List Nat) (ds : List IndexClaim) :=
  joinRows a (saveRow table ys ds)

theorem extendRow_eq (a : RowCheckpoint table) (ys : List Nat) (ds : List IndexClaim) :
    extendRow a ys ds = saveRow table (a.inputs ++ ys) (a.claims ++ ds) := by
  have ok := checkpoint_valid a
  cases h : diagnoseRow table ys ds with
  | none =>
    have pass := (row_clean _ _ _).mp h
    obtain ⟨x,y⟩ := saveRow_clean pass
    obtain ⟨u,v⟩ := saveRow_clean ((check_after_prefix ok ys ds).trans pass)
    apply checkpoint_ext
    · exact (congrArg (a.inputs ++ ·) x).trans u.symm
    · exact (congrArg (a.claims ++ ·) y).trans v.symm
  | some e =>
    obtain ⟨j,g⟩ := e
    have diag := diagnose_after_prefix ok ys ds
    rw [h] at diag
    have hit : diagnoseRow table (a.inputs ++ ys) (a.claims ++ ds) =
        some (a.inputs.length+j,g) := diag
    obtain ⟨x,y⟩ := saveRow_failed h
    obtain ⟨u,v⟩ := saveRow_failed hit
    rw [List.take_append] at u
    rw [← claims_length ok,List.take_append] at v
    apply checkpoint_ext
    · exact (congrArg (a.inputs ++ ·) x).trans u.symm
    · exact (congrArg (a.claims ++ ·) y).trans v.symm

theorem extendRow_progress (a : RowCheckpoint table)
    (hit : diagnoseRow table xs cs = some (i,f)) :
    (extendRow a xs cs).inputs.length = a.inputs.length + i ∧
    diagnoseRow table (a.inputs ++ xs) (a.claims ++ cs) = some (a.inputs.length+i,f) := by
  constructor
  · change (a.inputs ++ (saveRow table xs cs).inputs).length = _
    rw [List.length_append,(saveRow_failed hit).1,(verified_part hit).2]
  · rw [diagnose_after_prefix (checkpoint_valid a),hit]
    rfl

theorem immediate_failure (a : RowCheckpoint table)
    (hit : diagnoseRow table xs cs = some (0,f)) : extendRow a xs cs = a := by
  obtain ⟨x,y⟩ := saveRow_failed hit
  apply checkpoint_ext <;> simp [extendRow,joinRows,x,y]

def repairSequence (state : RowCheckpoint table) : List ClaimRow → RowCheckpoint table
  | [] => state
  | attempt :: rest =>
    repairSequence (extendRow state attempt.candidates attempt.claims) rest

def acceptedParts (table : Array Nat) (attempts : List ClaimRow) :=
  attempts.map (fun row => saveRow table row.candidates row.claims)

theorem repair_sequence_append (state : RowCheckpoint table) (left right : List ClaimRow) :
    repairSequence state (left ++ right) = repairSequence (repairSequence state left) right := by
  induction left generalizing state with
  | nil => rfl
  | cons row rest ih => rw [List.cons_append,repairSequence,repairSequence,ih]

theorem repair_sequence_spec (state : RowCheckpoint table) (attempts : List ClaimRow) :
    let parts := acceptedParts table attempts
    let finalState := repairSequence state attempts
    finalState.inputs = state.inputs ++ (parts.map RowCheckpoint.inputs).flatten ∧
    finalState.claims = state.claims ++ (parts.map RowCheckpoint.claims).flatten ∧
    finalState.output = state.output ++ (parts.map RowCheckpoint.output).flatten := by
  induction attempts generalizing state with
  | nil => simp [repairSequence,acceptedParts]
  | cons row rest ih =>
    have step := ih (extendRow state row.candidates row.claims)
    obtain ⟨a,b,c⟩ := step
    simp only [repairSequence,acceptedParts,List.map_cons,List.flatten_cons]
    rw [a,b,c]
    simp [extendRow,joinRows,acceptedParts,List.append_assoc]

theorem sequence_verified (state : RowCheckpoint table) (attempts : List ClaimRow) :
    let parts := acceptedParts table attempts
    indexedFilter table (state.inputs ++ (parts.map RowCheckpoint.inputs).flatten)
      (state.claims ++ (parts.map RowCheckpoint.claims).flatten) =
      some (state.output ++ (parts.map RowCheckpoint.output).flatten) := by
  obtain ⟨a,b,c⟩ := repair_sequence_spec state attempts
  have proof := (repairSequence state attempts).certified
  rw [a,b,c] at proof
  exact proof

theorem sequence_monotone (state : RowCheckpoint table) (attempts : List ClaimRow) :
    state.inputs.length ≤ (repairSequence state attempts).inputs.length ∧
    state.output.length ≤ (repairSequence state attempts).output.length := by
  obtain ⟨a,_,c⟩ := repair_sequence_spec state attempts
  rw [a,c,List.length_append,List.length_append]
  omega

abbrev RepairLog (table : Array Nat) := List (RowCheckpoint table)

def flattenLog (log : RepairLog table) : RowCheckpoint table :=
  log.foldl (fun acc piece => joinRows piece acc) (emptyRow table)

theorem fold_suffix (log : RepairLog table) (suffixRow : RowCheckpoint table) :
    log.foldl (fun acc piece => joinRows piece acc) suffixRow =
      joinRows (flattenLog log) suffixRow := by
  induction log generalizing suffixRow with
  | nil => exact (join_empty suffixRow).2.symm
  | cons piece rest ih =>
    rw [List.foldl_cons,ih]
    have eq : flattenLog (piece :: rest) = joinRows (flattenLog rest) piece := by
      unfold flattenLog
      rw [List.foldl_cons,(join_empty piece).1]
      exact ih piece
    rw [eq,join_assoc]

theorem flatten_cons (piece : RowCheckpoint table) (log : RepairLog table) :
    flattenLog (piece :: log) = joinRows (flattenLog log) piece := by
  unfold flattenLog
  rw [List.foldl_cons,(join_empty piece).1]
  exact fold_suffix log piece

def recordPart (log : RepairLog table) (row : ClaimRow) : RepairLog table :=
  let part := saveRow table row.candidates row.claims
  if part.inputs.isEmpty then log else part :: log

theorem empty_checkpoint (part : RowCheckpoint table) (empty : part.inputs = []) :
    part = emptyRow table := by
  have eq := claims_length (checkpoint_valid part)
  rw [empty,List.length_nil] at eq
  exact checkpoint_ext empty (List.eq_nil_of_length_eq_zero eq)

theorem record_correct (log : RepairLog table) (row : ClaimRow) :
    flattenLog (recordPart log row) =
      extendRow (flattenLog log) row.candidates row.claims := by
  unfold recordPart extendRow
  dsimp only
  split
  next h =>
    have empty := empty_checkpoint _ (List.isEmpty_iff.mp h)
    rw [empty,(join_empty _).1]
  next => exact flatten_cons _ _

def logRepairs (log : RepairLog table) (attempts : List ClaimRow) :=
  attempts.foldl recordPart log

theorem log_equivalent (log : RepairLog table) (attempts : List ClaimRow) :
    flattenLog (logRepairs log attempts) = repairSequence (flattenLog log) attempts := by
  induction attempts generalizing log with
  | nil => rfl
  | cons row rest ih =>
    change flattenLog (logRepairs (recordPart log row) rest) = _
    rw [ih,record_correct,repairSequence]

theorem log_append (log : RepairLog table) (as bs : List ClaimRow) :
    logRepairs log (as ++ bs) = logRepairs (logRepairs log as) bs := by
  exact List.foldl_append

theorem log_bound (log : RepairLog table) (attempts : List ClaimRow) :
    (logRepairs log attempts).length ≤ log.length + attempts.length := by
  induction attempts generalizing log with
  | nil => simp [logRepairs]
  | cons row rest ih =>
    change (logRepairs (recordPart log row) rest).length ≤ _
    have bound := ih (recordPart log row)
    have step : (recordPart log row).length ≤ log.length + 1 := by
      unfold recordPart
      dsimp only
      split <;> simp
    rw [List.length_cons]
    omega

theorem log_failed_first (log : RepairLog table)
    (hit : diagnoseRow table xs cs = some (0,f)) :
    recordPart log ⟨xs,cs⟩ = log := by
  simp [recordPart,(saveRow_failed hit).1]

theorem log_nonempty_tail (log : RepairLog table) (row : ClaimRow)
    (accepted : (saveRow table row.candidates row.claims).inputs ≠ []) :
    (recordPart log row).tail = log := by
  simp [recordPart,List.isEmpty_iff,accepted]

def payloadSize (part : RowCheckpoint table) : Nat :=
  part.inputs.length + part.claims.length + part.output.length

theorem payload_join (a b : RowCheckpoint table) :
    payloadSize (joinRows a b) = payloadSize a + payloadSize b := by
  simp only [payloadSize,joinRows,List.length_append]
  omega

theorem payload_bounds (a : RowCheckpoint table) :
    2*a.inputs.length ≤ payloadSize a ∧ payloadSize a ≤ 3*a.inputs.length := by
  have eq := claims_length (checkpoint_valid a)
  have out := ((indexed_spec _ _ _ _).mp a.certified).2
  rw [markBlock_filter] at out
  have le : a.output.length ≤ a.inputs.length := by
    rw [out]
    exact List.length_filter_le _ _
  unfold payloadSize
  omega

def flattenWork (log : RepairLog table) : Nat :=
  (log.map payloadSize).sum

theorem flatten_work_exact (log : RepairLog table) :
    flattenWork log = payloadSize (flattenLog log) := by
  induction log with
  | nil => rfl
  | cons piece rest ih =>
    rw [flatten_cons,payload_join,← ih,flattenWork,List.map_cons,List.sum_cons,Nat.add_comm]
    rfl

theorem flatten_linear (log : RepairLog table) :
    flattenWork log ≤ 3*(flattenLog log).inputs.length := by
  rw [flatten_work_exact]
  exact (payload_bounds _).2

def prefixWork (initial : Nat) : List Nat → Nat
  | [] => 0
  | size :: more => initial + prefixWork (initial+size) more

theorem prefix_shift (initial extra : Nat) (sizes : List Nat) :
    prefixWork (initial+extra) sizes = prefixWork initial sizes + sizes.length * extra := by
  induction sizes generalizing initial with
  | nil => simp [prefixWork]
  | cons size rest ih =>
    rw [prefixWork,prefixWork,show initial+extra+size = initial+size+extra by omega,
      ih,List.length_cons,Nat.succ_mul]
    omega

theorem equal_piece_work (n size : Nat) :
    2 * prefixWork 0 (List.replicate n size) + n*size = n*n*size := by
  induction n with
  | zero => simp [prefixWork]
  | succ k ih =>
    rw [List.replicate_succ,prefixWork,prefix_shift,List.length_replicate]
    rw [Nat.succ_mul k size,Nat.succ_mul k (k+1),Nat.mul_succ k k,
        Nat.add_mul,Nat.add_mul,Nat.succ_mul k size]
    omega

theorem log_replicate (piece : RowCheckpoint table) (n : Nat) :
    flattenWork (List.replicate n piece) = n * payloadSize piece := by
  induction n with
  | zero => simp [flattenWork]
  | succ k ih =>
    rw [List.replicate_succ,flattenWork,List.map_cons,List.sum_cons,Nat.succ_mul]
    exact (congrArg (payloadSize piece + ·) ih).trans (Nat.add_comm _ _)

theorem take_valid (ok : checkClaims table xs cs = true) (n : Nat) :
    checkClaims table (xs.take n) (cs.take n) = true := by
  induction xs generalizing cs n with
  | nil => cases cs <;> simp_all [checkClaims]
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkClaims] at ok
    | cons c cs =>
      simp only [checkClaims,Bool.and_eq_true] at ok
      cases n with
      | zero => rfl
      | succ k => simp [checkClaims,ok.1,ih ok.2 k]

def trimRow (a : RowCheckpoint table) (n : Nat) :=
  checkpointOfValid (take_valid (checkpoint_valid a) n)

theorem trim_inputs (a : RowCheckpoint table) (n : Nat) :
    (trimRow a n).inputs = a.inputs.take n := rfl

theorem trim_claims (a : RowCheckpoint table) (n : Nat) :
    (trimRow a n).claims = a.claims.take n := rfl

theorem trim_twice (a : RowCheckpoint table) (m n : Nat) :
    trimRow (trimRow a m) n = trimRow a (min n m) := by
  apply checkpoint_ext <;> simp [trim_inputs,trim_claims,List.take_take,Nat.min_comm]

theorem trim_full (a : RowCheckpoint table) {n : Nat} (h : a.inputs.length ≤ n) :
    trimRow a n = a := by
  apply checkpoint_ext
  · exact List.take_of_length_le h
  · rw [trim_claims]
    apply List.take_of_length_le; rw [claims_length (checkpoint_valid a)]; exact h

theorem trim_restore (a : RowCheckpoint table) (n : Nat) :
    resumeRow (trimRow a n) (a.inputs.drop n) (a.claims.drop n) = some a.output := by
  rw [resumeRow_eq,trim_inputs,trim_claims,List.take_append_drop,List.take_append_drop]
  exact a.certified

theorem trim_older (a b : RowCheckpoint table) {n : Nat} (h : n ≤ a.inputs.length) :
    trimRow (joinRows a b) n = trimRow a n := by
  apply checkpoint_ext
  · exact List.take_append_of_le_length h
  · have hc := claims_length (checkpoint_valid a)
    simp only [trim_claims,joinRows]
    exact List.take_append_of_le_length (by omega)

theorem trim_newer (a b : RowCheckpoint table) (k : Nat) :
    trimRow (joinRows a b) (a.inputs.length + k) = joinRows a (trimRow b k) := by
  apply checkpoint_ext
  · exact List.take_append k
  · rw [trim_claims,← claims_length (checkpoint_valid a)]
    exact List.take_append k

def dropNewest : RepairLog table → Nat → RepairLog table
  | [], _ => []
  | p :: rest, k =>
    if k < p.inputs.length then trimRow p (p.inputs.length-k) :: rest
    else dropNewest rest (k-p.inputs.length)

theorem dropNewest_spec (log : RepairLog table) (k : Nat) :
    flattenLog (dropNewest log k) =
      trimRow (flattenLog log) ((flattenLog log).inputs.length-k) := by
  induction log generalizing k with
  | nil => rw [dropNewest,trim_full _ (Nat.zero_le _ : 0 ≤ _)]
  | cons p rest ih =>
    rw [dropNewest,flatten_cons]
    have len : (joinRows (flattenLog rest) p).inputs.length =
        (flattenLog rest).inputs.length + p.inputs.length := List.length_append
    rw [len]
    split
    · rw [flatten_cons,← trim_newer]
      congr 1
      omega
    · rw [ih,trim_older _ _ (by omega)]
      congr 1
      omega

def logSize (log : RepairLog table) :=
  log.foldl (fun n p => n + p.inputs.length) 0

theorem logSize_spec (log : RepairLog table) :
    logSize log = (flattenLog log).inputs.length := by
  suffices ∀ n : Nat, log.foldl (fun s p => s + p.inputs.length) n =
      n + (flattenLog log).inputs.length by simpa [logSize] using this 0
  induction log with
  | nil => intro n; rfl
  | cons p rest ih =>
    intro n
    rw [List.foldl_cons,ih,flatten_cons]
    simp only [joinRows,List.length_append]
    omega

def rollback (log : RepairLog table) (n : Nat) :=
  dropNewest log (logSize log - n)

theorem rollback_spec (log : RepairLog table) (n : Nat) :
    flattenLog (rollback log n) = trimRow (flattenLog log) n := by
  rw [rollback,dropNewest_spec,logSize_spec]
  by_cases h : n ≤ (flattenLog log).inputs.length
  · rw [Nat.sub_sub_self h]
  · rw [trim_full _ (by omega),trim_full _ (by omega)]

theorem rollback_twice (log : RepairLog table) (m n : Nat) :
    flattenLog (rollback (rollback log m) n) = flattenLog (rollback log (min n m)) := by
  rw [rollback_spec,rollback_spec,rollback_spec,trim_twice]

theorem rollback_restore (log : RepairLog table) (n : Nat) :
    resumeRow (flattenLog (rollback log n)) ((flattenLog log).inputs.drop n)
      ((flattenLog log).claims.drop n) = some (flattenLog log).output := by
  rw [rollback_spec,trim_restore]

end PartialRows
end Primes

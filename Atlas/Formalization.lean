inductive Formula where
  | atom (n : Nat)
  | conj (p q : Formula)

namespace Formula

def eval (v : Nat → Bool) : Formula → Bool
  | atom i => v i
  | conj p q => eval v p && eval v q

def atoms : Formula → List Nat
  | atom i => [i]
  | conj p q => atoms p ++ atoms q

theorem correct (v : Nat → Bool) (p : Formula) :
    p.eval v = p.atoms.all v := by
  induction p with
  | atom => simp [eval, atoms]
  | conj p q hp hq => simp [eval, atoms, hp, hq]


def compact : List Nat → List Nat
  | [] => []
  | i :: is => if i ∈ is then compact is else i :: compact is

theorem mem_compact (i : Nat) (xs : List Nat) : i ∈ compact xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [compact]
  | cons j xs ih =>
    rw [compact]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr, fun t => t.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

theorem compact_nodup (xs : List Nat) : (compact xs).Nodup := by
  induction xs with
  | nil => simp [compact]
  | cons j xs ih =>
    rw [compact]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun m => h ((mem_compact j xs).mp m), ih⟩

theorem compact_fixed {xs : List Nat} (h : xs.Nodup) : compact xs = xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rw [compact,if_neg fresh,ih tail]

theorem compact_idempotent (xs : List Nat) : compact (compact xs) = compact xs :=
  compact_fixed (compact_nodup xs)

theorem compact_correct (v : Nat → Bool) (p : Formula) :
    p.eval v = (compact p.atoms).all v := by
  apply Bool.eq_iff_iff.mpr
  simp only [correct, List.all_eq_true, mem_compact]

def Entails (p q : Formula) : Prop :=
  ∀ v, p.eval v = true → q.eval v = true

def leastModel (p : Formula) (i : Nat) : Bool := decide (i ∈ p.atoms)

theorem least_satisfies (p : Formula) : p.eval p.leastModel = true := by
  simp [correct,List.all_eq_true,leastModel]

theorem entails_iff (p q : Formula) : Entails p q ↔ q.atoms ⊆ p.atoms := by
  constructor
  · intro h i hi
    have test := h p.leastModel (least_satisfies p)
    rw [correct,List.all_eq_true] at test
    exact of_decide_eq_true (test i hi)
  · intro sub v ok
    rw [correct,List.all_eq_true] at ok ⊢
    exact fun i hi => ok i (sub hi)

theorem single_test (p q : Formula) :
    Entails p q ↔ q.eval p.leastModel = true := by
  rw [entails_iff,correct,List.all_eq_true]
  exact ⟨fun sub i hi => decide_eq_true (sub hi),
    fun h i hi => of_decide_eq_true (h i hi)⟩

theorem equivalent_iff (p q : Formula) :
    (∀ v, p.eval v = q.eval v) ↔ (∀ i, i ∈ p.atoms ↔ i ∈ q.atoms) := by
  constructor
  · intro eq i
    have pq : Entails p q := fun v h => (eq v).symm.trans h
    have qp : Entails q p := fun v h => (eq v).trans h
    exact ⟨fun h => (entails_iff q p).mp qp h,fun h => (entails_iff p q).mp pq h⟩
  · intro same v
    apply Bool.eq_iff_iff.mpr
    simp only [correct,List.all_eq_true,same]

end Formula

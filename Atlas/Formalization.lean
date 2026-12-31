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

end Formula

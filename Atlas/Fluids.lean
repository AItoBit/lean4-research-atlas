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


def total (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

theorem total_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [total, ih]; omega

theorem total_sub (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [total, ih]; omega

theorem total_congr {f g : Nat → Int} (n : Nat)
    (eq : ∀ i, i < n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [total, total, eq k (by omega), ih (fun i hi => eq i (by omega))]

theorem total_difference (n : Nat) (f : Nat → Int) :
    total n (fun i => f (i+1) - f i) = f n - f 0 := by
  rw [← boundary]
  induction n with
  | zero => rfl
  | succ k ih => rw [total, balance, ih]

abbrev Grid := Nat → Nat → Int

def mass (w h : Nat) (u : Grid) : Int :=
  total h (fun j => total w (fun i => u i j))

def divAt (x y : Grid) (i j : Nat) : Int :=
  (x (i+1) j - x i j) + (y i (j+1) - y i j)

def outward (w h : Nat) (x y : Grid) : Int :=
  total h (fun j => x w j - x 0 j) + total w (fun i => y i h - y i 0)

theorem row_flux (w j : Nat) (x y : Grid) :
    total w (fun i => divAt x y i j) =
      (x w j - x 0 j) + (total w (fun i => y i (j+1)) - total w (fun i => y i j)) := by
  unfold divAt
  rw [total_add, total_difference w (fun i => x i j), total_sub]

theorem discrete_divergence (w h : Nat) (x y : Grid) :
    mass w h (divAt x y) = outward w h x y := by
  unfold mass outward
  simp only [row_flux]
  rw [total_add, total_difference h (fun j => total w (fun i => y i j)), total_sub, total_sub]

theorem mass_sub (w h : Nat) (u v : Grid) :
    mass w h (fun i j => u i j - v i j) = mass w h u - mass w h v := by
  simp only [mass, total_sub]

theorem mass_congr {u v : Grid} {w h : Nat}
    (eq : ∀ i j, i < w → j < h → u i j = v i j) : mass w h u = mass w h v := by
  apply total_congr
  intro j hj
  exact total_congr w (fun i hi => eq i j hi hj)

def Evolves (w h : Nat) (u v x y : Grid) : Prop :=
  ∀ i j, i < w → j < h → v i j = u i j - divAt x y i j

theorem mass_change {w h : Nat} {u v x y : Grid} (step : Evolves w h u v x y) :
    mass w h v = mass w h u - outward w h x y := by
  rw [← discrete_divergence, ← mass_sub]
  exact mass_congr step

theorem conserved_iff {w h : Nat} {u v x y : Grid} (step : Evolves w h u v x y) :
    mass w h v = mass w h u ↔ outward w h x y = 0 := by
  rw [mass_change step]
  omega

theorem matched_faces {w h : Nat} {x y : Grid}
    (lr : ∀ j, j < h → x w j = x 0 j)
    (tb : ∀ i, i < w → y i h = y i 0) : outward w h x y = 0 := by
  unfold outward
  rw [total_sub, total_sub, total_congr h lr,
    total_congr w (f := fun i => y i h) (g := fun i => y i 0) tb]
  omega

theorem accumulated_flux {w h : Nat} (u x y : Nat → Grid)
    (step : ∀ t, Evolves w h (u t) (u (t+1)) (x t) (y t)) (n : Nat) :
    mass w h (u n) + total n (fun t => outward w h (x t) (y t)) = mass w h (u 0) := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    rw [total, mass_change (step k)]
    omega

theorem periodic_mass {w h : Nat} (u x y : Nat → Grid)
    (step : ∀ t, Evolves w h (u t) (u (t+1)) (x t) (y t))
    (lr : ∀ t j, j < h → x t w j = x t 0 j)
    (tb : ∀ t i, i < w → y t i h = y t i 0) (n : Nat) :
    mass w h (u n) = mass w h (u 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact ((conserved_iff (step k)).mpr (matched_faces (lr k) (tb k))).trans ih

end Fluids

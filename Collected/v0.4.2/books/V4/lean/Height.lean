import Controlled

namespace U24.Layer

open U24.Controlled

/-- The finite levels of the fast growing hierarchy. -/
def F : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x + 1)
    (fun _ f x => times f (x + 1) x)

theorem F_zero (x : Nat) : F 0 x = x + 1 := rfl

theorem F_step (k x : Nat) :
    F (k + 1) x = times (F k) (x + 1) x := rfl

theorem F_regular (k : Nat) : Asc (F k) ∧ Large (F k) := by
  induction k with
  | zero => exact ⟨fun _ _ h => Nat.succ_le_succ h, Nat.le_succ⟩
  | succ k ih =>
    constructor
    · intro x y xy
      exact Nat.le_trans (lift_arg ih.1 (x + 1) xy)
        (lift_count ih.2 (Nat.succ_le_succ xy) y)
    · intro x
      exact lift_count ih.2 (Nat.zero_le (x + 1)) x

theorem level {i j : Nat} (ij : i ≤ j) (x : Nat) : F i x ≤ F j x := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (lift_count (F_regular k).2 (Nat.succ_le_succ (Nat.zero_le x)) x)

/-- Pointwise comparison only above the chosen compilation threshold. -/
def Cap (t : Nat) (f : Nat → Nat) (k : Nat) : Prop :=
  ∀ x, t ≤ x → f x ≤ F k x

theorem iterate {t k : Nat} {f : Nat → Nat} (lf : Large f) (cf : Cap t f k)
    (n x : Nat) (tx : t ≤ x) :
    times f n x ≤ times (F k) n x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hn : t ≤ times f n x := Nat.le_trans tx (lift_count lf (Nat.zero_le n) x)
    exact Nat.le_trans (cf _ hn) ((F_regular k).1 ih)

theorem compose {t k : Nat} (tp : 1 ≤ t) (hk : 3 ≤ k)
    {f h : Nat → Nat} (cf : Cap t f 3) (lh : Large h) (ch : Cap t h k) :
    Cap t (fun y => f (h y)) (k + 1) := by
  intro x tx
  have c : f (h x) ≤ F k (h x) :=
    Nat.le_trans (cf _ (Nat.le_trans tx (lh x))) (level hk _)
  have d : f (h x) ≤ F k (F k x) := Nat.le_trans c ((F_regular k).1 (ch x tx))
  exact Nat.le_trans d
    (lift_count (F_regular k).2 (Nat.succ_le_succ (Nat.le_trans tp tx)) x)

/-- Bound all profile heights with one level index independent of the colours. -/
theorem height_cap {t : Nat} (tp : 1 ≤ t) {g : Nat → Nat}
    (ag : Asc g) (lg : Large g) (cg : Cap t g 3) (d : Nat) :
    Cap t (height g d) (2 * d + 3) := by
  induction d with
  | zero => exact fun x _ => (F_regular 3).2 x
  | succ d ih =>
    have lh := (regular ag lg d).2
    have cgH := compose tp (by omega) cg lh ih
    have lgH : Large (fun y => g (height g d y)) :=
      fun y => Nat.le_trans (lh y) (lg _)
    intro x tx
    rw [show 2 * (d + 1) + 3 = 2 * d + 3 + 1 + 1 by omega]
    exact iterate lgH cgH (x + 1) x tx

theorem single {t : Nat} (tp : 1 ≤ t) {g : Nat → Nat}
    (ag : Asc g) (lg : Large g) (cg : Cap t g 3) (r x : Nat) (tx : t ≤ x) :
    height g (r + 1) x ≤ F (2 * r + 5) x := by
  rw [show 2 * r + 5 = 2 * (r + 1) + 3 by omega]
  exact height_cap tp ag lg cg (r + 1) x tx

theorem round_bound {t : Nat} (tp : 1 ≤ t) {g : Nat → Nat}
    (ag : Asc g) (lg : Large g) (cg : Cap t g 3)
    (x : Nat → Nat) (tx : t ≤ x 0)
    (control : ∀ i, x (i + 1) ≤ g (x i)) (grow : ∀ i, x i < x (i + 1))
    (p : Nat → Nat → Nat) (size : ∀ i j, p i j ≤ x i)
    (r n : Nat) (down : ∀ i, i < n → Drop p (r + 1) i) :
    n ≤ F (2 * r + 5) (x 0) ∧ x n ≤ F (2 * r + 5) (x 0) := by
  have b := single tp ag lg cg r (x 0) tx
  exact ⟨Nat.le_trans (rounds ag lg x control grow p size r n down) b,
    Nat.le_trans (profile ag lg x control p size (r + 1) 0 n (Nat.zero_le n)
      (fun i _ => down i)) b⟩

theorem stage {t : Nat} (tp : 1 ≤ t) {g f : Nat → Nat}
    (ag : Asc g) (lg : Large g) (cg : Cap t g 3) (cf : Cap t f 3) (r : Nat) :
    Cap t (fun y => f (height g (r + 1) y)) (2 * r + 6) := by
  have ch : Cap t (height g (r + 1)) (2 * r + 5) := single tp ag lg cg r
  exact compose tp (by omega) cf (regular ag lg (r + 1)).2 ch

/-- A binary budget is permitted, provided the starting bound dominates its value. -/
theorem phases {t : Nat} (tp : 1 ≤ t) {g f : Nat → Nat}
    (ag : Asc g) (lg : Large g) (cg : Cap t g 3) (lf : Large f) (cf : Cap t f 3)
    (r b x : Nat) (tx : t ≤ x) (bx : b ≤ x) :
    times (fun y => f (height g (r + 1) y)) (b + 1) x ≤ F (2 * r + 7) x := by
  have l : Large (fun y => f (height g (r + 1) y)) :=
    fun y => Nat.le_trans ((regular ag lg (r + 1)).2 y) (lf _)
  exact Nat.le_trans (iterate l (stage tp ag lg cg cf r) (b + 1) x tx)
    (lift_count (F_regular (2 * r + 6)).2 (Nat.succ_le_succ bx) x)

def diagonal (x : Nat) : Nat := F (x + 1) x

theorem diagonal_bound (k x y : Nat) (xy : x ≤ y) (ky : k ≤ y + 1) :
    F k x ≤ diagonal y :=
  Nat.le_trans ((F_regular k).1 xy) (level ky y)

end U24.Layer

import Height

namespace U24.Layer

open U24.Controlled

theorem linear_count (n x : Nat) : times (F 0) n x = x + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change times (F 0) n x + 1 = _
    rw [ih, Nat.add_assoc]

theorem first_level (x : Nat) : F 1 x = 2 * x + 1 := by
  rw [F_step, linear_count]
  omega

theorem doubling (n x : Nat) : 2 ^ n ≤ times (F 1) (n + 1) x := by
  induction n with
  | zero =>
    change 1 ≤ F 1 x
    rw [first_level]
    omega
  | succ n ih =>
    change 2 ^ (n + 1) ≤ F 1 (times (F 1) (n + 1) x)
    rw [first_level, Nat.pow_succ]
    omega

theorem exp_bound (x : Nat) : 2 ^ x ≤ F 2 x := doubling x x

theorem eighth (x : Nat) (hx : 64 ≤ x) : x ^ 8 ≤ 2 ^ x := by
  have aux : ∀ n : Nat, 8 ≤ n → 8 * n + 8 ≤ 2 ^ n := by
    intro n hn
    induction hn with
    | refl => decide
    | @step n _ ih =>
      rw [Nat.pow_succ]
      omega
  have h : x ≤ 2 ^ (x / 8) := by
    have hb := aux (x / 8) (by omega)
    omega
  calc
    x ^ 8 ≤ (2 ^ (x / 8)) ^ 8 := Nat.pow_le_pow_left h 8
    _ = 2 ^ (x / 8 * 8) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)

theorem tower (n y x : Nat) (hy : y ≤ F 2 x) :
    times (fun z => 2 ^ z) n y ≤ times (F 2) (n + 1) x := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    exact Nat.le_trans (exp_bound _) ((F_regular 2).1 ih)

theorem tower_cap (n x : Nat) (hx : 64 ≤ x) (hn : n ≤ x) :
    times (fun z => 2 ^ z) n (x ^ 8) ≤ F 3 x :=
  Nat.le_trans (tower n _ x (Nat.le_trans (eighth x hx) (exp_bound x)))
    (lift_count (F_regular 2).2 (Nat.succ_le_succ hn) x)

def growth (x : Nat) : Nat := 2 ^ (x ^ 8)

theorem growth_asc : Asc growth := by
  intro x y h
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h 8)

theorem growth_strict (x : Nat) : x < growth x := by
  have h : x ≤ x ^ 8 := by
    cases x with
    | zero => exact Nat.zero_le _
    | succ x =>
      have q := Nat.pow_le_pow_right (n := x + 1) (i := 1) (j := 8) (by omega) (by decide)
      rw [Nat.pow_one] at q
      exact q
  exact Nat.lt_of_le_of_lt h Nat.lt_two_pow_self

theorem growth_large : Large growth :=
  fun x => Nat.le_of_lt (growth_strict x)

theorem growth_cap : Cap 64 growth 3 :=
  fun x h => tower_cap 1 x h (by omega)

def tower64 (x : Nat) : Nat := times (fun z => 2 ^ z) 64 x

theorem tower64_large : Large tower64 := by
  have l : Large (fun z => 2 ^ z) := fun _ => Nat.le_of_lt Nat.lt_two_pow_self
  exact fun x => lift_count l (Nat.zero_le 64) x

theorem tower64_cap : Cap 256 tower64 3 := by
  intro x hx
  exact Nat.le_trans (tower 64 x x ((F_regular 2).2 x))
    (lift_count (F_regular 2).2 (Nat.succ_le_succ (by omega : 64 ≤ x)) x)

theorem concrete_single (r x : Nat) (hx : 64 ≤ x) :
    height growth (r + 1) x ≤ F (2 * r + 5) x :=
  single (by decide) growth_asc growth_large growth_cap r x hx

theorem concrete_phases (r b x : Nat) (hx : 256 ≤ x) (bx : b ≤ x) :
    times (fun y => tower64 (height growth (r + 1) y)) (b + 1) x ≤ F (2 * r + 7) x := by
  have cg : Cap 256 growth 3 := fun z hz => growth_cap z (by omega)
  exact phases (by decide) growth_asc growth_large cg tower64_large tower64_cap r b x hx bx

end U24.Layer

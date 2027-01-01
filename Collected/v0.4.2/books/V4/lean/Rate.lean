import Bad

/-! A fully specified growth rate for the bad sequence bound. -/
namespace Independent.Rate
open U24.Controlled

def F : Nat → Nat → Nat
  | 0 => Nat.succ
  | j+1 => fun x => times (F j) (x+1) x

def g (x : Nat) := 2^(x^8)

theorem monotone (j : Nat) : Asc (F j) ∧ Large (F j) := by
  induction j with
  | zero => exact ⟨fun _ _ h => Nat.succ_le_succ h, Nat.le_succ⟩
  | succ j ih =>
    constructor
    · intro x y h
      exact Nat.le_trans (lift_arg ih.1 (x+1) h)
        (lift_count ih.2 (Nat.succ_le_succ h) y)
    · intro x
      exact lift_count ih.2 (Nat.zero_le (x+1)) x

theorem lifts {j k : Nat} (x : Nat) (h : j ≤ k) : F j x ≤ F k x := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (lift_count (monotone k).2
      (show 1 ≤ x+1 by omega) x)

theorem lower (x : Nat) (pos : 1 ≤ x) : 2^x ≤ F 2 x := by
  have first : ∀ m z, times (F 0) m z = z+m := by
    intro m z
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg Nat.succ ih
  have iter : ∀ m, 2^m ≤ times (F 1) m x := by
    intro m
    induction m with
    | zero => exact pos
    | succ m ih =>
      rw [Nat.pow_succ]
      change 2^m*2 ≤ times (F 0) (times (F 1) m x + 1) (times (F 1) m x)
      rw [first]
      omega
  exact Nat.le_trans (iter x) (lift_count (monotone 1).2 (Nat.le_succ x) x)

theorem upper (x : Nat) (big : 64 ≤ x) : g x ≤ F 3 x := by
  have blocks : ∀ k : Nat, 8 ≤ k → 8*k+8 ≤ 2^k := by
    intro k hk
    induction hk with
    | refl => decide
    | @step k _ ih => rw [Nat.pow_succ]; omega
  have poly : x^8 ≤ 2^x := by
    have step := blocks (x/8) (by omega)
    have tmp := Nat.pow_le_pow_left (show x ≤ 2^(x/8) by omega) 8
    rw [← Nat.pow_mul] at tmp
    exact Nat.le_trans tmp (Nat.pow_le_pow_right (by omega) (by omega))
  have l := lower x (by omega)
  have ga := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_trans poly l)
  have ub := lower (F 2 x) (Nat.le_trans (by omega) ((monotone 2).2 x))
  exact Nat.le_trans (Nat.le_trans ga ub) (lift_count (monotone 2).2
    (show 2 ≤ x+1 by omega) x)

theorem gm : Asc g := by
  intro x y h
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left h 8)

theorem growth (x : Nat) : x < g x :=
  Nat.lt_of_le_of_lt (Nat.le_self_pow (n := 8) (by omega) x) Nat.lt_two_pow_self

theorem gl : Large g := fun x => Nat.le_of_lt (growth x)

theorem room {r x : Nat} (hr : r ≤ x) (hx : 64 ≤ x) : x + r*x ≤ g x := by
  have eq : x+r*x = (r+1)*x := (Nat.add_comm _ _).trans (Nat.succ_mul r x).symm
  rw [eq]
  have le : r+1 ≤ x^2 := by
    have low := Nat.mul_le_mul_right x (show 2 ≤ x by omega)
    rw [Nat.pow_succ, Nat.pow_one]
    omega
  have a := Nat.mul_le_mul_right x le
  rw [← Nat.pow_succ] at a
  exact Nat.le_trans (Nat.le_trans a (Nat.pow_le_pow_right (by omega)
    (show 2+1 ≤ 8 by omega))) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem hierarchy (d : Nat) (x : Nat) (hx : 64 ≤ x) :
    height g d x ≤ F (2*d+3) x := by
  induction d generalizing x with
  | zero => exact (monotone 3).2 x
  | succ d ih =>
    let k := 2*d+3
    have iter : ∀ m, times (fun z => g (height g d z)) m x ≤ times (F (k+1)) m x := by
      intro m
      induction m with
      | zero => exact Nat.le_refl _
      | succ m h =>
        let y := times (F (k+1)) m x
        have hy : 64 ≤ y := Nat.le_trans hx
          (lift_count (monotone (k+1)).2 (Nat.zero_le m) x)
        have lhs := gm ((regular gm gl d).1 h)
        have a : height g d y ≤ F k y := ih y hy
        have b : 64 ≤ F k y := Nat.le_trans hy ((monotone k).2 y)
        have c : g (F k y) ≤ F k (F k y) :=
          Nat.le_trans (upper _ b) (lifts _ (show 3 ≤ k by unfold k; omega))
        have l := Nat.le_trans lhs (Nat.le_trans (gm a) c)
        exact Nat.le_trans l (lift_count (monotone k).2 (show 2 ≤ y+1 by omega) y)
    rw [show 2*d.succ+3 = (k+1)+1 by unfold k; omega]
    exact iter (x+1)

theorem bound {r n X : Nat} (big : 64 ≤ X) (dim : r ≤ X)
    (col : Nat → Nat) (v : Nat → Nat → Nat)
    (valid : ∀ i, i < n → col i < X)
    (small : ∀ i, i < n → ∀ k, k < r → v i k ≤ times g i X)
    (bad : ∀ i j, i < j → j < n → col i = col j → ∃ k, k < r ∧ v j k < v i k) :
    n ≤ F (2*r+5) X ∧ times g n X ≤ F (2*r+5) X := by
  let x := fun t => times g t X
  have l : ∀ i, X ≤ x i := fun i => lift_count gl (Nat.zero_le i) X
  have sp : ∀ i, x i + r * x i ≤ x (i+1) :=
    fun i => room (Nat.le_trans dim (l i)) (Nat.le_trans big (l i))
  obtain ⟨a,b⟩ := Bad.limit gm gl x (fun _ => Nat.le_refl _) sp
    (fun i => growth (x i)) col v valid small bad
  have full := hierarchy (r+1) X big
  rw [show 2*(r+1)+3 = 2*r+5 by omega] at full
  exact ⟨Nat.le_trans a full,Nat.le_trans b full⟩

end Independent.Rate


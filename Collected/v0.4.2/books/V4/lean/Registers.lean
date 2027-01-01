import Controlled

namespace U24.Registers

/-- Ordinary (non-endpoint) points of the right residue have taken every
    interior unary name. The previous endpoint itself is exempt. -/
theorem copy (p m ell : Nat) (el : 0 < ell) (em : ell < m) :
    (p ≤ m-ell ∧ (p < m-ell → m ≤ m-ell)) ↔ m = p + ell := by
  omega

/-- Each filled guard cell places a competing equal-length word.
    The two single 1s are given by their left-aligned positions. -/
theorem guard (p m J I h B t : Nat)
    (j : h < J) (old : J < I) (hist : I ≤ p)
    (gap : h < B) (endpt : m = B*t) (pp : ∃ s, p = B*s) (jj : ∃ z, J = B*z) :
    let q := m-(J-h)
    (p ≤ q ∧ m-I+1 ≠ q-(J+h)+1) ↔
      ((∃ b, m = p+J+B*b) ∧ I ≠ 2*J) := by
  obtain ⟨s,hs⟩ := pp
  obtain ⟨z,hz⟩ := jj
  dsimp only
  constructor
  · rintro ⟨ok,diff⟩
    have large : s+z ≤ t := by
      apply Classical.byContradiction
      intro no
      have small := Nat.mul_le_mul_left B (show t+1 ≤ s+z by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at small
      omega
    have eq : m = p+J+B*(t-(s+z)) := by
      rw [endpt, hs, hz, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_of_le large]
    exact ⟨⟨_,eq⟩,by omega⟩
  · rintro ⟨⟨b,eq⟩,diff⟩
    omega

theorem zero (B t : Nat) : 2 * (2*t) = 4*t + B*0 := by omega

theorem update (J I t e f : Nat) :
    let nextJ := t+2*J+e
    let nextI := nextJ+t+I+f
    2*nextJ + I + f = nextI + 2*J + e ∧ 2*t ≤ nextI := by
  dsimp only
  omega

theorem inc (J I t B c : Nat) (reg : 2*J = I+B*c) :
    let nextJ := t+2*J+B
    let nextI := nextJ+t+I
    2*nextJ = nextI+B*(c+1) ∧ 2*t ≤ nextI := by
  have e := update J I t B 0
  dsimp only at e ⊢
  rw [Nat.mul_succ]
  omega

theorem dec (J I t B c : Nat) (reg : 2*J = I+B*c) (width : 0 < B) :
    let nextJ := t+2*J
    let nextI := nextJ+t+I+B
    I ≠ 2*J ↔ ∃ u, c = u+1 ∧ 2*nextJ = nextI+B*u ∧ 2*t ≤ nextI := by
  have e := update J I t 0 B
  dsimp only at e ⊢
  cases c with
  | zero => simp only [Nat.mul_zero] at reg; omega
  | succ u =>
    rw [Nat.mul_succ] at reg
    constructor
    · intro _
      exact ⟨u,rfl,by omega,by omega⟩
    · intro _
      omega

theorem checked_dec (p m J I h B t c : Nat)
    (j : h < J) (old : J < I) (hist : I ≤ p)
    (gap : h < B) (endpt : m = B*t) (pp : ∃ s, p = B*s) (jj : ∃ z, J = B*z)
    (reg : 2*J = I+B*c) :
    let q := m-(J-h)
    let nextJ := m+2*J
    let nextI := nextJ+m+I+B
    (p ≤ q ∧ m-I+1 ≠ q-(J+h)+1) ↔
      ((∃ b, m = p+J+B*b) ∧ ∃ u, c = u+1 ∧ 2*nextJ = nextI+B*u ∧ 2*m ≤ nextI) := by
  exact (guard p m J I h B t j old hist gap endpt pp jj).trans
    (and_congr_right fun _ => dec J I m B c reg (by omega))

theorem long_run (s : Nat → Nat) (double : ∀ n, 2 * s n ≤ s (n+1)) (n : Nat) :
    s 0 * 2^n ≤ s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (double n)

end U24.Registers

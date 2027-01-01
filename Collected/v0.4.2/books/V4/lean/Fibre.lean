import Std

namespace U24.Fibre

def sign (x : Int) : Prop := x = -1 ∨ x = 0 ∨ x = 1

/-- Negative coefficients are possible only for a mark after the cut.
X and Y already include the common period. -/
structure Row (a b X Y p Q : Int) : Prop where
  left : sign a
  right : sign b
  lower : -Q ≤ a*X + b*Y
  upper : a*X + b*Y ≤ p+Q
  marked : a < 0 ∨ b < 0 → p-Q ≤ a*X + b*Y

theorem row_of_cut {a b X Y p Q h c : Int} (sa : sign a) (sb : sign b)
    (l : 0 ≤ h) (u : h ≤ p) (cost : -Q ≤ c ∧ c ≤ Q)
    (old : h ≠ p → 0 ≤ a ∧ 0 ≤ b) (eq : a*X+b*Y=h-c) :
    Row a b X Y p Q := by
  refine ⟨sa,sb,by omega,by omega,?_⟩
  intro n
  by_cases e : h = p
  · omega
  · have k := old e
    omega

theorem split_signs {a b c d : Int}
    (sa : sign a) (sb : sign b) (sc : sign c) (sd : sign d)
    (det : a*d-b*c = 2 ∨ a*d-b*c = -2) :
    (((a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) ∧
      ((c = 1 ∧ d = 1) ∨ (c = -1 ∧ d = -1))) ∨
    (((c = -1 ∧ d = 1) ∨ (c = 1 ∧ d = -1)) ∧
      ((a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1))) := by
  rcases sa with rfl | rfl | rfl <;> rcases sb with rfl | rfl | rfl <;>
    rcases sc with rfl | rfl | rfl <;> rcases sd with rfl | rfl | rfl <;>
    first | exact False.elim ((by decide : ¬ _) det) | decide

theorem opposite {a b c d X Y p Q : Int} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (r : Row a b X Y p Q) (s : Row c d X Y p Q)
    (flip : (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1))
    (same : (c = 1 ∧ d = 1) ∨ (c = -1 ∧ d = -1)) :
    X ≤ Q ∨ Y ≤ Q := by
  have l := s.lower
  have u := s.upper
  have t := r.marked (by omega)
  rcases flip with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [Int.neg_mul,Int.one_mul] at l u t <;> omega

/-- A determinant of absolute value two never requires two large variables. -/
theorem no_root {a b c d X Y p Q : Int} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (r : Row a b X Y p Q) (s : Row c d X Y p Q)
    (det : a*d-b*c = 2 ∨ a*d-b*c = -2) : X ≤ Q ∨ Y ≤ Q := by
  rcases split_signs r.left r.right s.left s.right det with ⟨f,e⟩ | ⟨f,e⟩
  · exact opposite hx hy r s f e
  · exact opposite hx hy s r f e

theorem unit_or_small {a b c d X Y p Q : Int} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (r : Row a b X Y p Q) (s : Row c d X Y p Q)
    (ind : a*d-b*c ≠ 0) :
    (a*d-b*c = 1 ∨ a*d-b*c = -1) ∨ X ≤ Q ∨ Y ≤ Q := by
  have prod : ∀ i j : Int, sign i → sign j → -1 ≤ i*j ∧ i*j ≤ 1 := by
    intro i j u v
    rcases u with rfl | rfl | rfl <;> rcases v with rfl | rfl | rfl <;> decide
  have f := prod _ _ r.left s.right
  have g := prod _ _ r.right s.left
  by_cases h : a*d-b*c = 1 ∨ a*d-b*c = -1
  · exact Or.inl h
  · exact Or.inr (no_root hx hy r s (by omega))

theorem small_on_line {A t y z x : Int} (step : z = 1 ∨ z = 2)
    (edge : 0 ≤ y ∧ y < z) (back : 0 ≤ t ∧ t ≤ 6*A) (v : x = y+t*z) :
    0 ≤ x ∧ x ≤ 12*A+1 := by
  rcases step with rfl | rfl <;> omega

theorem degree {A u e f : Int} (du : u ≤ A)
    (le : -2*A ≤ e ∧ e ≤ 2*A) (lf : -2*A ≤ f ∧ f ≤ 2*A) :
    0 ≤ e+2*A ∧ 0 ≤ f+2*A ∧ u+(e+2*A)+(f+2*A) ≤ 9*A := by omega

theorem size {p Q K X Y : Nat} (k : K ≤ 2*Q)
    (x : X ≤ 2*p + 4*Q) (y : Y ≤ 2*p + 4*Q) :
    p+K+X+Y ≤ 5*p+10*Q := by omega

end U24.Fibre

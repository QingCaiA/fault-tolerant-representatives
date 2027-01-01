import Registers

namespace U24.Anchor

/-- i < j is part of the event. q is the left end including d. -/
def Hit (q : Nat → Nat) (i j : Nat) : Prop :=
  i < j ∧ q i < i ∧ q j < i

def FirstOnly (q : Nat → Nat) (s t m : Nat) : Prop :=
  ∀ i j, 2 ≤ i → j ≤ m → Hit q i j → i = s ∧ j = t

def SeparatedAfter (q : Nat → Nat) (t m : Nat) : Prop :=
  ∀ i j, t ≤ i → i < j → j ≤ m → q i < i → i ≤ q j

/-- The obligatory pair uses the full budget. No restrictions on later
short points and no assumption of well-formed counter updates. -/
theorem lock {q : Nat → Nat} {s t m : Nat} (st : 2 ≤ s) (lt : s < t)
    (tlong : q t < t)
    (other : ∀ i, 2 ≤ i → i < t → q i < i → i = s) :
    FirstOnly q s t m ↔ SeparatedAfter q t m := by
  constructor
  · intro h i j ti ij jm l
    by_cases bad : q j < i
    · have e := h i j (by omega) jm ⟨ij,l,bad⟩
      omega
    · omega
  · rintro h i j fi jm ⟨ij,li,lj⟩
    by_cases big : t ≤ i
    · have e := h i j big ij jm li
      omega
    · have ei := other i fi (by omega) li
      by_cases late : t < j
      · have e := h t j (Nat.le_refl _) late jm tlong
        omega
      by_cases early : j < t
      · have ej := other j (by omega) early (by omega)
        omega
      exact ⟨ei,by omega⟩

theorem forced_one {q : Nat → Nat} {s t m : Nat} (st : 2 ≤ s) (tm : t ≤ m)
    (hit : Hit q s t) (other : ∀ i, 2 ≤ i → i < t → q i < i → i = s) :
    (∃ i j, 2 ≤ i ∧ j ≤ m ∧ Hit q i j ∧
      ∀ k l, 2 ≤ k → l ≤ m → Hit q k l → k = i ∧ l = j) ↔
      SeparatedAfter q t m := by
  have lt := hit.1
  have bl := hit.2.2
  rw [← lock (s:=s) st lt (by omega) other]
  constructor
  · rintro ⟨i,j,_,_,_,u⟩
    obtain ⟨rfl,rfl⟩ := u s t st tm hit
    exact u
  · intro h
    exact ⟨s,t,st,tm,hit,h⟩

theorem labels (B : Nat) (hb : 6 ≤ B) (a b : Nat)
    (tag : (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨ (a = 4 ∧ b = 4)) :
    a < 5 ∧ b < 5 ∧ 5 < 4*B ∧ max a b + 1 = 5 := by omega

theorem translate (q q' : Nat → Nat) (d i j : Nat)
    (l : q' (i+d) = q i + d) (r : q' (j+d) = q j + d) :
    Hit q' (i+d) (j+d) ↔ Hit q i j := by
  unfold Hit
  omega

theorem copy_after {q : Nat → Nat} {s t m p j u : Nat}
    (st : 2 ≤ s) (lt : s < t) (tlong : q t < t)
    (other : ∀ i, 2 ≤ i → i < t → q i < i → i = s)
    (budget : FirstOnly q s t m) (tp : t ≤ p) (pj : p < j) (jm : j ≤ m)
    (pl : q p < p) (e : q j = j-u) (lo : 0 < u) (hi : u < j)
    (taken : p < q j → j ≤ q j) : j = p + u := by
  have le := (lock st lt tlong other).mp budget p j tp pj jm pl
  exact (U24.Registers.copy p j u lo hi).mp (by omega)

end U24.Anchor

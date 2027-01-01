import Controlled

/-!
From a coloured sequence of exponent vectors to a decreasing profile.
Only the existence of a strict drop in at least one coordinate of every
same-colour pair, and the coordinate and colour bounds, are assumed.
The data in a slot at time t range over the whole remaining suffix.
-/
namespace Independent.Bad
open U24.Controlled

abbrev Profile := Nat → Nat

structure Tail (r n : Nat) (x : Nat → Nat) (t : Nat) (p : Profile) where
  dim : Nat → Nat
  tag : Nat → Nat
  val : Nat → Nat → Nat
  depth : ∀ i, t ≤ i → i < n → dim i ≤ r
  valid : ∀ i, t ≤ i → i < n → tag i < p (dim i)
  small : ∀ i, t ≤ i → i < n → ∀ k, k < dim i → val i k ≤ x i
  bad : ∀ i j, t ≤ i → i < j → j < n → dim i = dim j → tag i = tag j →
      ∃ k, k < dim i ∧ val j k < val i k

private theorem block {a b c d s : Nat} (hb : b < s) (hd : d < s)
    (h : a*s+b = c*s+d) : a = c ∧ b = d := by
  have first : a = c := by
    by_cases h1 : a < c
    · have aux := Nat.mul_le_mul_right s (show a+1 ≤ c by omega)
      rw [Nat.succ_mul] at aux
      omega
    by_cases h2 : c < a
    · have aux := Nat.mul_le_mul_right s (show c+1 ≤ a by omega)
      rw [Nat.succ_mul] at aux
      omega
    omega
  subst c
  exact ⟨rfl,by omega⟩

def skip (k i : Nat) := if i < k then i else i+1

private theorem skip_inv {k i d : Nat} (hk : k < d) (hi : i < d) (hne : i ≠ k) :
    ∃ z, z < d-1 ∧ skip k z = i := by
  by_cases u : i < k
  · exact ⟨i,by omega,by simp [skip,u]⟩
  · refine ⟨i-1,by omega,?_⟩
    unfold skip
    split <;> omega

def ramp (D r s : Nat) (p : Profile) (j : Nat) :=
  if j = D then p j - 1 else if j+1 = D then p j + r*s else p j

private theorem refineSlot {r n t : Nat} {x : Nat → Nat} {p : Profile}
    (u : Tail r n x t p) (ht : t < n) :
    Nonempty (Tail r n x (t+1) (ramp (u.dim t) r (x t) p)) := by
  classical
  let D := u.dim t
  let C := u.tag t
  let hit := fun i => u.dim i = D ∧ u.tag i = C
  have spec : ∀ i, ∃ k, t < i → i < n → hit i →
      k < D ∧ u.val i k < u.val t k := by
    intro i
    by_cases h : t < i ∧ i < n ∧ hit i
    · obtain ⟨k,hk⟩ := u.bad t i (by omega) h.1 h.2.1 h.2.2.1.symm h.2.2.2.symm
      exact ⟨k,fun _ _ _ => hk⟩
    · exact ⟨0,fun a b c => False.elim (h ⟨a,b,c⟩)⟩
  let k := fun i => Classical.choose (spec i)
  have sk : ∀ i, t < i → i < n → hit i →
      k i < D ∧ u.val i (k i) < u.val t (k i) := fun i => Classical.choose_spec (spec i)
  have lk : ∀ i, t < i → i < n → hit i →
      k i < D ∧ u.val i (k i) < x t := by
    intro i ti ni h
    obtain ⟨e,l⟩ := sk i ti ni h
    exact ⟨e,Nat.lt_of_lt_of_le l (u.small t (by omega) ht (k i) e)⟩
  let d := fun i => if hit i then D-1 else u.dim i
  let c := fun i => if hit i then p (D-1)+ (k i * x t + u.val i (k i))
             else if u.dim i = D ∧ C < u.tag i then u.tag i - 1 else u.tag i
  let v := fun i a => if hit i then u.val i (skip (k i) a) else u.val i a
  have top : D ≤ r := u.depth t (by omega) ht
  have sc : C < p D := u.valid t (by omega) ht
  have un : ∀ i, t < i → i < n → ¬ hit i → c i < p (u.dim i) := by
    intro i ti ni h
    have bound := u.valid i (by omega) ni
    simp only [c, ite_eq_right h]
    split <;> omega
  refine ⟨⟨d,c,v,?_,?_,?_,?_⟩⟩
  · intro i ti ni
    have e := u.depth i (by omega) ni
    unfold d
    split <;> omega
  · intro i ti ni
    change c i < ramp D r (x t) p (d i)
    have h := u.valid i (by omega) ni
    by_cases a : hit i
    · obtain ⟨e,l⟩ := lk i ti ni a
      have b := Nat.mul_le_mul_right (x t) (show k i + 1 ≤ r by omega)
      rw [Nat.succ_mul] at b
      simp only [ramp,d,c,ite_eq_left a,ite_eq_right (show D-1 ≠ D by omega),
        ite_eq_left (show D-1+1 = D by omega)]
      omega
    · simp only [ramp,d,c,ite_eq_right a]
      unfold hit at a
      by_cases eq : u.dim i = D
      · have fix : C < p (u.dim i) := eq.symm ▸ sc
        simp only [ite_eq_left eq]
        split <;> omega
      · simp only [ite_eq_right eq]
        split <;> split <;> omega
  · intro i ti ni a ha
    by_cases b : hit i
    · simp only [v,ite_eq_left b]
      simp only [d,ite_eq_left b] at ha
      apply u.small i (by omega) ni
      rw [b.1]
      unfold skip
      split <;> omega
    · simp only [v,ite_eq_right b]
      simp only [d,ite_eq_right b] at ha
      exact u.small i (by omega) ni a ha
  · intro i j ti ij jn de ce
    have ni : i < n := by omega
    have tj : t < j := by omega
    by_cases a : hit i <;> by_cases b : hit j
    · obtain ⟨ki,bi⟩ := lk i ti ni a
      obtain ⟨kj,bj⟩ := lk j tj jn b
      simp only [c,ite_eq_left a,ite_eq_left b,Nat.add_left_cancel_iff] at ce
      obtain ⟨keq,veq⟩ := block bi bj ce
      obtain ⟨m,ml,vl⟩ := u.bad i j (by omega) ij jn (a.1.trans b.1.symm) (a.2.trans b.2.symm)
      rw [a.1] at ml
      have ne : m ≠ k i := by
        intro h
        rw [h] at vl
        rw [keq] at vl veq
        omega
      obtain ⟨z,zh,ze⟩ := skip_inv ki ml ne
      simp only [v,d,ite_eq_left a,ite_eq_left b,← keq]
      exact ⟨z,zh,by simpa only [ze]⟩
    · have small := un j tj jn b
      simp only [d,ite_eq_left a,ite_eq_right b] at de
      rw [← de] at small
      rw [← ce] at small
      simp only [c,ite_eq_left a] at small
      omega
    · have small := un i ti ni a
      simp only [d,ite_eq_right a,ite_eq_left b] at de
      rw [de] at small
      rw [ce] at small
      simp only [c,ite_eq_left b] at small
      omega
    · simp only [d,ite_eq_right a,ite_eq_right b] at de
      simp only [c,ite_eq_right a,ite_eq_right b] at ce
      simp only [d,v,ite_eq_right a,ite_eq_right b]
      apply u.bad i j (by omega) ij jn de
      unfold hit at a b
      split at ce <;> split at ce <;> omega

theorem profiles {r n : Nat} (x : Nat → Nat)
    (space : ∀ t, x t + r * x t ≤ x (t+1))
    (col : Nat → Nat) (v : Nat → Nat → Nat)
    (valid : ∀ i, i < n → col i < x 0)
    (small : ∀ i, i < n → ∀ k, k < r → v i k ≤ x i)
    (bad : ∀ i j, i < j → j < n → col i = col j → ∃ k, k < r ∧ v j k < v i k) :
    ∃ p : Nat → Profile, (∀ t k, p t k ≤ x t) ∧ (∀ t, t < n → Drop p (r+1) t) := by
  suffices h : ∀ b, b ≤ n → ∃ p : Nat → Profile, (∀ t k, p t k ≤ x t) ∧
      (∀ t, t < b → Drop p (r+1) t) ∧ Nonempty (Tail r n x b (p b)) by
    obtain ⟨p,size,down,_⟩ := h n (by omega)
    exact ⟨p,size,down⟩
  intro b
  induction b with
  | zero =>
    intro _
    let p : Nat → Profile := fun t j => if j = r then x t else 0
    refine ⟨p,?_,by intro t h; omega,⟨⟨fun _ => r,col,v,?_,?_,?_,?_⟩⟩⟩
    · intro t k
      unfold p
      split <;> omega
    · intro i _ _
      exact Nat.le_refl _
    · intro i _ h
      simpa only [p,ite_true] using valid i h
    · intro i _ h
      exact small i h
    · intro i j _ ij jn _ eq
      exact bad i j ij jn eq
  | succ b ih =>
    intro bn
    obtain ⟨p,sz,down,⟨u⟩⟩ := ih (by omega)
    let q := ramp (u.dim b) r (x b) (p b)
    let p' := fun t => if t = b+1 then q else p t
    have top := u.depth b (by omega) bn
    have good := u.valid b (by omega) bn
    refine ⟨p',?_,?_,?_⟩
    · intro t j
      by_cases ht : t = b+1
      · subst t
        simp only [p',ite_true,q,ramp]
        have step := space b
        have sm := sz b j
        split <;> try split
        all_goals omega
      · simpa only [p',ite_eq_right ht] using sz t j
    · intro t tb
      by_cases eq : t = b
      · subst t
        refine ⟨u.dim b,by omega,?_,?_⟩
        · simp only [p',ite_true,ite_eq_right (show b ≠ b+1 by omega),q,ramp]
          omega
        · intro j lo _
          simp only [p',ite_true,ite_eq_right (show b ≠ b+1 by omega),q,ramp,
            ite_eq_right (show j ≠ u.dim b by omega),
            ite_eq_right (show j+1 ≠ u.dim b by omega)]
      · have h := down t (by omega)
        simpa only [Drop,p',ite_eq_right (show t+1 ≠ b+1 by omega),
          ite_eq_right (show t ≠ b+1 by omega)] using h
    · simp only [p',ite_true]
      exact refineSlot u bn

/-- The profile assumptions of Controlled.profile and Controlled.rounds
are now conclusions, with n and x n both bounded. -/
theorem limit {r n : Nat} {g : Nat → Nat} (ag : Asc g) (lg : Large g)
    (x : Nat → Nat)
    (control : ∀ t, x (t+1) ≤ g (x t))
    (space : ∀ t, x t + r * x t ≤ x (t+1))
    (grow : ∀ t, x t < x (t+1))
    (col : Nat → Nat) (v : Nat → Nat → Nat)
    (valid : ∀ i, i < n → col i < x 0)
    (small : ∀ i, i < n → ∀ k, k < r → v i k ≤ x i)
    (bad : ∀ i j, i < j → j < n → col i = col j → ∃ k, k < r ∧ v j k < v i k) :
    n ≤ height g (r+1) (x 0) ∧ x n ≤ height g (r+1) (x 0) := by
  obtain ⟨p,size,down⟩ := profiles x space col v valid small bad
  exact ⟨rounds ag lg x control grow p size r n down,
    profile ag lg x control p size (r+1) 0 n (Nat.zero_le _) (fun t _ => down t)⟩

end Independent.Bad


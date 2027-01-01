import Std
namespace U24.Controlled

def Asc (f : Nat → Nat) : Prop := ∀ ⦃x y⦄, x ≤ y → f x ≤ f y
def Large (f : Nat → Nat) : Prop := ∀ x, x ≤ f x
def times (f : Nat → Nat) (n x : Nat) : Nat := Nat.rec x (fun _ y => f y) n

theorem step (f : Nat → Nat) (n x : Nat) :
    times f (n+1) x = times f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem lift_arg {f : Nat → Nat} (a : Asc f) (n : Nat) : Asc (times f n) := by
  intro x y xy
  induction n with
  | zero => exact xy
  | succ n ih => exact a ih

theorem lift_count {f : Nat → Nat} (l : Large f) {n m : Nat} (h : n ≤ m)
    (x : Nat) : times f n x ≤ times f m x := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step i _ ih => exact Nat.le_trans ih (l (times f i x))

/-- Height d stores counts of pieces in dimensions 0 through d-1. -/
def height (g : Nat → Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) id
    (fun _ H x => times (fun y => g (H y)) (x+1) x)

theorem regular {g : Nat → Nat} (ag : Asc g) (lg : Large g) (d : Nat) :
    Asc (height g d) ∧ Large (height g d) := by
  induction d with
  | zero => exact ⟨fun _ _ h => h, fun _ => Nat.le_refl _⟩
  | succ d ih =>
    let f := fun y => g (height g d y)
    have af : Asc f := fun _ _ h => ag (ih.1 h)
    have lf : Large f := fun x => Nat.le_trans (ih.2 x) (lg _)
    constructor
    · intro x y h
      exact Nat.le_trans (lift_arg af (x+1) h) (lift_count lf (Nat.succ_le_succ h) y)
    · intro x
      exact lift_count lf (Nat.zero_le (x+1)) x

def Drop (p : Nat → Nat → Nat) (d t : Nat) : Prop :=
  ∃ k < d, p (t+1) k < p t k ∧ ∀ i, k < i → i < d → p (t+1) i = p t i

theorem first (P : Nat → Prop) (a b : Nat) (h : ∃ i, a ≤ i ∧ i < b ∧ P i) :
    ∃ i, a ≤ i ∧ i < b ∧ P i ∧ ∀ t, a ≤ t → t < i → ¬ P t := by
  induction b with
  | zero => obtain ⟨i,_,e,_⟩ := h; omega
  | succ b ih =>
    by_cases ex : ∃ i, a ≤ i ∧ i < b ∧ P i
    · obtain ⟨i,l,u,p,k⟩ := ih ex
      exact ⟨i,l,by omega,p,k⟩
    · obtain ⟨i,l,u,p⟩ := h
      exact ⟨i,l,u,p,fun t L U e => ex ⟨t,L,by omega,e⟩⟩

theorem cut {p : Nat → Nat → Nat} {d a b : Nat}
    (down : ∀ t, a ≤ t → t < b → Drop p (d+1) t)
    (flat : ∀ t, a ≤ t → t < b → ¬ p (t+1) d < p t d) :
    ∀ t, a ≤ t → t < b → Drop p d t := by
  intro t l u
  obtain ⟨k,s,v,e⟩ := down t l u
  have ne : k ≠ d := by
    intro he
    subst k
    exact flat t l u v
  exact ⟨k,by omega,v,fun i h h' => e i h (by omega)⟩

theorem profile {g : Nat → Nat} (ag : Asc g) (lg : Large g)
    (x : Nat → Nat) (control : ∀ t, x (t+1) ≤ g (x t))
    (p : Nat → Nat → Nat) (size : ∀ t i, p t i ≤ x t)
    (d a b : Nat) (ab : a ≤ b)
    (down : ∀ t, a ≤ t → t < b → Drop p d t) :
    x b ≤ height g d (x a) := by
  induction d generalizing a b with
  | zero =>
    have eq : a = b := by
      apply Classical.byContradiction
      intro h
      obtain ⟨k,e,_⟩ := down a (by omega) (by omega)
      omega
    subst b
    exact Nat.le_refl _
  | succ d ih =>
    have reg := regular ag lg d
    let f := fun y => g (height g d y)
    have af : Asc f := fun _ _ h => ag (reg.1 h)
    have lf : Large f := fun y => Nat.le_trans (reg.2 y) (lg _)
    suffices aux : ∀ n, ∀ a, a ≤ b → (∀ t, a ≤ t → t < b → Drop p (d+1) t) →
        p a d ≤ n → x b ≤ times f (n+1) (x a) from aux (x a) a ab down (size a d)
    intro n
    induction n using Nat.strongRecOn with
    | ind n rec =>
      intro l lb dl fuel
      by_cases ex : ∃ t, l ≤ t ∧ t < b ∧ p (t+1) d < p t d
      · obtain ⟨i,li,ib,drop,no⟩ := first (fun t => p (t+1) d < p t d) l b ex
        have pre := ih l i li (cut (fun t s u => dl t s (by omega)) no)
        have top : ∀ t, l ≤ t → t ≤ b → p t d ≤ p l d := by
          intro t lt
          induction lt with
          | refl => intro _; exact Nat.le_refl _
          | @step t h it =>
            intro h'
            have q := it (by omega)
            obtain ⟨k,ks,kd,ke⟩ := dl t h (by omega)
            change p (t+1) d ≤ p l d
            by_cases hkd : k = d
            · subst k; exact Nat.le_trans (Nat.le_of_lt kd) q
            · rw [ke d (by omega) (by omega)]
              exact q
        have smaller := top i li (by omega)
        have next : x (i+1) ≤ f (x l) := Nat.le_trans (control i) (ag pre)
        have rest := rec (p (i+1) d) (by omega) (i+1) (by omega)
          (fun t u v => dl t (by omega) v) (Nat.le_refl _)
        rw [step]
        exact Nat.le_trans rest (Nat.le_trans (lift_arg af _ next)
          (lift_count lf (by omega) _))
      · have stop := ih l b lb (cut dl (fun t s u e => ex ⟨t,s,u,e⟩))
        have main : x b ≤ f (x l) := Nat.le_trans stop (lg _)
        exact Nat.le_trans main (lift_count lf (n := 1) (by omega) (x l))

theorem rounds {g : Nat → Nat} (ag : Asc g) (lg : Large g)
    (x : Nat → Nat) (control : ∀ t, x (t+1) ≤ g (x t)) (grow : ∀ t, x t < x (t+1))
    (p : Nat → Nat → Nat) (size : ∀ t i, p t i ≤ x t)
    (r n : Nat) (down : ∀ t, t < n → Drop p (r+1) t) :
    n ≤ height g (r+1) (x 0) := by
  apply Nat.le_trans _ (profile ag lg x control p size (r+1) 0 n (Nat.zero_le _) (fun t _ => down t))
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have e := ih (fun t h => down t (by omega))
    have f := grow n
    omega

end U24.Controlled

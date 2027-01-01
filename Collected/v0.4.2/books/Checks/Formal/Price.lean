import Std

namespace RAMPrice
/- Independent local proof obligations. All shifted prices have been
   scaled to integers. No theorem here asserts the whole compilation. -/

variable {V B R Key : Type}

-- r is a reachable phase/bitmap representative, not the archived key.
theorem move (step : V → B → V) (rep : V → V)
    (old new H : V → Int) (lam : Int)
    (edge : ∀ v u, old (step v u) - lam + H (step v u) ≤ H v)
    (minimal : ∀ w, old (rep w) + H (rep w) ≤ old w + H w)
    (cheaper : ∀ w, new (rep w) ≤ old (rep w))
    (v : V) (u : B) :
    new (rep (step v u)) - lam + H (rep (step v u)) ≤ H v := by
  have a := edge v u
  have b := minimal (step v u)
  have c := cheaper (step v u)
  omega

def total (pay : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => total pay k + pay k

theorem path (pay H : Nat → Int)
    (safe : ∀ t, pay t + H (t+1) ≤ H t) (n : Nat) :
    total pay n + H n ≤ H 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have := safe n
    omega

theorem sameBitmap (decode : Key → B → R) (code : R → Key) (bitmap : R → B)
    (correct : ∀ i, decode (code i) (bitmap i) = i)
    {a b : R} (same : bitmap a = bitmap b) (e : code a = code b) : a = b := by
  calc
    a = decode (code a) (bitmap a) := (correct a).symm
    _ = decode (code b) (bitmap b) := by rw [same,e]
    _ = b := correct b

theorem copyTree (tree : Key → B → V) (fresh old : Key)
    (used : Key → Prop) (free : ¬used fresh) :
    ∃ t : Key → B → V, (∀ k, used k → t k = tree k) ∧ t fresh = tree old := by
  classical
  refine ⟨fun k => if k = fresh then tree old else tree k, ?_, by simp⟩
  intro k hk
  have ne : k ≠ fresh := fun e => free (e ▸ hk)
  simp [ne]

-- Extensionality on declared address scopes suffices for a true joint witness.
def localOn {X : Type} (S : X → Prop) (P : (X → Bool) → Prop) :=
  ∀ a b, (∀ i, S i → a i = b i) → P a → P b

theorem glue {X : Type} (S T : X → Prop) (P Q : (X → Bool) → Prop)
    (p : localOn S P) (q : localOn T Q)
    (a b : X → Bool) (pa : P a) (qb : Q b)
    (matchOn : ∀ i, S i → T i → a i = b i) :
    ∃ x, P x ∧ Q x ∧ (∀ i, S i → x i = a i) ∧ (∀ i, T i → x i = b i) := by
  classical
  let x := fun i => if S i then a i else b i
  have h : ∀ i, S i → x i = a i := by
    intro i hi
    simp [x,hi]
  have k : ∀ i, T i → x i = b i := by
    intro i hi
    by_cases u : S i
    · exact (h i u).trans (matchOn i u hi)
    · simp [x,u]
  exact ⟨x,p a x (fun i hi => (h i hi).symm) pa,
           q b x (fun i hi => (k i hi).symm) qb,h,k⟩

-- Counting the opened totals uniquely determines the W mass, twice scaled.
theorem ledger (a b c d w s xa xb xc xd : Int)
    (all : s = a + b + c + d + w) (ha : xa = a)
    (hb : xb = b+w) (hc : xc = c+w) (hd : xd = d+w) :
    xa+xb+xc+xd-s = 2*w := by omega

theorem noDomination (x y n : Int)
    (h₁ : 1+x ≤ 1+y) (h₂ : 1+(n-x) ≤ 1+(n-y)) : x = y := by
  omega

theorem balanced (x n : Int) :
    2 * max (1+x) (1+n-x) ≤ 2+n ↔ 2*x = n := by
  omega

theorem uniqueAfterOffset (s t n : Int) :
    max (1+s+n-t) (1+n-s+t) ≤ 1+n ↔ s = t := by
  omega

theorem spare (loads : List Nat) (f D : Nat)
    (totalBound : loads.sum < D) (size : D ≤ loads.length * (f+1)) :
    ∃ a ∈ loads, a ≤ f := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ a ∈ loads, f+1 ≤ a := by
    intro a ha
    exact Nat.lt_of_not_ge (fun h => bad ⟨a,ha,h⟩)
  have lb : ∀ l : List Nat, (∀ a ∈ l, f+1 ≤ a) → l.length * (f+1) ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      have hx := h x (by simp)
      have ht := ih (fun a ha => h a (by simp [ha]))
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, List.sum_cons]
      omega
  have := lb loads all
  omega

theorem periodDivisor (p n D : Nat) (hp : 0 < p) (hn : 0 < n)
    (wrap : p ∣ n) (bound : n ≤ p*D) :
    ∃ j, 0 < j ∧ j ≤ D ∧ n = p*j := by
  obtain ⟨j,hj⟩ := wrap
  have pos : j ≠ 0 := by
    intro h
    simp [h] at hj
    omega
  exact ⟨j,Nat.pos_of_ne_zero pos,Nat.le_of_mul_le_mul_left (hj ▸ bound) hp,hj⟩

end RAMPrice
#print axioms RAMPrice.move
#print axioms RAMPrice.path
#print axioms RAMPrice.sameBitmap
#print axioms RAMPrice.copyTree
#print axioms RAMPrice.glue
#print axioms RAMPrice.ledger
#print axioms RAMPrice.noDomination
#print axioms RAMPrice.balanced
#print axioms RAMPrice.uniqueAfterOffset
#print axioms RAMPrice.spare
#print axioms RAMPrice.periodDivisor


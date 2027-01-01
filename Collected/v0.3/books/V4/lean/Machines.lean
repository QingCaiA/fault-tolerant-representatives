import Std

/- Local correctness invariants of the three binary tables in Sections 6 and 8.
   Indices start at one on each track. Each result states the exact interface
   it needs from the parser. No automaton library or generated data is used. -/
namespace VolumeIV.Machines

/-- The first blank is at k+1 on a track of length k. -/
theorem firstBlank (m k : Nat) (h : k < m) :
    1 ≤ m - k ∧ m + 1 - (k + 1) = m - k ∧ m + 1 - (m - k) = k + 1 := by
  omega

/-- Interpret a single marked bit on the actual set of occupied columns. -/
def Hot (len hit j : Nat) : Prop := 1 ≤ j ∧ j ≤ len ∧ j = hit

theorem hot_equal {n a b : Nat} (lo : 1 ≤ a) (hi : a ≤ n) :
    (∀ j, Hot n a j ↔ Hot n b j) ↔ a = b := by
  constructor
  · intro h
    exact ((h a).mp ⟨lo, hi, rfl⟩).2.2
  · intro h
    subst b
    intro j
    exact Iff.rfl

/-- A complete guard and its earlier partial cell. The input satisfies
    the block alignment condition q ≥ p + h from the disjoint test. -/
theorem guard_bits (m J I h p q : Nat) (hh : 1 ≤ h) (hi : J < I)
    (gap : J + h + 1 ≤ I) (hp : I ≤ p) (hl : h + 2 ≤ J) (fresh : p + h ≤ q)
    (len : q + J = m + h) :
    3 ≤ q - (J + h) + 1 ∧ m - I + 1 ≤ q ∧
    ( (∀ j, Hot q (m - I + 1) j ↔ Hot q (q - (J+h) + 1) j) ↔ I = 2*J ) := by
  have h1 : 1 ≤ m-I+1 := by omega
  have h2 : m-I+1 ≤ q := by omega
  refine ⟨by omega, h2, ?_⟩
  rw [hot_equal h1 h2]
  omega

/-- One must charge a missing slot of the same residue. A name from a
    preceding trigger is shorter than the next unissued slot. -/
theorem hit_in_order {n : Nat} {take slot : Nat → Nat}
    (unique : ∀ i j, i < n → j < n → take i = take j → i = j)
    (past : ∀ i, i < n → ∃ j, j ≤ i ∧ take i = slot j) :
    ∀ i, i < n → take i = slot i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨j, hj, he⟩ := past i hi
    by_cases heq : j = i
    · exact he.trans (congrArg slot heq)
    · have lt : j < i := by omega
      have hji : i = j := unique i j hi (by omega) (he.trans (ih j lt (by omega)).symm)
      omega

/-- Cell coordinates of the comparison construction. delta is the bit
    added to the chosen old boundary, rho selects the early trigger. -/
theorem sixteen (e s V delta rho r : Nat)
    (old : 4 ≤ V) (before : V ≤ s) (later : s < e)
    (bit : delta ≤ 1) (pick : rho ≤ 1) (rlo : 2 ≤ r) (rhi : r ≤ 5) :
    let m := 16*e-rho
    let k := 16*(e-V-delta)+r
    2 ≤ k ∧ k < m ∧ m-k+r+rho = 16*V+16*delta ∧
    16*V ≤ m-k+6 ∧ m-k ≤ 16*V+14 ∧
    (∀ target : Nat, k = 16*target+r ↔ e = target+V+delta) := by
  dsimp
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro target
  omega

/-- In units of cells, three final hole equations compare two codes. -/
theorem final_compare (A B t v : Nat)
    (hI : t = B + A) (hJ : v = B + B) (hK : v = t + A) :
    B = 2*A ∧ t = 3*A ∧ v = 4*A := by
  omega

/-- Signed arithmetic prevents negative updates from saturating at zero.
    Virtual predecessors carry delta=0. Real predecessors satisfy V<s. -/
theorem eight (S V s t v delta eta : Int) (lo : 0 ≤ S) (ord : S ≤ V)
    (old : V < s ∨ (V ≤ s ∧ delta = 0)) (two : s + 2 ≤ t)
    (pos : s ≤ v) (mark : v < t) (cmd : -1 ≤ delta ∧ delta ≤ 1)
    (mode : eta = 0 ∨ eta = 1) :
    let a := 8*s+2
    let w := 8*v+4
    let mA := 8*t+eta
    let mW := 8*t+1-eta
    let kA := 8*(t-V-2-delta)+2
    let kW := 8*(t-S-2)+4
    a < w ∧ w < 8*t ∧ 2 ≤ kA ∧ kA < mA ∧ 4 ≤ kW ∧ kW < mW ∧
    mA-kA = 8*V+14+8*delta+eta ∧ mW-kW = 8*S+13-eta ∧
    ((kA = a ∧ kW = w) ↔ (t = s+V+2+delta ∧ v-s = V-S+delta)) := by
  dsimp
  omega

theorem pair_depth (S s t v d : Int) (old : d ≤ 8*S) (nn : 0 ≤ d)
    (start : s ≤ v) (endMark : t-v = S+2) :
    8*s+1 < 8*s+2+d ∧ 8*s+2+d < 8*v+4+d ∧ 8*v+4+d + 12 ≤ 8*t := by
  omega

/-- Names are cleared and reassigned by disjoint two-cycles. The update
    has an explicit inverse without any finiteness assumption on the domain. -/
theorem swapped_inverse {X Y : Type} (f : X → Y) (g : Y → X)
    (lf : ∀ x, g (f x) = x) (rt : ∀ y, f (g y) = y)
    (swap : X → X) (twice : ∀ x, swap (swap x) = x) :
    (∀ x, swap (g (f (swap x))) = x) ∧ (∀ y, f (swap (swap (g y))) = y) := by
  constructor
  · intro x
    rw [lf, twice]
  · intro y
    rw [twice, rt]

#print axioms firstBlank
#print axioms hot_equal
#print axioms guard_bits
#print axioms hit_in_order
#print axioms sixteen
#print axioms final_compare
#print axioms eight
#print axioms pair_depth
#print axioms swapped_inverse

end VolumeIV.Machines

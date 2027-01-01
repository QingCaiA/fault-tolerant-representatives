import Joint

/-!
E.3. Rational accounting, with positive denominators and no normalization.
Fractions are compared by cross multiplication. Distinct representations
are allowed even within a single class. Only the values on the menu matter.
A single weight unit works for both tables and a separate price unit works
for all comparisons, including ties and negative original prices.
-/
namespace RAMScale
open RAMLedger
variable {R W Q : Type}

structure UnitDen where
  val : Nat
  pos : 0 < val

def one : UnitDen := ⟨1, by decide⟩

def times (a b : UnitDen) : UnitDen := ⟨a.val * b.val, Nat.mul_pos a.pos b.pos⟩

def common (d : R → UnitDen) : List R → UnitDen
  | [] => one
  | r :: rs => times (d r) (common d rs)

theorem divides (d : R → UnitDen) (rs : List R) {r : R} (h : r ∈ rs) :
    (d r).val ∣ (common d rs).val := by
  induction rs with
  | nil => simp at h
  | cons x xs ih =>
    rw [common]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

structure Mass where
  num : Nat
  den : UnitDen

structure Price where
  num : Int
  den : UnitDen

def Same (a b : Mass) := a.num * b.den.val = b.num * a.den.val

def AtMost (a b : Price) := a.num * (b.den.val : Int) ≤ b.num * (a.den.val : Int)

def plus (a b : Mass) : Mass :=
  ⟨a.num * b.den.val + b.num * a.den.val, times a.den b.den⟩

def measure (w : R → Mass) (ok : R → Bool) : List R → Mass
  | [] => ⟨0, one⟩
  | r :: rs => if ok r then plus (w r) (measure w ok rs) else measure w ok rs

def units (d : UnitDen) (a : Mass) : Nat := a.num * (d.val / a.den.val)
def ticks (d : UnitDen) (a : Price) : Int := a.num * ((d.val / a.den.val : Nat) : Int)

/-- A representation in the chosen unit is exact even when the fraction
itself has not been reduced. This invariant is stable under sums. -/
def Represents (d : UnitDen) (a : Mass) (u : Nat) := u * a.den.val = a.num * d.val

theorem clearMass {a : Mass} {d : UnitDen} (h : a.den.val ∣ d.val) :
    Represents d a (units d a) := by
  unfold Represents units
  rw [Nat.mul_assoc, Nat.div_mul_cancel h]

theorem clearPrice {a : Price} {d : UnitDen} (h : a.den.val ∣ d.val) :
    ticks d a * (a.den.val : Int) = a.num * (d.val : Int) := by
  unfold ticks
  rw [Int.mul_assoc, ← Int.ofNat_mul, Nat.div_mul_cancel h]

theorem priceOrder {a b : Price} {d : UnitDen}
    (ha : a.den.val ∣ d.val) (hb : b.den.val ∣ d.val) :
    ticks d a ≤ ticks d b ↔ AtMost a b := by
  have step (u v : Price) (h : u.den.val ∣ d.val) :
      ticks d u * ((u.den.val : Int) * v.den.val) = u.num * v.den.val * d.val := by
    rw [← Int.mul_assoc, clearPrice h, Int.mul_right_comm]
  have pair : 0 < (a.den.val : Int) * b.den.val :=
    Int.mul_pos (Int.ofNat_pos.mpr a.den.pos) (Int.ofNat_pos.mpr b.den.pos)
  have pd := Int.ofNat_pos.mpr d.pos
  unfold AtMost
  constructor
  · intro le
    have t := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt pair)
    rw [step a b ha, Int.mul_comm (a.den.val : Int) _, step b a hb] at t
    exact Int.le_of_mul_le_mul_right t pd
  · intro le
    apply Int.le_of_mul_le_mul_right _ pair
    rw [step a b ha, Int.mul_comm (a.den.val : Int) _, step b a hb]
    exact Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt pd)

theorem positive {d : UnitDen} {a : Mass} {u : Nat} (h : Represents d a u) :
    0 < u ↔ 0 < a.num := by
  unfold Represents at h
  constructor
  · intro pos
    have p := Nat.mul_pos pos a.den.pos
    rw [h] at p
    exact Nat.pos_of_mul_pos_right p
  · intro pos
    have p := Nat.mul_pos pos d.pos
    rw [← h] at p
    exact Nat.pos_of_mul_pos_right p

theorem plusExact {d : UnitDen} {a b : Mass} {u v : Nat}
    (ha : Represents d a u) (hb : Represents d b v) :
    Represents d (plus a b) (u + v) := by
  simp only [Represents, plus, times] at *
  rw [Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc, ha, Nat.mul_right_comm a.num,
    Nat.mul_comm a.den.val, ← Nat.mul_assoc v, hb, Nat.mul_right_comm b.num]

theorem measureExact {d : UnitDen} {w : R → Mass} {u : R → Nat}
    (ok : R → Bool) (rs : List R)
    (exactRows : ∀ r ∈ rs, Represents d (w r) (u r)) :
    Represents d (measure w ok rs) (total rs u ok) := by
  induction rs with
  | nil => simp [Represents, measure, total]
  | cons x xs ih =>
    have hx := exactRows x (by simp)
    have rest := ih (fun r hr => exactRows r (by simp [hr]))
    change Represents d _ ((if ok x then u x else 0) + total xs u ok)
    cases eq : ok x with
    | true => simpa only [measure, eq, if_true] using plusExact hx rest
    | false => simpa [measure, eq] using rest

theorem sameIff {d : UnitDen} {a b : Mass} {u v : Nat}
    (ha : Represents d a u) (hb : Represents d b v) :
    u = v ↔ Same a b := by
  unfold Represents at ha hb
  unfold Same
  have step : u * (a.den.val * b.den.val) = a.num * b.den.val * d.val := by
    rw [← Nat.mul_assoc, ha, Nat.mul_right_comm]
  have flip : v * (a.den.val * b.den.val) = b.num * a.den.val * d.val := by
    rw [Nat.mul_comm a.den.val, ← Nat.mul_assoc, hb, Nat.mul_right_comm]
  constructor
  · intro eq
    apply Nat.mul_right_cancel d.pos
    rw [← step, ← flip, eq]
  · intro eq
    apply Nat.mul_right_cancel (Nat.mul_pos a.den.pos b.den.pos)
    rw [step, flip, eq]

def WinsQ (menu : List R) (cost : R → Price) (ok : R → Bool) (x : R) : Prop :=
  x ∈ menu ∧ ok x = true ∧ ∀ y ∈ menu, ok y = true → AtMost (cost x) (cost y)

structure AccountsQ (menu rows : List R) (base w : R → Mass)
    (cost : R → Price) (cls : R → W) (test : Q → W → Bool) : Prop where
  nonempty : rows ≠ []
  nodup : rows.Nodup
  subset : rows ⊆ menu
  positive : ∀ x ∈ rows, 0 < (w x).num
  mass : ∀ q, Same (measure w (test q ∘ cls) rows) (measure base (test q ∘ cls) menu)
  witness : ∀ q, ∀ i ∈ menu, test q (cls i) = true →
    ∃ x ∈ rows, WinsQ menu cost (test q ∘ cls) x

def priceDen (menu : List R) (c : R → Price) := common (fun r => (c r).den) menu

def scaledCost (menu : List R) (c : R → Price) := ticks (priceDen menu c) ∘ c

theorem winnerIff (menu : List R) (cost : R → Price) (ok : R → Bool) (x : R) :
    Wins menu (scaledCost menu cost) ok x ↔ WinsQ menu cost ok x := by
  have dom (y : R) (hy : y ∈ menu) : (cost y).den.val ∣ (priceDen menu cost).val :=
    divides (fun r => (cost r).den) menu hy
  constructor
  · rintro ⟨hx, yes, best⟩
    exact ⟨hx, yes, fun y hy pass =>
      (priceOrder (dom x hx) (dom y hy)).mp (best y hy pass)⟩
  · rintro ⟨hx, yes, best⟩
    exact ⟨hx, yes, fun y hy pass =>
      (priceOrder (dom x hx) (dom y hy)).mpr (best y hy pass)⟩

theorem accountsIff {menu rows : List R} {base w : R → Mass} {a u : R → Nat}
    {d : UnitDen} (cost : R → Price) (cls : R → W) (test : Q → W → Bool)
    (orig : ∀ r ∈ menu, Represents d (base r) (a r))
    (new : ∀ r ∈ rows, Represents d (w r) (u r)) :
    Accounts menu rows a u (scaledCost menu cost) cls test ↔
    AccountsQ menu rows base w cost cls test := by
  constructor
  · intro h
    refine ⟨h.nonempty, h.nodup, h.subset,
      fun r hr => (positive (new r hr)).mp (h.positive r hr), ?_, ?_⟩
    · intro q
      exact (sameIff (measureExact _ rows new) (measureExact _ menu orig)).mp (h.mass q)
    · intro q i hi pass
      obtain ⟨x, hx, win⟩ := h.witness q i hi pass
      exact ⟨x, hx, (winnerIff _ _ _ _).mp win⟩
  · intro h
    refine ⟨h.nonempty, h.nodup, h.subset,
      fun r hr => (positive (new r hr)).mpr (h.positive r hr), ?_, ?_⟩
    · intro q
      exact (sameIff (measureExact _ rows new) (measureExact _ menu orig)).mpr (h.mass q)
    · intro q i hi pass
      obtain ⟨x, hx, win⟩ := h.witness q i hi pass
      exact ⟨x, hx, (winnerIff _ _ _ _).mpr win⟩

theorem clearAccounts {menu rows : List R} {base w : R → Mass}
    {cost : R → Price} {cls : R → W} {test : Q → W → Bool}
    (h : AccountsQ menu rows base w cost cls test) :
    ∃ d : UnitDen, (∀ r ∈ menu, Represents d (base r) (units d (base r))) ∧
      (∀ r ∈ rows, Represents d (w r) (units d (w r))) ∧
      Accounts menu rows (units d ∘ base) (units d ∘ w) (scaledCost menu cost) cls test := by
  let a := common (fun r => (base r).den) menu
  let b := common (fun r => (w r).den) rows
  let d := times a b
  have orig (r : R) (hr : r ∈ menu) : Represents d (base r) (units d (base r)) :=
    clearMass (Nat.dvd_trans (divides (fun r => (base r).den) menu hr)
      (Nat.dvd_mul_right a.val b.val))
  have new (r : R) (hr : r ∈ rows) : Represents d (w r) (units d (w r)) :=
    clearMass (Nat.dvd_trans (divides (fun r => (w r).den) rows hr)
      (Nat.dvd_mul_left b.val a.val))
  exact ⟨d, orig, new, (accountsIff (a := units d ∘ base) (u := units d ∘ w)
    cost cls test orig new).mpr h⟩

/-- The unchanged menu is interpreted at its original scale. -/
theorem restore {menu rows : List R} {base : R → Mass} {a u : R → Nat}
    {cost : R → Price} {cls : R → W} {test : Q → W → Bool}
    {d : UnitDen} (orig : ∀ r ∈ menu, Represents d (base r) (a r))
    (h : Accounts menu rows a u (scaledCost menu cost) cls test) :
    AccountsQ menu rows base (fun r => ⟨u r, d⟩) cost cls test :=
  (accountsIff (a := a) (u := u) (w := fun r => ⟨u r, d⟩)
    cost cls test orig (fun _ _ => rfl)).mp h

end RAMScale
#print axioms RAMScale.divides
#print axioms RAMScale.clearMass
#print axioms RAMScale.clearPrice
#print axioms RAMScale.priceOrder
#print axioms RAMScale.positive
#print axioms RAMScale.plusExact
#print axioms RAMScale.measureExact
#print axioms RAMScale.sameIff
#print axioms RAMScale.winnerIff
#print axioms RAMScale.accountsIff
#print axioms RAMScale.clearAccounts
#print axioms RAMScale.restore

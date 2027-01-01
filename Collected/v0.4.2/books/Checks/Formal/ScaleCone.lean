import Scale

/-!
A homogeneous rationality lemma by elimination, using only Std.
For a finite family of integral linear forms, feasibility over an ordered
additive group with a positive distinguished coordinate implies feasibility
over the integers with a positive distinguished coordinate. Each step
rescales the whole suffix. No compactness or optimization oracle is used.
-/
namespace RAMCone

variable {I R A : Type}

/-- Insert a coordinate after the constraints on the suffix are solved.
The selected point is either an existing point or the boundary of a new
constraint. The denominator is positive even when all slopes vanish. -/
theorem interpolate (xs : List I) (a b : I → Int)
    (zero : ∀ i ∈ xs, a i = 0 → 0 ≤ b i)
    (cross : ∀ i ∈ xs, ∀ j ∈ xs, 0 < a i → a j < 0 →
      a j * b i ≤ a i * b j) :
    ∃ x d : Int, 0 < d ∧ ∀ i ∈ xs, 0 ≤ a i * x + b i * d := by
  induction xs with
  | nil => exact ⟨0, 1, by decide, by simp⟩
  | cons h xs ih =>
    obtain ⟨x, d, pd, good⟩ := ih (fun i hi => zero i (by simp [hi]))
      (fun i hi j hj => cross i (by simp [hi]) j (by simp [hj]))
    by_cases hit : 0 ≤ a h * x + b h * d
    · refine ⟨x, d, pd, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | mem
      · exact hit
      · exact good i mem
    have left (i : I) (hi : i ∈ xs) (ph : 0 < a h) (pi : 0 < a i) :
        a i * b h ≤ a h * b i := by
      have u := Int.mul_nonneg (Int.le_of_lt ph) (good i hi)
      have v := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (show a h * x + b h * d < 0 by omega))
        (Int.le_of_lt pi)
      rw [Int.mul_add, Int.mul_left_comm (a h) (a i), ← Int.mul_assoc (a h) (b i)] at u
      rw [Int.mul_zero, Int.mul_add, ← Int.mul_assoc (a i) (b h)] at v
      apply Int.le_of_mul_le_mul_right _ pd
      omega
    have right (i : I) (hi : i ∈ xs) (nh : a h < 0) (ni : a i < 0) :
        a h * b i ≤ a i * b h := by
      have u := Int.mul_nonneg (Int.neg_nonneg_of_nonpos (Int.le_of_lt nh)) (good i hi)
      have v := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (show a h * x + b h * d < 0 by omega))
        (Int.neg_nonneg_of_nonpos (Int.le_of_lt ni))
      rw [Int.neg_mul, Int.mul_add, Int.mul_left_comm (a h) (a i), ← Int.mul_assoc (a h) (b i)] at u
      rw [Int.mul_zero, Int.neg_mul, Int.mul_add, ← Int.mul_assoc (a i) (b h)] at v
      apply Int.le_of_mul_le_mul_right _ pd
      omega
    by_cases ph : 0 < a h
    · refine ⟨-b h, a h, ph, ?_⟩
      intro i hi
      rw [Int.mul_neg, Int.mul_comm (b i)]
      rcases List.mem_cons.mp hi with rfl | mem
      · omega
      by_cases pi : 0 < a i
      · have t := left i mem ph pi
        omega
      by_cases ni : a i < 0
      · have t := cross h (by simp) i hi ph ni
        omega
      have eq : a i = 0 := by omega
      have t := Int.mul_nonneg (Int.le_of_lt ph) (zero i hi eq)
      rw [eq, Int.zero_mul]
      omega
    · have nh : a h < 0 := by
        by_cases hn : a h = 0
        · have t := Int.mul_nonneg (zero h (by simp) hn) (Int.le_of_lt pd)
          rw [hn, Int.zero_mul] at hit
          omega
        omega
      refine ⟨b h, -a h, Int.neg_pos_of_neg nh, ?_⟩
      intro i hi
      rw [Int.mul_neg, Int.mul_comm (b i)]
      rcases List.mem_cons.mp hi with rfl | mem
      · omega
      by_cases ni : a i < 0
      · have t := right i mem nh ni
        omega
      by_cases pi : 0 < a i
      · have t := cross i hi h (by simp) pi nh
        omega
      have eq : a i = 0 := by omega
      have t := Int.mul_nonneg (Int.neg_nonneg_of_nonpos (Int.le_of_lt nh)) (zero i hi eq)
      rw [Int.neg_mul] at t
      rw [eq, Int.zero_mul]
      omega

/-- Portion of ordered additive group arithmetic used in the elimination.
'positive' here includes zero. No division or completeness is assumed. -/
structure Space (A : Type) where
  zero : A
  add : A → A → A
  mul : Int → A → A
  nn : A → Prop
  addZero : ∀ u, add zero u = u
  zeroMul : ∀ u, mul 0 u = zero
  addMul : ∀ k l u, mul (k+l) u = add (mul k u) (mul l u)
  mulAdd : ∀ k u v, mul k (add u v) = add (mul k u) (mul k v)
  mulMul : ∀ k l u, mul (k*l) u = mul k (mul l u)
  shuffle : ∀ t u v w, add (add t u) (add v w) = add (add t v) (add u w)
  coneAdd : ∀ u v, nn u → nn v → nn (add u v)
  coneMul : ∀ k u, 0 ≤ k → nn u → nn (mul k u)

def ints : Space Int where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  nn := (0 ≤ ·)
  addZero := Int.zero_add
  zeroMul := Int.zero_mul
  addMul := Int.add_mul
  mulAdd := Int.mul_add
  mulMul := Int.mul_assoc
  shuffle := by intros; omega
  coneAdd := fun _ _ => Int.add_nonneg
  coneMul := fun _ _ => Int.mul_nonneg

/-- 'none' is the distinguished positive coordinate. -/
abbrev Form (R : Type) := Option R → Int

def value (s : Space A) (w : R → A) (e : A) (t : Form R) : List R → A
  | [] => s.mul (t none) e
  | x :: xs => s.add (s.mul (t (some x)) (w x)) (value s w e t xs)

def mix (k l : Int) (t u : Form R) : Form R := fun i => k * t i + l * u i

theorem linear (s : Space A) (w : R → A) (e : A) (t u : Form R) (k l : Int) (rs : List R) :
    value s w e (mix k l t u) rs =
      s.add (s.mul k (value s w e t rs)) (s.mul l (value s w e u rs)) := by
  induction rs with
  | nil => simp only [value, mix, s.addMul, s.mulMul]
  | cons x xs ih =>
    simp only [value, ih]
    simp only [mix, s.addMul, s.mulMul, s.mulAdd]
    exact s.shuffle _ _ _ _

private theorem scaled (w : R → Int) (e : Int) (t : Form R) (rs : List R)
    (v : R → Int) (d : Int) (h : ∀ x ∈ rs, v x = w x * d) :
    value ints v (e*d) t rs = value ints w e t rs * d := by
  induction rs with
  | nil => simp only [value, ints, Int.mul_assoc]
  | cons x xs ih =>
    simp only [value, ih (fun y hy => h y (by simp [hy])), h x (by simp)]
    simp only [ints, Int.add_mul, Int.mul_assoc]

def project (x : R) (ts : List (Form R)) : List (Form R) :=
  (ts.filter fun t => decide (t (some x) = 0)) ++
  ((ts.filter fun t => decide (0 < t (some x))).flatMap fun t =>
    (ts.filter fun u => decide (u (some x) < 0)).map fun u =>
      mix (-u (some x)) (t (some x)) t u)

private theorem projectOK (s : Space A) (w : R → A) (e : A) (x : R)
    (rs : List R) (ts : List (Form R))
    (h : ∀ t ∈ ts, s.nn (value s w e t (x :: rs))) :
    ∀ t ∈ project x ts, s.nn (value s w e t rs) := by
  intro v hv
  rcases List.mem_append.mp hv with a | a
  · obtain ⟨mem, z⟩ := List.mem_filter.mp a
    have ok := h v mem
    rw [value, of_decide_eq_true z, s.zeroMul, s.addZero] at ok
    exact ok
  obtain ⟨t, ht, both⟩ := List.mem_flatMap.mp a
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp both
  obtain ⟨mt, pt⟩ := List.mem_filter.mp ht
  obtain ⟨mu, nu⟩ := List.mem_filter.mp hu
  have pu := Int.neg_pos_of_neg (of_decide_eq_true nu)
  have ok := s.coneAdd _ _
    (s.coneMul _ _ (Int.le_of_lt pu) (h t mt))
    (s.coneMul _ _ (Int.le_of_lt (of_decide_eq_true pt)) (h u mu))
  have z : mix (-u (some x)) (t (some x)) t u (some x) = 0 := by
    rw [mix, Int.neg_mul, Int.mul_comm]
    omega
  rw [← linear, value, z, s.zeroMul, s.addZero] at ok
  exact ok

/-- 'e' is any strictly positive unit in the source. The conclusion
selects a fresh positive integer unit and integer coordinates together. -/
theorem integral (s : Space A) (w : R → A) (e : A)
    (anchor : ∀ k, s.nn (s.mul k e) → 0 ≤ k)
    (rs : List R) (nd : rs.Nodup) (ts : List (Form R))
    (h : ∀ t ∈ ts, s.nn (value s w e t rs)) :
    ∃ (v : R → Int) (d : Int), 0 < d ∧ ∀ t ∈ ts, 0 ≤ value ints v d t rs := by
  classical
  induction rs generalizing ts with
  | nil =>
    refine ⟨fun _ => 0, 1, by decide, ?_⟩
    intro t ht
    simpa only [value, ints, Int.mul_one] using anchor (t none) (h t ht)
  | cons x xs ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nd
    obtain ⟨u, b, pb, good⟩ := ih unique (project x ts) (projectOK s w e x xs ts h)
    have zero (t : Form R) (ht : t ∈ ts) (z : t (some x) = 0) :
        0 ≤ value ints u b t xs :=
      good t (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨ht, decide_eq_true z⟩)))
    have cross (t : Form R) (ht : t ∈ ts) (r : Form R) (hr : r ∈ ts)
        (pt : 0 < t (some x)) (nr : r (some x) < 0) :
        r (some x) * value ints u b t xs ≤ t (some x) * value ints u b r xs := by
      have proj := good (mix (-r (some x)) (t (some x)) t r)
        (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
          ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true pt⟩, List.mem_map.mpr
            ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true nr⟩, rfl⟩⟩)))
      rw [linear] at proj
      change 0 ≤ -r (some x) * _ + t (some x) * _ at proj
      rw [Int.neg_mul] at proj
      omega
    obtain ⟨y, d, pd, bounds⟩ := interpolate ts (fun t => t (some x))
      (fun t => value ints u b t xs) zero cross
    let v := fun z => if z = x then y else u z * d
    have rest (z : R) (hz : z ∈ xs) : v z = u z * d := by
      have ne : z ≠ x := fun eq => absent (eq ▸ hz)
      simp [v, ne]
    refine ⟨v, b*d, Int.mul_pos pb pd, ?_⟩
    intro t ht
    rw [value, scaled u b t xs v d rest, show v x = y by simp [v]]
    exact bounds t ht

open RAMScale RAMLedger
variable {Q W : Type}

def cols (rs : List R) : List (Option R) := none :: rs.map some

private theorem distinctCols (rs : List R) (nd : rs.Nodup) : (cols rs).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp, ?_⟩
  induction rs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nd
    simp [absent, ih unique]

/-- A coordinate must be at least the distinguished positive unit. -/
def margin [DecidableEq I] (i : I) : Form I
  | none => -1
  | some j => if i = j then 1 else 0

theorem marginValue [DecidableEq I] (rs : List I) (nd : rs.Nodup) (v : I → Int)
    (d : Int) (i : I) :
    value ints v d (margin i) rs = (if i ∈ rs then v i else 0) - d := by
  induction rs with
  | nil => simp [margin, value, ints]
  | cons x xs ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nd
    rw [value, ih unique]
    by_cases h : i = x
    · subst x
      simp [margin, absent, ints]
      omega
    · simp [margin, h, ints]

/-- Coefficients for a tested sum minus the cleared menu total times
a positive scale coordinate. The outer 'none' is the margin coordinate,
'some none' is the scale, and 'some (some r)' is table row r. -/
def equation (ok : R → Bool) (target : Nat) : Form (Option R)
  | none => 0
  | some none => -(target : Int)
  | some (some x) => if ok x then 1 else 0

def reverseForm (t : Form I) : Form I := fun i => -t i

theorem reversed (t : Form I) (v : I → Int) (d : Int) (rs : List I) :
    value ints v d (reverseForm t) rs = -value ints v d t rs := by
  induction rs with
  | nil => simp [value, reverseForm, ints, Int.neg_mul]
  | cons x xs ih =>
    rw [value, value, ih]
    simp only [reverseForm, ints, Int.neg_mul]
    omega

theorem equationValue (ok : R → Bool) (target : Nat) (v : Option R → Int)
    (d : Int) (rs : List R) (positive : ∀ r ∈ rs, 0 < v (some r)) :
    value ints v d (equation ok target) (cols rs) =
      (total rs (fun r => (v (some r)).toNat) ok : Int) - (target : Int) * v none := by
  have tail :
      value ints v d (equation ok target) (rs.map some) =
        (total rs (fun r => (v (some r)).toNat) ok : Int) := by
    induction rs with
    | nil => simp [total, value, equation, ints]
    | cons x xs ih =>
      rw [List.map_cons, value, ih (fun r hr => positive r (by simp [hr]))]
      have h := Int.toNat_of_nonneg (Int.le_of_lt (positive x (by simp)))
      cases eq : ok x <;> simp [equation, ints, total, eq, h]
  rw [cols, value, tail]
  simp only [equation, ints, Int.neg_mul]
  omega

def rowsystem [DecidableEq R] (rs : List R) (qs : List Q)
    (ok : Q → R → Bool) (target : Q → Nat) : List (Form (Option R)) :=
  ((cols rs).map margin) ++
    (qs.flatMap fun q => [equation (ok q) (target q), reverseForm (equation (ok q) (target q))])

/-- Input is an ordinary finite system of homogeneous inequalities
interpreted in s. The margin separates every row and the scale from zero.
A queried equality is the pair of opposite weak inequalities. -/
def Feasible [DecidableEq R] (s : Space A) (rs : List R) (qs : List Q)
    (ok : Q → R → Bool) (target : Q → Nat) : Prop :=
  ∃ (w : Option R → A) (e : A), (∀ k, s.nn (s.mul k e) → 0 ≤ k) ∧
    ∀ t ∈ rowsystem rs qs ok target, s.nn (value s w e t (cols rs))

theorem rationalize [DecidableEq R] (s : Space A) (rs : List R) (nd : rs.Nodup)
    (qs : List Q) (all : ∀ q, q ∈ qs) (ok : Q → R → Bool) (target : Q → Nat)
    (h : Feasible s rs qs ok target) :
    ∃ (u : R → Nat) (p : UnitDen), (∀ r ∈ rs, 0 < u r) ∧
      ∀ q, total rs u (ok q) = target q * p.val := by
  obtain ⟨w, e, anchor, sat⟩ := h
  have distinct := distinctCols rs nd
  obtain ⟨v, d, pd, good⟩ := integral s w e anchor (cols rs) distinct _ sat
  have pos (i : Option R) (hi : i ∈ cols rs) : 0 < v i := by
    have a := good (margin i) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, hi, rfl⟩)))
    rw [marginValue _ distinct, if_pos hi] at a
    omega
  have ps := pos none (by simp [cols])
  have pr (r : R) (hr : r ∈ rs) := pos (some r) (by simp [cols, hr])
  let p : UnitDen := ⟨(v none).toNat, by omega⟩
  let u := fun r => (v (some r)).toNat
  refine ⟨u, p, ?_, ?_⟩
  · intro r hr
    have t := pr r hr
    simp only [u]
    omega
  · intro q
    let t := equation (ok q) (target q)
    have low := good t (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨q, all q, by simp [t]⟩)))
    have high := good (reverseForm t) (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨q, all q, by simp [t]⟩)))
    rw [reversed] at high
    have z : value ints v d t (cols rs) = 0 := by omega
    unfold t at z
    rw [equationValue _ _ _ _ _ pr] at z
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_mul, show (p.val : Int) = v none from Int.toNat_of_nonneg (Int.le_of_lt ps)]
    exact Int.sub_eq_zero.mp z

def baseDen (menu : List R) (base : R → Mass) := common (fun r => (base r).den) menu

def targetMass (menu : List R) (base : R → Mass) (cls : R → W) (test : Q → W → Bool)
    (q : Q) := total menu (units (baseDen menu base) ∘ base) (test q ∘ cls)

private theorem totalTimes (rs : List R) (u : R → Nat) (p : Nat) (ok : R → Bool) :
    total rs (fun r => u r * p) ok = total rs u ok * p := by
  induction rs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.add_mul]
    split <;> simp

/-- No row is added or dropped. Menu weights and price witnesses are
unchanged. The multiplier need not equal the original one. -/
theorem fixedSupport [DecidableEq R] (s : Space A) (qs : List Q) (all : ∀ q, q ∈ qs)
    (menu rows : List R) (base : R → Mass) (cost : R → Price)
    (cls : R → W) (test : Q → W → Bool)
    (ne : rows ≠ []) (nd : rows.Nodup) (sub : rows ⊆ menu)
    (witness : ∀ q, ∀ i ∈ menu, test q (cls i) = true →
      ∃ x ∈ rows, WinsQ menu cost (test q ∘ cls) x)
    (h : Feasible s rows qs (fun q => test q ∘ cls) (targetMass menu base cls test)) :
    ∃ w : R → Mass, AccountsQ menu rows base w cost cls test := by
  obtain ⟨u, p, pos, mass⟩ := rationalize s rows nd qs all _ _ h
  let d := baseDen menu base
  let den := times d p
  let w : R → Mass := fun r => ⟨u r, den⟩
  let a := fun r => units d (base r) * p.val
  have orig (r : R) (hr : r ∈ menu) : Represents den (base r) (a r) := by
    have eq : Represents d (base r) (units d (base r)) :=
      clearMass (divides (fun r => (base r).den) menu hr)
    unfold Represents at eq
    change units d (base r) * p.val * (base r).den.val = (base r).num * (d.val * p.val)
    rw [Nat.mul_right_comm, eq, Nat.mul_assoc]
  have live (r : R) (_ : r ∈ rows) : Represents den (w r) (u r) := rfl
  refine ⟨w, ne, nd, sub, pos, ?_, witness⟩
  intro q
  apply (sameIff (measureExact (test q ∘ cls) rows live)
    (measureExact (test q ∘ cls) menu orig)).mp
  exact (mass q).trans (totalTimes menu (units d ∘ base) p.val (test q ∘ cls)).symm

/-- Differences need only be tested for nonnegativity. -/
def Below (s : Space A) (x y : A) := s.nn (s.add y (s.mul (-1) x))

/-- In an ordered additive group this says that no negative integer
multiple of the element is nonnegative. -/
def Strict (s : Space A) (x : A) := ∀ k, s.nn (s.mul k x) → 0 ≤ k

structure OrderFacts (s : Space A) : Prop where
  right : ∀ x, s.add x s.zero = x
  one : ∀ x, s.mul 1 x = x
  trivial : s.nn s.zero
  compare : ∀ x y, Below s x y ∨ Below s y x
  trans : ∀ x y z, Below s x y → Below s y z → Below s x z

private theorem least (s : Space A) (ord : OrderFacts s) (v : I → A)
    (i : I) (is : List I) (pos : ∀ j ∈ i :: is, Strict s (v j)) :
    ∃ e : A, Strict s e ∧ ∀ j ∈ i :: is, Below s e (v j) := by
  have refl (x : A) : Below s x x := (ord.compare x x).elim id id
  induction is generalizing i with
  | nil =>
    refine ⟨v i, pos i (by simp), ?_⟩
    intro j hj
    have eq : j = i := by simpa using hj
    rw [eq]
    exact refl _
  | cons y ys ih =>
    obtain ⟨e, pe, bound⟩ := ih y (fun j hj => pos j (List.mem_cons_of_mem _ hj))
    rcases ord.compare (v i) e with h | h
    · refine ⟨v i, pos i (by simp), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact refl _
      exact ord.trans _ _ _ h (bound j mem)
    · refine ⟨e, pe, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact h
      exact bound j mem

private theorem marginSource [DecidableEq I] (s : Space A) (ord : OrderFacts s)
    (v : I → A) (e : A) (rs : List I) (nd : rs.Nodup) (i : I) :
    value s v e (margin i) rs =
      s.add (if i ∈ rs then v i else s.zero) (s.mul (-1) e) := by
  induction rs with
  | nil => simp [margin, value, s.addZero]
  | cons x xs ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nd
    rw [value, ih unique]
    by_cases h : i = x
    · subst x
      simp [margin, absent, ord.one, s.addZero]
    · simp [margin, h, s.zeroMul, s.addZero]

def sumAt (s : Space A) (w : R → A) (ok : R → Bool) : List R → A
  | [] => s.zero
  | x :: xs => if ok x then s.add (w x) (sumAt s w ok xs) else sumAt s w ok xs

def coordinates (w : R → A) (unit : A) : Option R → A
  | none => unit
  | some r => w r

private theorem equationSource (s : Space A) (ord : OrderFacts s) (w : R → A)
    (e unit : A) (rs : List R) (ok : R → Bool) (n : Nat)
    (eq : sumAt s w ok rs = s.mul n unit) :
    value s (coordinates w unit) e (equation ok n) (cols rs) = s.zero := by
  have tail : value s (coordinates w unit) e (equation ok n) (rs.map some) =
      sumAt s w ok rs := by
    clear eq
    induction rs with
    | nil => simp [sumAt, equation, value, s.zeroMul]
    | cons x xs ih =>
      rw [List.map_cons, value, ih]
      cases h : ok x <;> simp [equation, coordinates, h, ord.one, s.zeroMul, s.addZero, sumAt]
  rw [cols, value, tail, eq]
  change s.add (s.mul (-(n : Int)) unit) (s.mul n unit) = s.zero
  rw [← s.addMul, show -(n : Int) + n = 0 by omega, s.zeroMul]

private theorem opposite (s : Space A) (ord : OrderFacts s) (w : I → A)
    (e : A) (rs : List I) (t : Form I) (eq : value s w e t rs = s.zero) :
    value s w e (reverseForm t) rs = s.zero := by
  have form : reverseForm t = mix (-1) 0 t t := by
    funext i
    simp [reverseForm, mix, Int.neg_one_mul]
  have mz : s.mul (-1) s.zero = s.zero := by
    have u := s.mulMul (-1) 0 e
    simpa only [Int.mul_zero, s.zeroMul] using u.symm
  rw [form, linear, eq, mz, s.zeroMul, ord.right]

/-- A finite positive solution of the actual test equations suffices.
The positive reference unit represents one step of the cleared menu
weights. The strict common lower margin is obtained inside the proof. -/
theorem fromPositive [DecidableEq R] (s : Space A) (ord : OrderFacts s)
    (rs : List R) (nd : rs.Nodup) (qs : List Q) (ok : Q → R → Bool)
    (target : Q → Nat) (w : R → A) (unit : A)
    (pu : Strict s unit) (pos : ∀ r ∈ rs, Strict s (w r))
    (eq : ∀ q, sumAt s w (ok q) rs = s.mul (target q) unit) :
    Feasible s rs qs ok target := by
  let v := coordinates w unit
  have pv (i : Option R) (hi : i ∈ cols rs) : Strict s (v i) := by
    cases i with
    | none => exact pu
    | some r => exact pos r (by simpa [cols] using hi)
  obtain ⟨e, pe, small⟩ := least s ord v none (rs.map some) pv
  refine ⟨v, e, pe, ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with hm | he
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    rw [marginSource s ord v e _ (distinctCols rs nd), if_pos hi]
    exact small i hi
  · obtain ⟨q, _, hit⟩ := List.mem_flatMap.mp he
    have z := equationSource s ord w e unit rs (ok q) (target q) (eq q)
    change value s v e _ _ = s.zero at z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · rw [z]
      exact ord.trivial
    · rw [opposite s ord v e _ _ z]
      exact ord.trivial

/-- Same support, same rational menu, and the actual existing price witnesses.
Only a linear order and the displayed additive arithmetic are used. -/
theorem positiveAccounts [DecidableEq R] (s : Space A) (ord : OrderFacts s)
    (qs : List Q) (all : ∀ q, q ∈ qs) (menu rows : List R)
    (base : R → Mass) (cost : R → Price)
    (cls : R → W) (test : Q → W → Bool)
    (ne : rows ≠ []) (nd : rows.Nodup) (sub : rows ⊆ menu)
    (witness : ∀ q, ∀ i ∈ menu, test q (cls i) = true →
      ∃ x ∈ rows, WinsQ menu cost (test q ∘ cls) x)
    (w : R → A) (unit : A) (pu : Strict s unit) (pos : ∀ r ∈ rows, Strict s (w r))
    (eq : ∀ q, sumAt s w (test q ∘ cls) rows =
      s.mul (targetMass menu base cls test q) unit) :
    ∃ v : R → Mass, AccountsQ menu rows base v cost cls test :=
  fixedSupport s qs all menu rows base cost cls test ne nd sub witness
    (fromPositive s ord rows nd qs _ _ w unit pu pos eq)

end RAMCone
#print axioms RAMCone.interpolate
#print axioms RAMCone.linear
#print axioms RAMCone.integral
#print axioms RAMCone.marginValue
#print axioms RAMCone.reversed
#print axioms RAMCone.equationValue
#print axioms RAMCone.rationalize
#print axioms RAMCone.fixedSupport
#print axioms RAMCone.fromPositive
#print axioms RAMCone.positiveAccounts

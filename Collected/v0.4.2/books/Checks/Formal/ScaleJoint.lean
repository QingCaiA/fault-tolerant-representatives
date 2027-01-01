import Scale

/-!
E.3. Equal sharing in the retained classes. An integer assignment is
refined by a single factor divisible by every nonempty survivor count.
Every source gives equal parts to all survivors of its class. The last
three theorems combine this construction with the actual row reductions.
-/
namespace RAMShare
open RAMScale RAMLedger RAMTable
variable {R W Q : Type} [DecidableEq W]

def seats (ys : List R) (cls : R → W) (c : W) : Nat :=
  total ys (fun _ => 1) (fun z => decide (cls z = c))

def seatDen (ys : List R) (cls : R → W) (c : W) : UnitDen :=
  ⟨max 1 (seats ys cls c), by omega⟩

def factor (ys : List R) (cls : R → W) : UnitDen :=
  common (seatDen ys cls ∘ cls) ys

private theorem seatPos (ys : List R) (cls : R → W) (y : R) (hy : y ∈ ys) :
    0 < seats ys cls (cls y) := by
  induction ys with
  | nil => simp at hy
  | cons x xs ih =>
    simp only [seats, total, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hy with rfl | hy
    · simp
      omega
    · exact Nat.add_pos_right _ (ih hy)

theorem seatsDivide (ys : List R) (cls : R → W) (c : W) (hit : ∃ y ∈ ys, cls y = c) :
    seats ys cls c ∣ (factor ys cls).val := by
  obtain ⟨y, hy, rfl⟩ := hit
  have h := divides (seatDen ys cls ∘ cls) ys hy
  simpa only [Function.comp_apply, seatDen, Nat.max_eq_right (seatPos ys cls y hy)] using h

/-- Contribution of one old row to the scaled numerator of each retained row. -/
def parts (ys : List R) (cls : R → W) (u : R → Nat) (x z : R) : Nat :=
  if cls z = cls x then u x * ((factor ys cls).val / seats ys cls (cls x)) else 0

def pool (ys : List R) (cls : R → W) (u : R → Nat) : List R → R → Nat
  | [], _ => 0
  | x :: xs, z => parts ys cls u x z + pool ys cls u xs z

theorem poolConstant (ys : List R) (cls : R → W) (u : R → Nat) (xs : List R)
    {y z : R} (eq : cls y = cls z) :
    pool ys cls u xs y = pool ys cls u xs z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pool, parts, eq, ih]

theorem poolPositive (ys : List R) (cls : R → W) (u : R → Nat) (xs : List R)
    {y : R} (hy : y ∈ ys) (hx : y ∈ xs) (pos : 0 < u y) :
    0 < pool ys cls u xs y := by
  induction xs with
  | nil => simp at hx
  | cons x xs ih =>
    rw [pool]
    rcases List.mem_cons.mp hx with rfl | hx
    · apply Nat.add_pos_left
      rw [parts, if_pos rfl]
      exact Nat.mul_pos pos (Nat.div_pos (Nat.le_of_dvd (factor ys cls).pos
        (seatsDivide ys cls _ ⟨y, hy, rfl⟩)) (seatPos _ _ _ hy))
    exact Nat.add_pos_right _ (ih hx)

private theorem totalAdd (ys : List R) (u v : R → Nat) (ok : R → Bool) :
    total ys (fun z => u z + v z) ok = total ys u ok + total ys v ok := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> omega

private theorem layer (xs : List R) (cls : R → W) (test : W → Bool)
    (c : W) (v : Nat) :
    total xs (fun z => if cls z = c then v else 0) (test ∘ cls) =
    (if test c then v else 0) * seats xs cls c := by
  induction xs with
  | nil => simp [total, seats]
  | cons x xs ih =>
    simp only [seats, total, List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih, Nat.mul_add]
    by_cases eq : cls x = c
    · simp [eq]
    · simp [eq]

theorem preserve (ys : List R) (cls : R → W) (u : R → Nat) (xs : List R)
    (cover : ∀ x ∈ xs, ∃ z ∈ ys, cls z = cls x) (test : W → Bool) :
    total ys (pool ys cls u xs) (test ∘ cls) = total xs u (test ∘ cls) * (factor ys cls).val := by
  induction xs with
  | nil =>
    have zero (rs : List R) : total rs (fun _ => 0) (test ∘ cls) = 0 := by
      induction rs with
      | nil => rfl
      | cons r rs ih => simpa [total] using ih
    simpa [total, pool] using zero ys
  | cons x xs ih =>
    have h := seatsDivide ys cls _ (cover x (by simp))
    have step : pool ys cls u (x :: xs) = fun z => parts ys cls u x z + pool ys cls u xs z := rfl
    rw [step, totalAdd ys (parts ys cls u x) (pool ys cls u xs),
      ih (fun r hr => cover r (by simp [hr]))]
    unfold parts
    rw [layer]
    change _ = ((if test (cls x) then u x else 0) + total xs u (test ∘ cls)) * _
    rw [Nat.add_mul]
    cases ht : test (cls x) <;> simp [Nat.mul_assoc, Nat.div_mul_cancel h]

def Uniform (ys : List R) (w : R → Mass) (cls : R → W) :=
  ∀ y ∈ ys, ∀ z ∈ ys, cls y = cls z → w y = w z

/-- Equal positive shares, including all class tests not required in
the menu contract. The assignment depends only on weights and support. -/
theorem equalize {menu xs ys : List R} {base w : R → Mass}
    {cost : R → Price} {cls : R → W} {test : Q → W → Bool}
    (a : AccountsQ menu xs base w cost cls test) (sub : ys.Sublist xs)
    (keep : KeepsMin xs ys cls (scaledCost menu cost)) :
    ∃ v : R → Mass, Uniform ys v cls ∧ AccountsQ menu ys base v cost cls test ∧
      ∀ t : W → Bool, Same (measure v (t ∘ cls) ys) (measure w (t ∘ cls) xs) := by
  classical
  obtain ⟨d, orig, live, integer⟩ := clearAccounts a
  let u := units d ∘ w
  let g := factor ys cls
  let den := times d g
  let v : R → Mass := fun r => ⟨pool ys cls u xs r, den⟩
  have cover (x : R) (hx : x ∈ xs) : ∃ z ∈ ys, cls z = cls x := by
    obtain ⟨z, hz, eq, _⟩ := keep x hx
    exact ⟨z, hz, eq⟩
  have lift {m : Mass} {k : Nat} (h : Represents d m k) : Represents den m (k * g.val) := by
    unfold Represents at h
    change k * g.val * m.den.val = m.num * (d.val * g.val)
    rw [Nat.mul_right_comm, h, Nat.mul_assoc]
  have out (r : R) (_ : r ∈ ys) : Represents den (v r) (pool ys cls u xs r) := rfl
  have old (r : R) (hr : r ∈ xs) : Represents d (w r) (u r) := live r hr
  have each (t : W → Bool) : Same (measure v (t ∘ cls) ys) (measure w (t ∘ cls) xs) := by
    exact (sameIff (measureExact (t ∘ cls) ys out)
      (lift (measureExact (t ∘ cls) xs old))).mp (preserve ys cls u xs cover t)
  have trimmed := trim_accounts integer sub keep
  refine ⟨v, fun y _ z _ eq => congrArg (fun n => Mass.mk n den)
    (poolConstant ys cls u xs eq), ?_, each⟩
  refine ⟨trimmed.nonempty, trimmed.nodup, trimmed.subset, ?_, ?_, ?_⟩
  · intro y hy
    exact poolPositive ys cls u xs hy (sub.subset hy) (integer.positive y (sub.subset hy))
  · intro q
    apply (sameIff (measureExact (test q ∘ cls) ys out)
      (lift (measureExact (test q ∘ cls) menu
        (u := units d ∘ base) orig))).mp
    rw [preserve ys cls u xs cover]
    exact congrArg (fun k => k * g.val) (integer.mass q)
  · intro q i hi pass
    obtain ⟨z, hz, best⟩ := trimmed.witness q i hi pass
    exact ⟨z, hz, (winnerIff _ _ _ _).mp best⟩

variable {V E K P I : Type} {T : Table R W}
variable {A : V → Type} {limit : Nat} {cap : V → Nat}
variable {proj : (v : V) → R → A v} {pin : R → E → Prop} {M : E → Prop}
variable {test : Q → W → Bool} {base w : R → Mass} {cost : R → Price}
variable [∀ v, DecidableEq (A v)]

/-- Install the cleared prices. Edge validity does not use the price field. -/
def priced (T : Table R W) (c : R → Price) : Table R W :=
  { T with cost := scaledCost T.raw c }

/-- All class totals agree with the deployed table. Only the specified
queries are required to agree with the full menu. -/
structure StaticQ (T : Table R W) (ys : List R) (base w v : R → Mass) (c : R → Price)
    (test : Q → W → Bool) (limit : Nat) (cap : V → Nat)
    (proj : (v : V) → R → A v) (pin : R → E → Prop) (M : E → Prop) : Prop where
  fit : Within ys limit cap proj pin M
  equal : Uniform ys v T.bitmap
  audit : AccountsQ T.raw ys base v c T.bitmap test
  totals : ∀ t : W → Bool,
    Same (measure v (t ∘ T.bitmap) ys) (measure w (t ∘ T.bitmap) T.old)

theorem attach {ys : List R} {F : I → Edge R W K P}
    (a : AccountsQ T.raw T.old base w cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M) (red : Reduction (priced T cost) F ys) :
    ∃ v, StaticQ T ys base w v cost test limit cap proj pin M := by
  obtain ⟨v, same, audit, totals⟩ := equalize a red.sub red.cheapest
  exact ⟨v, within_subtable fit red.sub, same, audit, totals⟩

omit [DecidableEq W] in
theorem validPriced {e : Edge R W K P} (cost : R → Price) (ok : Valid T T.old e) :
    Valid (priced T cost) (priced T cost).old e :=
  ⟨ok.stored, ok.unique, ok.decode, ok.serve⟩

theorem periodQ {p : Nat} {F : Fin p → Edge R W K P}
    (a : AccountsQ T.raw T.old base w cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M)
    (ok : ∀ i, Valid T T.old (F i)) :
    ∃ ys : List R, ∃ v, ys.length ≤ T.d * min T.d (p+1) ∧
      StaticQ T ys base w v cost test limit cap proj pin M ∧
      Reduction (priced T cost) F ys := by
  obtain ⟨ys, _, bound, red⟩ := periodBound (S := priced T cost) (F := F) (fun i => validPriced cost (ok i))
  obtain ⟨v, joint⟩ := attach (T := T) a fit red
  exact ⟨ys, v, bound, joint, red⟩

theorem noDateQ {e : Edge R W K P}
    (a : AccountsQ T.raw T.old base w cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M)
    (ok : Valid T T.old e) :
    ∃ ys : List R, ∃ v, ys.length ≤ min (2*T.d) (T.d^2) ∧
      StaticQ T ys base w v cost test limit cap proj pin M ∧
      Reduction (priced T cost) (fun _ : Fin 1 => e) ys := by
  obtain ⟨ys, bound, red⟩ := noDateBound (S := priced T cost) (e := e) (validPriced cost ok)
  obtain ⟨v, joint⟩ := attach (T := T) a fit red
  exact ⟨ys, v, bound, joint, red⟩

/-- Support and rational weights are chosen before the family of edges. -/
theorem squareQ (T : Table R W)
    (a : AccountsQ T.raw T.old base w cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M) :
    ∃ ys : List R, ∃ v, ys.length ≤ T.d^2 ∧
      StaticQ T ys base w v cost test limit cap proj pin M ∧
      ∀ {J B C : Type} (F : J → Edge R W B C),
        (∀ i, Valid T T.old (F i)) → Reduction (priced T cost) F ys := by
  obtain ⟨ys, _, bound, all⟩ := squareBound (priced T cost)
  have red := all (fun j : Empty => (j.elim : Edge R W Unit Unit)) (fun j => j.elim)
  obtain ⟨v, joint⟩ := attach (T := T) a fit red
  exact ⟨ys, v, bound, joint, fun F ok => all F (fun i => validPriced cost (ok i))⟩

end RAMShare
#print axioms RAMShare.seatsDivide
#print axioms RAMShare.poolConstant
#print axioms RAMShare.poolPositive
#print axioms RAMShare.preserve
#print axioms RAMShare.equalize
#print axioms RAMShare.attach
#print axioms RAMShare.periodQ
#print axioms RAMShare.noDateQ
#print axioms RAMShare.squareQ
#print axioms RAMShare.validPriced

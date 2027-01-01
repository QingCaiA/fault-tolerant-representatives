import Std

/-!
E.3. Static accounts of a subtable.

Rows have distinct original identifiers. The bitmap is their class label.
A query is a Boolean test on classes. Its domain can include the opening,
every ban and every original predecessor, including discarded rows.

Weights are natural numbers in common units, prices signed integers in
possibly different common units. For a finite rational instance the user
of the theorem clears denominators first. The conversion is external.
There is no assumption that the deployed table has the original mass of
each class: the hypothesis compares it to the menu only on required queries.
-/
namespace RAMLedger

variable {R W Q : Type}

/-- A retained identifier witnesses a minimum on the original query. -/
def Wins (menu : List R) (price : R → Int) (ok : R → Bool) (x : R) : Prop :=
  x ∈ menu ∧ ok x = true ∧ ∀ y ∈ menu, ok y = true → price x ≤ price y

/-- Retain at least one actual cheapest row of each class of the old table. -/
def KeepsMin (old kept : List R) (cls : R → W) (price : R → Int) : Prop :=
  ∀ x ∈ old, ∃ z ∈ kept, cls z = cls x ∧
    ∀ y ∈ old, cls y = cls x → price z ≤ price y

/- The running candidate is an actual row. Ties require no order on rows. -/
private def scan (price : R → Int) (x : R) : List R → R
  | [] => x
  | y :: ys => scan price (if price x ≤ price y then x else y) ys

private theorem scan_spec (price : R → Int) (x : R) (xs : List R) :
    scan price x xs ∈ x :: xs ∧ ∀ y ∈ x :: xs, price (scan price x xs) ≤ price y := by
  induction xs generalizing x with
  | nil => simp [scan]
  | cons a xs ih =>
    rw [scan]
    split
    · rename_i le
      obtain ⟨mem, best⟩ := ih x
      constructor
      · simp only [List.mem_cons] at mem ⊢
        exact mem.imp_right Or.inr
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact best _ (by simp)
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Int.le_trans (best x (by simp)) le
        exact best _ (by simp [hy])
    · rename_i gt
      obtain ⟨mem, best⟩ := ih a
      refine ⟨List.mem_cons_of_mem _ mem, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Int.le_trans (best a (by simp)) (by omega)
      exact best _ hy

/-- For a present class, select one minimum deterministically. -/
def cheapest [DecidableEq W] (old : List R) (cls : R → W) (price : R → Int) (x : R) : R :=
  match old.filter (fun y => decide (cls y = cls x)) with
  | [] => x
  | a :: rest => scan price a rest

theorem cheapest_spec [DecidableEq W] (old : List R) (cls : R → W) (price : R → Int)
    {x : R} (hx : x ∈ old) :
    cheapest old cls price x ∈ old ∧ cls (cheapest old cls price x) = cls x ∧
    ∀ y ∈ old, cls y = cls x → price (cheapest old cls price x) ≤ price y := by
  let group := old.filter (fun y => decide (cls y = cls x))
  have mem (y : R) : y ∈ group ↔ y ∈ old ∧ cls y = cls x := by simp [group]
  unfold cheapest
  cases h : group with
  | nil =>
    have impossible := (mem x).mpr ⟨hx, rfl⟩
    simp [h] at impossible
  | cons a rest =>
    change old.filter (fun y => decide (cls y = cls x)) = a :: rest at h
    rw [h]
    obtain ⟨present, least⟩ := scan_spec price a rest
    have inGroup : scan price a rest ∈ group := by rw [show group = _ from h]; exact present
    obtain ⟨row, same⟩ := (mem _).mp inGroup
    refine ⟨row, same, ?_⟩
    intro y hy eq
    apply least y
    rw [← h]
    exact (mem y).mpr ⟨hy, eq⟩

theorem cheapest_same [DecidableEq W] (old : List R) (cls : R → W) (price : R → Int)
    {x y : R} (hx : x ∈ old) (eq : cls x = cls y) :
    cheapest old cls price x = cheapest old cls price y := by
  unfold cheapest
  rw [← eq]
  have hx' : x ∈ old.filter (fun z => decide (cls z = cls x)) := by simp [hx]
  cases h : old.filter (fun z => decide (cls z = cls x)) with
  | nil => simp [h] at hx'
  | cons => rfl

/-- Start with any marked rows, then add one minimum per occurring class. -/
def protect [DecidableEq R] [DecidableEq W]
    (old : List R) (cls : R → W) (price : R → Int) (marked : R → Bool) : List R :=
  old.filter fun x => marked x || decide (x = cheapest old cls price x)

theorem protect_spec [DecidableEq R] [DecidableEq W]
    (old : List R) (cls : R → W) (price : R → Int) (marked : R → Bool) :
    let kept := protect old cls price marked
    kept.Sublist old ∧ (∀ x ∈ old, marked x = true → x ∈ kept) ∧
    KeepsMin old kept cls price ∧
    (∀ x ∈ kept, ∀ y ∈ kept, marked x = false → marked y = false → cls x = cls y → x = y) := by
  dsimp only
  refine ⟨List.filter_sublist, ?_, ?_, ?_⟩
  · intro x hx mark
    simp [protect, hx, mark]
  · intro x hx
    obtain ⟨mem, same, best⟩ := cheapest_spec old cls price hx
    refine ⟨cheapest old cls price x, ?_, same, best⟩
    apply List.mem_filter.mpr
    have fixed := cheapest_same old cls price mem same
    exact ⟨mem, by simp [fixed]⟩
  · intro x hx y hy mx my eq
    simp [protect, mx] at hx
    simp [protect, my] at hy
    exact hx.2.trans ((cheapest_same old cls price hx.1 eq).trans hy.2.symm)

/-- Total weight passing a test, counting once per list entry. -/
def total (rows : List R) (w : R → Nat) (ok : R → Bool) : Nat :=
  (rows.map fun x => if ok x then w x else 0).sum

/-- Every survivor receives its own weight. Send a discarded row's
weight to the first survivor of its class, using a fixed order. -/
def recipient [DecidableEq R] [DecidableEq W]
    (kept : List R) (cls : R → W) (x : R) : R :=
  if x ∈ kept then x else (kept.find? fun y => decide (cls y = cls x)).getD x

private theorem recipient_spec [DecidableEq R] [DecidableEq W]
    (kept : List R) (cls : R → W) (x : R) (has : ∃ z ∈ kept, cls z = cls x) :
    recipient kept cls x ∈ kept ∧ cls (recipient kept cls x) = cls x := by
  unfold recipient
  split
  · exact ⟨by assumption, rfl⟩
  · cases h : kept.find? fun y => decide (cls y = cls x) with
    | none =>
      obtain ⟨z, hz, same⟩ := has
      exact False.elim ((List.find?_eq_none.mp h z hz) (by simp [same]))
    | some y =>
      have test := List.find?_some h
      exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true test⟩

/-- A pushforward of weights along the fixed recipient map. -/
def credit [DecidableEq R] (xs : List R) (w : R → Nat) (dest : R → R) (z : R) : Nat :=
  total xs w fun x => decide (dest x = z)

private theorem credit_pos [DecidableEq R] (xs : List R) (w : R → Nat) (dest : R → R)
    {x : R} (hx : x ∈ xs) (pw : 0 < w x) :
    0 < credit xs w dest (dest x) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [credit, total, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.add_pos_left (by simpa using pw) _
    exact Nat.add_pos_right _ (ih hx)

private theorem total_add (xs : List R) (u v : R → Nat) (ok : R → Bool) :
    total xs (fun z => u z + v z) ok = total xs u ok + total xs v ok := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> omega

private theorem single [DecidableEq R] (xs : List R) (z : R) (n : Nat)
    (ok : R → Bool) (nd : xs.Nodup) :
    total xs (fun y => if z = y then n else 0) ok =
      if z ∈ xs ∧ ok z = true then n else 0 := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨ha, rest⟩ := List.nodup_cons.mp nd
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih rest]
    by_cases eq : z = a
    · subst z
      simp [ha]
    · simp [eq]

private theorem total_credit [DecidableEq R] (xs kept : List R) (w : R → Nat)
    (dest : R → R) (ok : R → Bool) (nd : kept.Nodup)
    (hd : ∀ x ∈ xs, dest x ∈ kept ∧ ok (dest x) = ok x) :
    total kept (credit xs w dest) ok = total xs w ok := by
  induction xs with
  | nil =>
    have zero (l : List R) : total l (fun _ => 0) ok = 0 := by
      induction l with
      | nil => rfl
      | cons x xs ih => simpa [total] using ih
    simpa [credit, total] using zero kept
  | cons a xs ih =>
    obtain ⟨mem, same⟩ := hd a (by simp)
    have step : credit (a :: xs) w dest = fun y =>
        (if dest a = y then w a else 0) + credit xs w dest y := by
      funext y
      simp [credit, total]
    rw [step, total_add kept (fun y => if dest a = y then w a else 0) (credit xs w dest),
      single _ _ _ _ nd, ih (fun x hx => hd x (by simp [hx]))]
    simp [total, mem, same]

/-- Weights depend only on the selected table. The conclusion quantifies
over all tests on classes, even singleton tests never issued in operation. -/
theorem redistribute [DecidableEq R] [DecidableEq W]
    (old kept : List R) (w : R → Nat) (cls : R → W)
    (nd : kept.Nodup) (sub : kept ⊆ old) (pw : ∀ x ∈ old, 0 < w x)
    (cover : ∀ x ∈ old, ∃ z ∈ kept, cls z = cls x) :
    let wt := credit old w (recipient kept cls)
    (∀ z ∈ kept, 0 < wt z) ∧
    ∀ test : W → Bool, total kept wt (test ∘ cls) = total old w (test ∘ cls) := by
  dsimp only
  constructor
  · intro z hz
    have pos := credit_pos old w (recipient kept cls) (sub hz) (pw z (sub hz))
    rw [show recipient kept cls z = z by simp [recipient, hz]] at pos
    exact pos
  · intro test
    apply total_credit _ _ _ _ _ nd
    intro x hx
    obtain ⟨mem, same⟩ := recipient_spec kept cls x (cover x hx)
    exact ⟨mem, congrArg test same⟩

/-- Static ledger obligations relative to the full menu. When a menu
query is feasible, an actual cheapest original identifier is required. -/
structure Accounts (menu rows : List R) (base wt : R → Nat) (price : R → Int)
    (cls : R → W) (test : Q → W → Bool) : Prop where
  nonempty : rows ≠ []
  nodup : rows.Nodup
  subset : rows ⊆ menu
  positive : ∀ x ∈ rows, 0 < wt x
  mass : ∀ q, total rows wt (test q ∘ cls) = total menu base (test q ∘ cls)
  witness : ∀ q, ∀ i ∈ menu, test q (cls i) = true →
    ∃ x ∈ rows, Wins menu price (test q ∘ cls) x

/-- With no prior compression, the ledger conditions follow from the
finite menu itself. In particular no minimization oracle is required. -/
theorem menu_accounts (menu : List R) (base : R → Nat) (price : R → Int)
    (cls : R → W) (test : Q → W → Bool) (ne : menu ≠ []) (nd : menu.Nodup)
    (pos : ∀ x ∈ menu, 0 < base x) :
    Accounts menu menu base base price cls test := by
  refine ⟨ne, nd, List.Subset.refl _, pos, fun _ => rfl, ?_⟩
  intro q i hi yes
  have present : i ∈ menu.filter (test q ∘ cls) := List.mem_filter.mpr ⟨hi, yes⟩
  cases h : menu.filter (test q ∘ cls) with
  | nil => simp [h] at present
  | cons a rest =>
    obtain ⟨mem, least⟩ := scan_spec price a rest
    rw [← h] at mem least
    obtain ⟨hit, pass⟩ := List.mem_filter.mp mem
    exact ⟨_, hit, hit, pass, fun y hy ok => least y (List.mem_filter.mpr ⟨hy, ok⟩)⟩

/-- The empty case represents price +∞. Otherwise a common winner exists;
no order or tie-breaking rule on identifiers is assumed. -/
theorem query_outcome {menu rows : List R} {base wt : R → Nat} {price : R → Int}
    {cls : R → W} {test : Q → W → Bool}
    (a : Accounts menu rows base wt price cls test) (q : Q) :
    let ok := test q ∘ cls
    ((∀ y ∈ menu, ok y = false) ∧ (∀ y ∈ rows, ok y = false)) ∨
    ∃ x, Wins menu price ok x ∧ Wins rows price ok x := by
  dsimp only
  cases h : menu.find? (test q ∘ cls) with
  | none =>
    have no (y : R) (hy : y ∈ menu) : (test q ∘ cls) y = false :=
      (Bool.not_eq_true _).mp (List.find?_eq_none.mp h y hy)
    exact .inl ⟨no, fun y hy => no y (a.subset hy)⟩
  | some y =>
    have pass := List.find?_some h
    obtain ⟨x, hx, best⟩ := a.witness q y (List.mem_of_find?_eq_some h) pass
    exact .inr ⟨x, best, hx, best.2.1, fun z hz => best.2.2 z (a.subset hz)⟩

/-- A minimum of the deployed table need only be a class minimum there.
On a winning class it attains the menu optimum, with its own original price. -/
theorem move_winner {menu old kept : List R} {price : R → Int} {cls : R → W}
    (minima : KeepsMin old kept cls price) (sub : kept ⊆ menu)
    (ok : W → Bool) {x : R} (hx : x ∈ old) (win : Wins menu price (ok ∘ cls) x) :
    ∃ z ∈ kept, cls z = cls x ∧ price z = price x ∧ Wins menu price (ok ∘ cls) z := by
  obtain ⟨z, hz, same, least⟩ := minima x hx
  have yes : (ok ∘ cls) z = true := (congrArg ok same).trans win.2.1
  have eq := Int.le_antisymm (least x hx rfl) (win.2.2 z (sub hz) yes)
  exact ⟨z, hz, same, eq, sub hz, yes,
    fun y hy pass => Int.le_trans (least x hx rfl) (win.2.2 y hy pass)⟩

/-- A single new weight vector works on the entire original query domain.
For example Q may encode an original predecessor (or opening) and a ban.
No query index is removed when its predecessor is trimmed. -/
theorem trim_accounts [DecidableEq R] [DecidableEq W]
    {menu old kept : List R} {base w : R → Nat} {price : R → Int}
    {cls : R → W} {test : Q → W → Bool}
    (a : Accounts menu old base w price cls test) (sub : kept.Sublist old)
    (minima : KeepsMin old kept cls price) :
    Accounts menu kept base (credit old w (recipient kept cls)) price cls test := by
  have cover (x : R) (hx : x ∈ old) : ∃ z ∈ kept, cls z = cls x := by
    obtain ⟨z, hz, same, _⟩ := minima x hx
    exact ⟨z, hz, same⟩
  have nd := sub.nodup a.nodup
  have included := List.Subset.trans sub.subset a.subset
  obtain ⟨pos, masses⟩ := redistribute old kept w cls nd sub.subset a.positive cover
  refine ⟨?_, nd, included, pos, fun q => (masses (test q)).trans (a.mass q), ?_⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil old a.nonempty
    obtain ⟨z, hz, _⟩ := cover x hx
    exact List.ne_nil_of_mem hz
  · intro q i hi pass
    obtain ⟨x, hx, win⟩ := a.witness q i hi pass
    obtain ⟨z, hz, _, _, cheapestZ⟩ := move_winner minima included (test q) hx win
    exact ⟨z, hz, cheapestZ⟩

/- An explicit duplicate-free enumeration counts projected tuples rather
than rows. Different nodes can have different types of projected tuples. -/
private def distinct [DecidableEq R] : List R → List R
  | [] => []
  | a :: xs => if a ∈ xs then distinct xs else a :: distinct xs

private theorem distinct_mem [DecidableEq R] (x : R) (xs : List R) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    rw [distinct]
    split
    · rename_i ha
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ ha) id⟩
    · simp [ih]

private theorem distinct_nodup [DecidableEq R] (xs : List R) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i ha
      exact List.nodup_cons.mpr ⟨fun h => ha ((distinct_mem _ _).mp h), ih⟩

private theorem size_of_subset {xs ys : List R} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, rest⟩ := List.nodup_cons.mp nd
    have present := sub (List.mem_cons_self (a := a) (l := xs))
    obtain ⟨s, t, rfl⟩ := List.append_of_mem present
    have fewer : xs ⊆ s ++ t := by
      intro x hx
      have hit := sub (List.mem_cons_of_mem a hx)
      rcases List.mem_append.mp hit with left | right
      · exact List.mem_append.mpr (.inl left)
      rcases List.mem_cons.mp right with rfl | right
      · exact False.elim (ha hx)
      exact List.mem_append.mpr (.inr right)
    have bound := ih rest fewer
    simpa only [List.length_cons, List.length_append, Nat.add_succ] using Nat.succ_le_succ bound

/-- Number of different realized tuples. -/
def distinctSize [DecidableEq R] (xs : List R) : Nat := (distinct xs).length

theorem projection_mono {P : Type} [DecidableEq P] (proj : R → P)
    {kept old : List R} (sub : kept ⊆ old) :
    distinctSize (kept.map proj) ≤ distinctSize (old.map proj) := by
  apply size_of_subset (distinct_nodup _)
  intro v hv
  exact (distinct_mem _ _).mpr (List.map_subset proj sub ((distinct_mem _ _).mp hv))

variable {V E : Type} {P : V → Type} [∀ v, DecidableEq (P v)]

/-- The same supplied edge set M must extend every row. Fullness and the
reading algorithms for M are independent of the row list and are external. -/
structure Within (rows : List R) (limit : Nat) (cap : V → Nat)
    (proj : (v : V) → R → P v) (pin : R → E → Prop) (M : E → Prop) : Prop where
  length : rows.length ≤ limit
  projection : ∀ v, distinctSize (rows.map (proj v)) ≤ cap v
  extendsRows : ∀ x ∈ rows, ∀ e, pin x e → M e

theorem within_subtable {old kept : List R} {limit : Nat} {cap : V → Nat}
    {proj : (v : V) → R → P v} {pin : R → E → Prop} {M : E → Prop}
    (fit : Within old limit cap proj pin M) (sub : kept.Sublist old) :
    Within kept limit cap proj pin M :=
  ⟨Nat.le_trans sub.length_le fit.length,
    fun v => Nat.le_trans (projection_mono (proj v) sub.subset) (fit.projection v),
    fun x hx => fit.extendsRows x (sub.subset hx)⟩

/-- Construct the subtable and one permanent weight vector, preserving
all required checks, the node budgets and the original common extension.
The marked rows can for instance be fixed by a separate policy argument. -/
theorem protect_static [DecidableEq R] [DecidableEq W]
    {menu old : List R} {base w : R → Nat} {price : R → Int}
    {cls : R → W} {test : Q → W → Bool} {limit : Nat} {cap : V → Nat}
    {proj : (v : V) → R → P v} {pin : R → E → Prop} {M : E → Prop}
    (a : Accounts menu old base w price cls test)
    (fit : Within old limit cap proj pin M) (marked : R → Bool) :
    let kept := protect old cls price marked
    (∀ x ∈ old, marked x = true → x ∈ kept) ∧
    Accounts menu kept base (credit old w (recipient kept cls)) price cls test ∧
    Within kept limit cap proj pin M := by
  obtain ⟨sub, marks, minima, _⟩ := protect_spec old cls price marked
  exact ⟨marks, trim_accounts a sub minima, within_subtable fit sub⟩

private theorem nodup_injective_map (xs : List R) (f : R → W)
    (nd : xs.Nodup) (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨ha, rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hit
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp hit
      exact ha ((inj y (by simp [hy]) a (by simp) eq) ▸ hy)
    · exact ih rest (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))

private theorem split_length (xs : List R) (marked : R → Bool) :
    xs.length = (xs.filter marked).length + (xs.filter fun x => !(marked x)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : marked a <;> simp [h, ih, Nat.succ_add, Nat.add_assoc]

/-- Charging the newly protected rows to distinct classes gives an exact
additive overhead bound, including when several marked rows share a class. -/
theorem protect_bound [DecidableEq R] [DecidableEq W]
    {old : List R} (nd : old.Nodup) (cls : R → W) (price : R → Int) (marked : R → Bool) :
    (protect old cls price marked).length ≤
      (old.filter marked).length + distinctSize (old.map cls) := by
  let kept := protect old cls price marked
  let extra := kept.filter fun x => !(marked x)
  obtain ⟨sub, _, _, unique⟩ := protect_spec old cls price marked
  have added : extra.Sublist kept := List.filter_sublist
  have ndExtra : (extra.map cls).Nodup := by
    apply nodup_injective_map _ _ (added.nodup (sub.nodup nd))
    intro x hx y hy eq
    have mx : marked x = false := by simpa using (List.mem_filter.mp hx).2
    have my : marked y = false := by simpa using (List.mem_filter.mp hy).2
    exact unique x (added.subset hx) y (added.subset hy) mx my eq
  have included : extra.map cls ⊆ distinct (old.map cls) := by
    intro v hv
    exact (distinct_mem _ _).mpr (List.map_subset cls (List.Subset.trans added.subset sub.subset) hv)
  have bound := size_of_subset ndExtra included
  rw [List.length_map] at bound
  rw [split_length kept marked]
  exact Nat.add_le_add (sub.filter marked).length_le bound

private theorem phases_size [DecidableEq W]
    (menu : List R) (cls : R → W) (phases : List (List R))
    (reps : ∀ xs ∈ phases, xs ⊆ menu ∧ (xs.map cls).Nodup) :
    phases.flatten.length ≤ distinctSize (menu.map cls) * phases.length := by
  induction phases with
  | nil => simp
  | cons xs tail ih =>
    obtain ⟨sub, nd⟩ := reps xs (by simp)
    have included : xs.map cls ⊆ distinct (menu.map cls) := by
      intro v hv
      exact (distinct_mem _ _).mpr (List.map_subset cls sub hv)
    have bound := size_of_subset nd included
    rw [List.length_map] at bound
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih (fun ys hy => reps ys (by simp [hy]))) bound

/-- Static side of the period bound. The input is a list of p supplied
phase rosters, each with at most one representative per class. The same
subtable contains every roster. This result neither selects a closed walk
nor proves the reading policy correct. -/
theorem phase_static [DecidableEq R] [DecidableEq W]
    {menu old : List R} {base w : R → Nat} {price : R → Int}
    {cls : R → W} {test : Q → W → Bool} {limit : Nat} {cap : V → Nat}
    {proj : (v : V) → R → P v} {pin : R → E → Prop} {M : E → Prop}
    (a : Accounts menu old base w price cls test)
    (fit : Within old limit cap proj pin M)
    (phases : List (List R)) (reps : ∀ xs ∈ phases, xs ⊆ old ∧ (xs.map cls).Nodup) :
    let d := distinctSize (menu.map cls)
    let kept := protect old cls price (fun x => decide (x ∈ phases.flatten))
    kept.length ≤ d * (phases.length + 1) ∧
    (∀ xs ∈ phases, xs ⊆ kept) ∧
    Accounts menu kept base (credit old w (recipient kept cls)) price cls test ∧
    Within kept limit cap proj pin M := by
  let marked := fun x => decide (x ∈ phases.flatten)
  obtain ⟨keep, account, budgets⟩ := protect_static a fit marked
  refine ⟨?_, ?_, account, budgets⟩
  · have bound := phases_size menu cls phases (by
      intro xs hx
      exact ⟨List.Subset.trans (reps xs hx).1 a.subset, (reps xs hx).2⟩)
    have nd : (old.filter marked).Nodup := List.filter_sublist.nodup a.nodup
    have sub : old.filter marked ⊆ phases.flatten := by
      intro x hx
      simpa [marked] using (List.mem_filter.mp hx).2
    rw [Nat.mul_succ]
    exact Nat.le_trans (protect_bound a.nodup cls price marked)
      (Nat.add_le_add (Nat.le_trans (size_of_subset nd sub) bound) (projection_mono cls a.subset))
  · intro xs hx x mem
    exact keep x ((reps xs hx).1 mem)
      (decide_eq_true (List.mem_flatten.mpr ⟨xs, hx, mem⟩))

section Morning

variable {X : Type} [DecidableEq X]

/-- Both coordinates may be absent. The predecessor ranges over the
entire original menu independently of which rows survive. -/
abbrev Context (menu : List R) (X : Type) := Option {x : R // x ∈ menu} × Option X

def yesterday {menu : List R} (cls : R → W) (uses : W → X → Bool)
    (q : Context menu X) (z : X) : Bool :=
  match q.1 with
  | none => false
  | some y => uses (cls y.val) z

/-- The finite-name implementation of the eligibility test in E.2. -/
def eligible {menu : List R} (names : List X) (cls : R → W) (uses : W → X → Bool)
    (q : Context menu X) (w : W) : Bool :=
  names.all fun z => !(uses w z) || (!(yesterday cls uses q z) && decide (q.2 ≠ some z))

theorem eligible_iff {menu : List R} (names : List X) (complete : ∀ z, z ∈ names)
    (cls : R → W) (uses : W → X → Bool) (q : Context menu X) (w : W) :
    eligible names cls uses q w = true ↔
    ∀ z, uses w z = true → yesterday cls uses q z = false ∧ q.2 ≠ some z := by
  unfold eligible
  rw [List.all_eq_true]
  constructor
  · intro all z hit
    simpa [hit] using all z (complete z)
  · intro no z _
    cases h : uses w z with
    | false => simp
    | true => simpa using no z h

/-- All original contexts are checked against one weight assignment. -/
theorem morning_trim [DecidableEq R] [DecidableEq W]
    {menu old kept : List R} {names : List X} {uses : W → X → Bool}
    {base w : R → Nat} {price : R → Int} {cls : R → W}
    (a : Accounts menu old base w price cls (eligible (menu := menu) names cls uses))
    (sub : kept.Sublist old) (minima : KeepsMin old kept cls price) :
    let wt := credit old w (recipient kept cls)
    (∀ x ∈ kept, 0 < wt x) ∧
    ∀ q : Context menu X, let ok := eligible names cls uses q ∘ cls
      total kept wt ok = total menu base ok ∧
      (((∀ y ∈ menu, ok y = false) ∧ (∀ y ∈ kept, ok y = false)) ∨
        ∃ x, Wins menu price ok x ∧ Wins kept price ok x) := by
  have keep := trim_accounts a sub minima
  exact ⟨keep.positive, fun q => ⟨keep.mass q, query_outcome keep q⟩⟩

end Morning

end RAMLedger

#print axioms RAMLedger.cheapest_spec
#print axioms RAMLedger.cheapest_same
#print axioms RAMLedger.protect_spec
#print axioms RAMLedger.redistribute
#print axioms RAMLedger.menu_accounts
#print axioms RAMLedger.query_outcome
#print axioms RAMLedger.move_winner
#print axioms RAMLedger.trim_accounts
#print axioms RAMLedger.projection_mono
#print axioms RAMLedger.within_subtable
#print axioms RAMLedger.protect_static
#print axioms RAMLedger.protect_bound
#print axioms RAMLedger.phase_static
#print axioms RAMLedger.eligible_iff
#print axioms RAMLedger.morning_trim

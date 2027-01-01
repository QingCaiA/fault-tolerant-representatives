import DayTrim

/-!
E.3.  A common subtable for an arbitrary family of edges.

The input table is the already deployable S, not the raw menu M. Costs are
integers after multiplying all costs by one common positive denominator.
An edge stores the entire family of morning programs in P at each key.
The acceptance predicate includes its target vertex and probe restrictions.
The list of source bitmaps must be injective.  No ordering of prices, size
bound on the sources, or list of occupied classes is supplied by the caller.

The output witnesses keep the keys, archive, target specification, and
source bitmap lists literally unchanged.  The graph/strategy equivalence,
realization of the read/write programs, and redistribution of positive
weights are separate from this subtable argument.
-/
namespace RAMTable

variable {R W K P I : Type}

/-- A list representing the set of distinct values, in an arbitrary order. -/
noncomputable def values (xs : List W) : List W := by
  classical
  exact xs.foldr (fun x ys => if x ∈ ys then ys else x :: ys) []

private theorem valuesSpec (xs : List W) :
    (values xs).Nodup ∧ ∀ x, x ∈ values xs ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => simp [values]
  | cons x xs ih =>
    change (if x ∈ values xs then values xs else x :: values xs).Nodup ∧
      ∀ y, y ∈ (if x ∈ values xs then values xs else x :: values xs) ↔ y ∈ x :: xs
    by_cases hx : x ∈ values xs
    · rw [if_pos hx]
      refine ⟨ih.1, fun y => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ (ih.2 x).mp hx) id⟩
    · rw [if_neg hx]
      exact ⟨List.nodup_cons.mpr ⟨hx, ih.1⟩, fun y => by simp [ih.2]⟩

/-- Number of distinct images, applicable also to genuine tuple projections. -/
noncomputable def count (f : R → W) (xs : List R) := (values (xs.map f)).length

theorem countMono (f : R → W) {xs ys : List R} (sub : xs ⊆ ys) :
    count f xs ≤ count f ys := by
  apply DayTrim.nodupBound (valuesSpec _).1
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (((valuesSpec _).2 w).mp hw)
  exact ((valuesSpec _).2 _).mpr (List.mem_map.mpr ⟨x, sub hx, rfl⟩)

structure Table (R W : Type) where
  raw : List R
  old : List R
  bitmap : R → W
  cost : R → Int
  nonempty : old ≠ []
  distinct : old.Nodup
  listed : old ⊆ raw

noncomputable def Table.classes (S : Table R W) := values (S.old.map S.bitmap)
noncomputable def Table.D (S : Table R W) := S.classes.length
noncomputable def Table.d (S : Table R W) := count S.bitmap S.raw

theorem occupiedBound (S : Table R W) : S.D ≤ S.d := countMono S.bitmap S.listed

private theorem occupied (S : Table R W) {x : R} (hx : x ∈ S.old) :
    S.bitmap x ∈ S.classes :=
  ((valuesSpec _).2 _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

structure Edge (R W K P : Type) where
  sources : List R
  key : R → K
  archive : K → W → R
  accept : P → W → Prop
  fast : K → P

/-- Even after trimming, the archive equation is on all of the raw menu. -/
structure Valid (S : Table R W) (rows : List R) (e : Edge R W K P) : Prop where
  stored : e.sources ⊆ rows
  unique : (e.sources.map S.bitmap).Nodup
  decode : ∀ x ∈ S.raw, e.archive (e.key x) (S.bitmap x) = x
  serve : DayTrim.serves S.bitmap e.key e.accept e.fast e.sources

/-- A single list of retained original rows, with witnesses for every edge.
The source and decoder may change, while all other fields remain fixed. -/
structure Reduction (S : Table R W) (E : I → Edge R W K P) (ys : List R) : Prop where
  sub : ys.Sublist S.old
  cheapest : ∀ x ∈ S.old, ∃ y ∈ ys, S.bitmap y = S.bitmap x ∧
    ∀ z ∈ S.old, S.bitmap z = S.bitmap x → S.cost y ≤ S.cost z
  edges : ∃ a : I → List R × (K → P), ∀ i,
    (a i).1.map S.bitmap = (E i).sources.map S.bitmap ∧
    Valid S ys { E i with sources := (a i).1, fast := (a i).2 }

variable {S : Table R W} {E : I → Edge R W K P} {ys : List R}

private theorem sourceBound {e : Edge R W K P} (ok : Valid S S.old e) :
    e.sources.length ≤ S.D := by
  rw [← List.length_map (as := e.sources) S.bitmap]
  apply DayTrim.nodupBound ok.unique
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  exact occupied S (ok.stored hx)

private noncomputable def menu (T : Table R W) (w : W) : List R := by
  classical
  exact (T.old.filter fun x => decide (T.bitmap x = w)).mergeSort
    (fun a b => decide (T.cost a ≤ T.cost b))

private theorem memMenu {w : W} {x : R} :
    x ∈ menu S w ↔ x ∈ S.old ∧ S.bitmap x = w := by
  classical
  simp [menu]

private theorem menuUnique (T : Table R W) (w : W) : (menu T w).Nodup := by
  classical
  unfold menu
  exact (List.mergeSort_perm _ _).nodup_iff.mpr
    (List.Nodup.sublist List.filter_sublist T.distinct)

private theorem menuSorted (T : Table R W) (w : W) :
    (menu T w).Pairwise (fun a b => T.cost a ≤ T.cost b) := by
  classical
  let le := fun a b => decide (T.cost a ≤ T.cost b)
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => Int.le_trans
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Int.le_total _ _
  simpa only [le, decide_eq_true_eq, menu] using List.sorted_mergeSort trans total
    (T.old.filter fun x => decide (T.bitmap x = w))

private noncomputable def takeRows (T : Table R W) (pool : List R) : List R := by
  classical
  exact T.old.filter fun x => decide (x ∈ pool)

private theorem memRows {pool : List R} {x : R} :
    x ∈ takeRows S pool ↔ x ∈ S.old ∧ x ∈ pool := by
  classical
  simp [takeRows]

private theorem rowsSub (T : Table R W) (pool : List R) :
    (takeRows T pool).Sublist T.old := by
  unfold takeRows
  exact List.filter_sublist

private theorem rowsBound (T : Table R W) (pool : List R) :
    (takeRows T pool).length ≤ pool.length :=
  DayTrim.nodupBound (T.distinct.sublist (rowsSub T pool))
    (fun _ hx => (memRows.mp hx).2)

private theorem retainCheapest {pool : List R} (n : Nat) (hn : 0 < n)
    (keep : ∀ w ∈ S.classes, (menu S w).take n ⊆ pool) :
    ∀ x ∈ S.old, ∃ y ∈ takeRows S pool, S.bitmap y = S.bitmap x ∧
      ∀ z ∈ S.old, S.bitmap z = S.bitmap x → S.cost y ≤ S.cost z := by
  intro x hx
  have hm : x ∈ menu S (S.bitmap x) := memMenu.mpr ⟨hx, rfl⟩
  have sorted := menuSorted S (S.bitmap x)
  cases h : menu S (S.bitmap x) with
  | nil => rw [h] at hm; exact False.elim (List.not_mem_nil hm)
  | cons y rest =>
    have hy : y ∈ menu S (S.bitmap x) := by simp [h]
    obtain ⟨old, same⟩ := memMenu.mp hy
    have stored : y ∈ pool := by
      apply keep _ (occupied S hx)
      cases n with
      | zero => omega
      | succ n => simp [h]
    refine ⟨y, memRows.mpr ⟨old, stored⟩, same, ?_⟩
    intro z hz eq
    have hz' : z ∈ menu S (S.bitmap x) := memMenu.mpr ⟨hz, eq⟩
    rw [h] at sorted hz'
    rcases List.mem_cons.mp hz' with rfl | hz'
    · exact Int.le_refl _
    · exact (List.pairwise_cons.mp sorted).1 _ hz'


private theorem positiveD (T : Table R W) : 0 < T.D := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil T.old T.nonempty
  exact List.length_pos_of_mem (occupied T hx)

private theorem replaceOne {e : Edge R W K P} (ok : Valid S S.old e) :
    ∃ a : List R × (K → P), a.1.map S.bitmap = e.sources.map S.bitmap ∧
      Valid S (takeRows S (DayTrim.trim S.classes (menu S)))
        { e with sources := a.1, fast := a.2 } := by
  have archive : ∀ w, ∀ x ∈ menu S w, e.archive (e.key x) w = x := by
    intro w x hx
    obtain ⟨old, rfl⟩ := memMenu.mp hx
    exact ok.decode x (S.listed old)
  have eligible : ∀ x ∈ e.sources, S.bitmap x ∈ S.classes ∧ x ∈ menu S (S.bitmap x) :=
    fun _ hx => ⟨occupied S (ok.stored hx), memMenu.mpr ⟨ok.stored hx, rfl⟩⟩
  obtain ⟨out, newFast, align, stored, serves⟩ :=
    DayTrim.preserveEdge S.classes (menu S) S.bitmap e.key e.archive e.accept e.fast
      e.sources (menuUnique S) (fun _ _ h => (memMenu.mp h).2)
      archive eligible (sourceBound ok) ok.serve
  refine ⟨(out, newFast), align, ?_, ?_, ok.decode, serves⟩
  · intro y hy
    have kept := stored y hy
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp kept
    exact memRows.mpr ⟨(memMenu.mp (List.mem_of_mem_take hw)).1, kept⟩
  · change (out.map S.bitmap).Nodup
    rw [align]
    exact ok.unique

/-- One table chosen *before* the edge family. This also works for an
infinite index set and keeps every source bitmap list in its original order. -/
theorem squareBound (T : Table R W) :
    ∃ rows : List R, rows.length ≤ T.D ^ 2 ∧ rows.length ≤ T.d ^ 2 ∧
      ∀ {J A B : Type} (F : J → Edge R W A B),
        (∀ i, Valid T T.old (F i)) → Reduction T F rows := by
  let pool := DayTrim.trim T.classes (menu T)
  have len : (takeRows T pool).length ≤ T.D ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (rowsBound T pool) (DayTrim.trimBound T.classes (menu T))
  refine ⟨takeRows T pool, len, ?_, ?_⟩
  · rw [Nat.pow_two] at len ⊢
    exact Nat.le_trans len (Nat.mul_le_mul (occupiedBound T) (occupiedBound T))
  · intro J A B F ok
    refine ⟨rowsSub _ _, retainCheapest T.D (positiveD T) ?_, ?_⟩
    · intro w hw x hx
      exact List.mem_flatMap.mpr ⟨w, hw, hx⟩
    · exact Classical.axiomOfChoice (fun i => replaceOne (ok i))

private theorem sumBound {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
    (bound : ∀ a ∈ xs, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp bound
    have smaller := ih tail
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- For a fixed p-edge walk, keep all source rows unchanged and one
minimum-cost row per class. The original morning programs still work. -/
theorem periodKeep {p : Nat} {F : Fin p → Edge R W K P}
    (ok : ∀ i, Valid S S.old (F i)) :
    ∃ rows : List R, rows.length ≤ S.D * (p + 1) ∧ Reduction S F rows ∧
      ∀ i, Valid S rows (F i) := by
  let cheapest := S.classes.flatMap fun w => (menu S w).take 1
  let edges := List.ofFn F
  let pool := cheapest ++ edges.flatMap Edge.sources
  have keep : ∀ i, Valid S (takeRows S pool) (F i) := by
    intro i
    have he : F i ∈ edges := List.mem_ofFn.mpr ⟨i, rfl⟩
    refine ⟨?_, (ok i).unique, (ok i).decode, (ok i).serve⟩
    intro x hx
    exact memRows.mpr ⟨(ok i).stored hx, List.mem_append.mpr
      (Or.inr (List.mem_flatMap.mpr ⟨F i, he, hx⟩))⟩
  refine ⟨takeRows S pool, ?_, ⟨rowsSub S pool, retainCheapest 1 (by decide) ?_, ?_⟩, keep⟩
  · have h1 : cheapest.length ≤ S.D := by
      have b := sumBound S.classes (fun w => (menu S w).take 1) 1
        (fun _ _ => by simp only [List.length_take]; omega)
      simpa only [Nat.mul_one] using b
    have h2 : (edges.flatMap Edge.sources).length ≤ p * S.D := by
      have b := sumBound edges Edge.sources S.D (by
        intro e he
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        exact sourceBound (ok i))
      simpa only [edges, List.length_ofFn] using b
    apply Nat.le_trans (rowsBound S pool)
    unfold pool
    rw [List.length_append, Nat.mul_succ, Nat.mul_comm S.D p]
    omega
  · intro w hw x hx
    exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨w, hw, hx⟩))
  · exact ⟨fun i => ((F i).sources, (F i).fast), fun i => ⟨rfl, keep i⟩⟩

/-- Choose the shorter construction. No inference that the square
construction keeps the old representatives is needed. -/
theorem periodBound {p : Nat} {F : Fin p → Edge R W K P}
    (ok : ∀ i, Valid S S.old (F i)) :
    ∃ rows : List R, rows.length ≤ S.D * min S.D (p + 1) ∧
      rows.length ≤ S.d * min S.d (p + 1) ∧ Reduction S F rows := by
  have existsD : ∃ rows : List R,
      rows.length ≤ S.D * min S.D (p + 1) ∧ Reduction S F rows := by
    by_cases h : S.D ≤ p + 1
    · obtain ⟨rows, b, _, lift⟩ := squareBound S
      exact ⟨rows, by rw [Nat.min_eq_left h, ← Nat.pow_two]; exact b, lift F ok⟩
    · obtain ⟨rows, b, lift, _⟩ := periodKeep ok
      exact ⟨rows, by rw [Nat.min_eq_right (by omega)]; exact b, lift⟩
  obtain ⟨rows, b, lift⟩ := existsD
  have h := occupiedBound S
  exact ⟨rows, b, Nat.le_trans b (Nat.mul_le_mul h (by omega)), lift⟩

/-- The single edge of a self-loop is reused every night. -/
theorem noDateBound {e : Edge R W K P} (ok : Valid S S.old e) :
    ∃ rows : List R, rows.length ≤ min (2 * S.d) (S.d ^ 2) ∧
      Reduction S (fun _ : Fin 1 => e) rows := by
  obtain ⟨rows, _, b, lift⟩ := periodBound (F := fun _ : Fin 1 => e) (fun _ => ok)
  refine ⟨rows, Nat.le_min.mpr ⟨?_, ?_⟩, lift⟩
  · rw [Nat.mul_comm 2 S.d]
    exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
  · rw [Nat.pow_two]
    exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))


/-- For every class predicate, feasibility is unchanged. In particular this
covers queries with empty result, and singleton predicates test the vertices. -/
theorem Reduction.feasible (r : Reduction S E ys) (q : W → Prop) :
    (∃ x ∈ ys, q (S.bitmap x)) ↔ ∃ x ∈ S.old, q (S.bitmap x) := by
  constructor
  · rintro ⟨x, hx, hq⟩
    exact ⟨x, r.sub.subset hx, hq⟩
  · rintro ⟨x, hx, hq⟩
    obtain ⟨y, hy, same, _⟩ := r.cheapest x hx
    exact ⟨y, hy, same.symm ▸ hq⟩

/-- No occupied class disappears. This gives spare tickets for unused
classes and retains the original universe of graph vertices. -/
theorem Reduction.support (r : Reduction S E ys) (w : W) :
    w ∈ S.classes ↔ ∃ y ∈ ys, S.bitmap y = w := by
  rw [r.feasible (fun z => z = w)]
  exact ((valuesSpec _).2 w).trans List.mem_map

/-- This definition requires an actual realizing row. -/
def HasMinimum (T : Table R W) (rows : List R) (q : W → Prop) (m : Int) : Prop :=
  (∃ x ∈ rows, q (T.bitmap x) ∧ T.cost x = m) ∧
    ∀ x ∈ rows, q (T.bitmap x) → m ≤ T.cost x

theorem Reduction.minimum (r : Reduction S E ys) (q : W → Prop) (m : Int) :
    HasMinimum S ys q m ↔ HasMinimum S S.old q m := by
  constructor
  · rintro ⟨⟨x, hx, hq, price⟩, lower⟩
    refine ⟨⟨x, r.sub.subset hx, hq, price⟩, ?_⟩
    intro z hz allowed
    obtain ⟨y, hy, same, least⟩ := r.cheapest z hz
    exact Int.le_trans (lower y hy (same.symm ▸ allowed)) (least z hz rfl)
  · rintro ⟨⟨x, hx, hq, price⟩, lower⟩
    obtain ⟨y, hy, same, least⟩ := r.cheapest x hx
    have allowed : q (S.bitmap y) := same.symm ▸ hq
    have lo := lower y (r.sub.subset hy) allowed
    have hi := least x hx rfl
    exact ⟨⟨y, hy, allowed, by omega⟩, fun z hz => lower z (r.sub.subset hz)⟩

/-- Projection codomains may depend on the node. The same matching is used
on both sides. Any independent proof of its fullness remains applicable. -/
theorem Reduction.limits (r : Reduction S E ys)
    {V U : Type} {A : V → Type} (proj : (v : V) → R → A v) (b : V → Nat)
    (H : Nat) (required : R → U → Prop) (matching : U → Prop)
    (size : S.old.length ≤ H) (caps : ∀ v, count (proj v) S.old ≤ b v)
    (common : ∀ x ∈ S.old, ∀ a, required x a → matching a) :
    ys ≠ [] ∧ ys.Nodup ∧ ys.length ≤ H ∧ (∀ v, count (proj v) ys ≤ b v) ∧
      ∀ x ∈ ys, ∀ a, required x a → matching a := by
  refine ⟨?_, S.distinct.sublist r.sub, Nat.le_trans r.sub.length_le size,
    fun v => Nat.le_trans (countMono _ r.sub.subset) (caps v),
    fun x hx => common x (r.sub.subset hx)⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S.old S.nonempty
  obtain ⟨y, hy, _⟩ := r.cheapest x hx
  intro empty
  rw [empty] at hy
  exact List.not_mem_nil hy

private def pairs {A B : Type} (as : List A) (bs : List B) : List (A × B) :=
  as.flatMap fun a => bs.map fun b => (a, b)

private theorem pairSize {A B : Type} (as : List A) (bs : List B) :
    (pairs as bs).length ≤ as.length * bs.length :=
  sumBound _ _ _ (fun _ _ => by simp)

private theorem memPair {A B : Type} {as : List A} {bs : List B} {a : A} {b : B}
    (ha : a ∈ as) (hb : b ∈ bs) : (a, b) ∈ pairs as bs :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- A single archive decoder injects the old table into classes × keys. -/
theorem archiveBound {e : Edge R W K P} (ok : Valid S ys e)
    (keys : List K) (contains : ∀ x ∈ S.old, e.key x ∈ keys) :
    S.old.length ≤ S.D * keys.length := by
  let code := fun x => (S.bitmap x, e.key x)
  have unique := DayTrim.archiveDistinct code (fun a => e.archive a.2 a.1)
    S.old S.distinct (fun x hx => ok.decode x (S.listed hx))
  rw [← List.length_map (as := S.old) code]
  apply Nat.le_trans _ (pairSize S.classes keys)
  apply DayTrim.nodupBound unique
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact memPair (occupied S hx) (contains x hx)

/-- Take the minimum with d K L₁ L₂ for the *same* table and any previous
bound. A real edge supplies the all-menu archive equation. -/
theorem Reduction.threeSymbols {k l₁ l₂ n : Nat}
    {F : I → Edge R W (Fin k × Fin l₁ × Fin l₂) P}
    (r : Reduction S F ys) (i : I) (bound : ys.length ≤ n) :
    ys.length ≤ min n (S.d * k * l₁ * l₂) := by
  obtain ⟨a, good⟩ := r.edges
  let ks := List.ofFn (fun x : Fin k => x)
  let ls := List.ofFn (fun x : Fin l₁ => x)
  let rs := List.ofFn (fun x : Fin l₂ => x)
  let keys := pairs ks (pairs ls rs)
  have all : ∀ t : Fin k × Fin l₁ × Fin l₂, t ∈ keys := by
    rintro ⟨u, v, w⟩
    exact memPair (List.mem_ofFn.mpr ⟨u, rfl⟩)
      (memPair (List.mem_ofFn.mpr ⟨v, rfl⟩) (List.mem_ofFn.mpr ⟨w, rfl⟩))
  have len : keys.length ≤ k * (l₁ * l₂) := by
    have len := Nat.le_trans (pairSize ks (pairs ls rs))
      (Nat.mul_le_mul_left _ (pairSize ls rs))
    simpa only [ks, ls, rs, List.length_ofFn] using len
  have b := archiveBound (good i).2 keys (fun _ _ => all _)
  refine Nat.le_min.mpr ⟨bound, ?_⟩
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.le_trans r.sub.length_le (Nat.le_trans b (Nat.mul_le_mul (occupiedBound S) len))


/-- An explicit rule for the next morning. The interface hypothesis says
what it means for a program to be accepted at a source class: every ban
gives a legal answer in the next source. The delivered ticket is chosen by
the NEXT edge. In particular the rule works across the wrap of a cycle.

Even unused occupied classes receive a spare of the right class.
The same pick function is used both
for today's writing and for delivery after the preceding edge.
-/
theorem Reduction.dispatch (r : Reduction S E ys) {U : Type}
    (next : I → I) (read : P → W → U → W) (legal : W → U → W → Prop)
    (sound : ∀ i w, w ∈ (E i).sources.map S.bitmap →
      ∀ f, (E i).accept f w → ∀ u, legal w u (read f w u) ∧
        read f w u ∈ (E (next i)).sources.map S.bitmap) :
    ∃ (pick : I → W → R) (fast : I → K → P),
      (∀ i, ∀ x ∈ S.raw, (E i).archive ((E i).key x) (S.bitmap x) = x) ∧
      (∀ i w, pick i w ∈ ys ∧ (w ∈ S.classes → S.bitmap (pick i w) = w)) ∧
      ∀ i w, w ∈ (E i).sources.map S.bitmap →
        pick i w ∈ ys ∧ S.bitmap (pick i w) = w ∧
        (E i).accept (fast i ((E i).key (pick i w))) w ∧
        ∀ u, let v := read (fast i ((E i).key (pick i w))) w u
             legal w u v ∧ v ∈ (E (next i)).sources.map S.bitmap ∧
               pick (next i) v ∈ ys ∧ S.bitmap (pick (next i) v) = v := by
  obtain ⟨a, good⟩ := r.edges
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil S.old S.nonempty
  obtain ⟨fallback, kept, _⟩ := r.cheapest x₀ hx₀
  have localPick : ∀ i w, ∃ x, x ∈ ys ∧ (w ∈ S.classes → S.bitmap x = w) ∧
      (w ∈ (E i).sources.map S.bitmap →
        S.bitmap x = w ∧ (E i).accept ((a i).2 ((E i).key x)) w) := by
    intro i w
    by_cases hw : w ∈ (E i).sources.map S.bitmap
    · rw [← (good i).1] at hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact ⟨x, (good i).2.stored hx, fun _ => rfl, fun _ => ⟨rfl, (good i).2.serve x hx⟩⟩
    · by_cases present : w ∈ S.classes
      · obtain ⟨y, hy, eq⟩ := (r.support w).mp present
        exact ⟨y, hy, fun _ => eq, fun h => False.elim (hw h)⟩
      · exact ⟨fallback, kept, fun h => False.elim (present h), fun h => False.elim (hw h)⟩
  have picks := fun i => Classical.axiomOfChoice (localPick i)
  obtain ⟨pick, hpick⟩ := Classical.axiomOfChoice picks
  refine ⟨pick, fun i => (a i).2, fun i => (good i).2.decode,
    fun i w => ⟨(hpick i w).1, (hpick i w).2.1⟩, ?_⟩
  intro i w hw
  obtain ⟨same, accepts⟩ := (hpick i w).2.2 hw
  refine ⟨(hpick i w).1, same, accepts, ?_⟩
  intro u
  obtain ⟨ok, target⟩ := sound i w hw _ accepts u
  exact ⟨ok, target, (hpick (next i) _).1, ((hpick (next i) _).2.2 target).1⟩

end RAMTable

#print axioms RAMTable.countMono
#print axioms RAMTable.occupiedBound
#print axioms RAMTable.squareBound
#print axioms RAMTable.periodKeep
#print axioms RAMTable.periodBound
#print axioms RAMTable.noDateBound
#print axioms RAMTable.Reduction.feasible
#print axioms RAMTable.Reduction.support
#print axioms RAMTable.Reduction.minimum
#print axioms RAMTable.Reduction.limits
#print axioms RAMTable.archiveBound
#print axioms RAMTable.Reduction.threeSymbols
#print axioms RAMTable.Reduction.dispatch

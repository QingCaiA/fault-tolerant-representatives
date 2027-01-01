import Service
import Joint

/-!
E.3, part 1.  From the two-station service model to a table edge and back.
The private alphabet may have several permitted letters per original.
We select a letter that works on the morning whenever one exists and
an archivable letter otherwise. The new service retains ALL permissions.
-/
namespace RAMLink
open RAMService RAMCalendar

abbrev Bits (S : Setup) := S.Name → Bool
abbrev Fast (S : Setup) := Ban S → Reader S (Kind S) S.f
abbrev Step (S : Setup) := RAMTable.Edge S.Row (Bits S) (Key S) (Fast S)

structure Menu (S : Setup) where
  raw : List S.Row
  old : List S.Row
  cost : S.Row → Int
  all : ∀ x, x ∈ raw
  distinct : raw.Nodup
  listed : ∀ x, x ∈ old ↔ S.kept x
  nodup : old.Nodup

variable {S : Setup}

def Menu.table (M : Menu S) : RAMTable.Table S.Row (Bits S) where
  raw := M.raw
  old := M.old
  cost := M.cost
  bitmap := S.bit
  listed := fun {x} _ => M.all x
  nonempty := List.ne_nil_of_mem ((M.listed _).mpr S.hasSample)
  distinct := M.nodup

def accept (J : Kind S → Prop) (f : Fast S) (w : Bits S) : Prop :=
  ∀ u, let y := RAMProbe.run (fun v : Bits S => v) w (f u).val
       avoids S y u ∧ (∀ z, w z = true → y.val z = false) ∧ J y

def encodeStep (J : Kind S → Prop) (p : Program S) (write : S.Row → Fin S.k)
    (xs : List S.Row) : Step S where
  sources := xs
  key := fun x => encode S p x (write x)
  archive := fun k w => RAMProbe.run (fun v : Bits S => v) w (p.slow k).val
  accept := accept J
  fast := p.fast

/-- A code for the edge. No witness is postulated by the final bounds.
The field 'covers' records all source classes, including rare ones. -/
structure Code (M : Menu S) (I J : Kind S → Prop) where
  fromVertex : Vertex (model S) I
  toVertex : Vertex (model S) J
  p : Program S
  archival : archived S p
  write : S.Row → Fin S.k
  permitted : ∀ x, p.permit x (write x)
  xs : List S.Row
  covers : ∀ c, I c → c.val ∈ xs.map S.bit
  only : ∀ c : Kind S, c.val ∈ xs.map S.bit → I c
  valid : RAMTable.Valid M.table M.old (encodeStep J p write xs)

def Code.step {M : Menu S} {I J : Kind S → Prop} (c : Code M I J) : Step S :=
  encodeStep J c.p c.write c.xs

private theorem byBits {A : Type} (x : S.Row) (t : RAMProbe.Tree S.Name A) :
    RAMProbe.run (fun v : Bits S => v) (S.bit x) t = RAMProbe.run S.bit x t := by
  induction t with
  | leaf => rfl
  | ask q no yes a b => simp only [RAMProbe.run,a,b]

private theorem thin {X Y : Type} (f : X → Y) (xs : List X) :
    ∃ ys : List X, ys ⊆ xs ∧ (ys.map f).Nodup ∧ xs.map f ⊆ ys.map f := by
  induction xs with
  | nil => exact ⟨[], List.Subset.refl _, List.nodup_nil, List.Subset.refl _⟩
  | cons x xs ih =>
    obtain ⟨ys, sub, nd, keep⟩ := ih
    by_cases hx : f x ∈ ys.map f
    · refine ⟨ys, fun _ h => List.mem_cons.mpr (.inr (sub h)), nd, ?_⟩
      intro z hz
      rw [List.map_cons] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact keep hz
    · refine ⟨x :: ys, List.cons_subset_cons x sub, ?_, ?_⟩
      · rw [List.map_cons]
        exact List.nodup_cons.mpr ⟨hx, nd⟩
      · rw [List.map_cons, List.map_cons]
        exact List.cons_subset_cons _ keep

/-- Compilation preserves the original-ID archive even for rows that
never occur in a source. The fast readers query real occupancy bits. -/
theorem compile (M : Menu S) {I J : Kind S → Prop} (edge : Edge (model S) I J) :
    Nonempty (Code M I J) := by
  classical
  obtain ⟨vi, vj, p, ar, pick⟩ := (edgeSpecification S I J).mp edge
  let usable := fun (x : S.Row) (z : Fin S.k) =>
    accept J (p.fast (encode S p x z)) (S.bit x)
  let wanted := fun x => ∃ z, p.permit x z ∧ usable x z
  have choice : ∀ x, ∃ z, p.permit x z ∧ (wanted x → usable x z) := by
    intro x
    by_cases h : wanted x
    · obtain ⟨z, hz, ok⟩ := h
      exact ⟨z, hz, fun _ => ok⟩
    · obtain ⟨z, hz⟩ := ar.1 x
      exact ⟨z, hz, fun q => False.elim (h q)⟩
  obtain ⟨write, hw⟩ := Classical.axiomOfChoice choice
  let active := fun x => ∃ c : Kind S, I c ∧ S.bit x = c.val
  let pool := M.old.filter (fun x => decide (wanted x ∧ active x))
  have good : ∀ x, x ∈ pool ↔ x ∈ M.old ∧ wanted x ∧ active x := by simp [pool]
  obtain ⟨xs, sub, nd, keep⟩ := thin S.bit pool
  refine ⟨⟨vi, vj, p, ar, write, fun x => (hw x).1, xs, ?_, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨t, eq, allow, ok⟩ := pick c hc
    refine keep (List.mem_map.mpr ⟨t.1.val, (good _).mpr
      ⟨(M.listed _).mpr t.1.property, ⟨t.2, allow, ?_⟩,
        c, hc, congrArg Subtype.val eq⟩, congrArg Subtype.val eq⟩)
    intro u
    simpa only [byBits] using (ok u)
  · intro c hc
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp hc
    obtain ⟨d, hd, same⟩ := ((good _).mp (sub hx)).2.2
    have e : d = c := Subtype.ext (same.symm.trans eq)
    exact e ▸ hd
  · refine ⟨fun {x} h => ((good _).mp (sub h)).1, nd, ?_, ?_⟩
    · intro x _
      change RAMProbe.run (fun v : Bits S => v) (S.bit x)
        (p.slow (encode S p x (write x))).val = x
      rw [byBits]
      exact ar.2 _ _ (hw x).1
    · exact fun x hx => (hw x).2 ((good _).mp (sub hx)).2.1

/-- The new game has exactly the surviving row IDs and the old set of
occupied bitmaps. The latter condition changes neither alphabet nor probe. -/
structure Cut (M : Menu S) where
  rows : List S.Row
  sub : rows.Sublist M.old
  cover : ∀ x, S.kept x → ∃ y ∈ rows, S.bit y = S.bit x

variable {M : Menu S} {I J : Kind S → Prop}

def fromReduction {A : Type} {E : A → Step S} {rows : List S.Row}
    (r : RAMTable.Reduction M.table E rows) : Cut M :=
  ⟨rows, r.sub, fun x hx => by
    obtain ⟨y, hy, eq, _⟩ := r.cheapest x ((M.listed x).mpr hx)
    exact ⟨y, hy, eq⟩⟩

noncomputable def Cut.game (C : Cut M) : Setup :=
  let live := C.cover S.sample S.hasSample
  { S with kept := fun x => x ∈ C.rows, sample := Classical.choose live,
           hasSample := (Classical.choose_spec live).1 }

def Cut.lift (C : Cut M) (c : Kind C.game) : Kind S :=
  ⟨c.val, by
    obtain ⟨x, hx, eq⟩ := c.property
    exact ⟨x, (M.listed _).mp (C.sub.subset hx), eq⟩⟩

def Cut.lower (C : Cut M) (c : Kind S) : Kind C.game :=
  ⟨c.val, by
    obtain ⟨x, hx, eq⟩ := c.property
    obtain ⟨y, hy, bits⟩ := C.cover x hx
    exact ⟨y, hy, bits.trans eq⟩⟩

def Cut.node (C : Cut M) (I : Kind S → Prop) : Kind C.game → Prop :=
  fun c => I (C.lift c)

theorem Cut.vertex (C : Cut M) (v : Vertex (model S) I) :
    Vertex (model C.game) (C.node I) := by
  intro u
  obtain ⟨c, hc, av⟩ := v u
  exact ⟨C.lower c, hc, av⟩

private def relabel {X A B : Type} (g : A → B) :
    RAMProbe.Tree X A → RAMProbe.Tree X B
  | .leaf a => .leaf (g a)
  | .ask q no yes => .ask q (relabel g no) (relabel g yes)

private theorem relabelDepth {X A B : Type} (g : A → B) (t : RAMProbe.Tree X A) :
    RAMProbe.depth (relabel g t) = RAMProbe.depth t := by
  induction t with
  | leaf => rfl
  | ask q no yes a b => simp only [relabel,RAMProbe.depth,a,b]

private theorem relabelRead {A B : Type} (g : A → B) (x : S.Row)
    (t : RAMProbe.Tree S.Name A) :
    RAMProbe.run S.bit x (relabel g t) = g (RAMProbe.run S.bit x t) := by
  induction t with
  | leaf => rfl
  | ask q no yes a b =>
    cases h : S.bit x q <;> simp [relabel,RAMProbe.run,h,a,b]

def Cut.rebuild (C : Cut M) (p : Program S) (fast : Key S → Fast S) : Program C.game where
  L := p.L
  R := p.R
  permit := p.permit
  slow := p.slow
  fast := fun k u => ⟨relabel C.lower (fast k u).val, by
    rw [relabelDepth]
    exact (fast k u).property⟩

/-- Retain both station maps, all original permitted private letters and
the entire archive reader, including its depth bound. -/
theorem Cut.archived (C : Cut M) {p : Program S} (ok : archived S p)
    (fast : Key S → Fast S) : archived C.game (C.rebuild p fast) := ok

theorem Cut.read (C : Cut M) (p : Program S) (fast : Key S → Fast S)
    (t : Ticket C.game) (u : Ban S) :
    morning C.game (C.rebuild p fast) t u =
      C.lower (RAMProbe.run (fun w : Bits S => w) (S.bit t.1.val)
        (fast (encode S p t.1.val t.2) u).val) := by
  rw [byBits]
  exact relabelRead (S := S) _ _ _

/-- Turn the keys and fast programs supplied by a table reduction back
into a genuine service edge. This proves both probe budgets and every
permitted archive injection, even for unused and deleted IDs. -/
theorem restore (C : Cut M) (q : Code M I J) (xs : List S.Row)
    (f : Key S → Fast S) (align : xs.map S.bit = q.xs.map S.bit)
    (ok : RAMTable.Valid M.table C.rows {q.step with sources := xs, fast := f}) :
    Edge (model C.game) (C.node I) (C.node J) := by
  apply (edgeSpecification C.game _ _).mpr
  refine ⟨C.vertex q.fromVertex, C.vertex q.toVertex, C.rebuild q.p f,
    C.archived q.archival f, ?_⟩
  intro c hc
  have mem := q.covers (C.lift c) hc
  rw [← align] at mem
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
  let t : Ticket C.game := (⟨x,ok.stored hx⟩, q.write x)
  refine ⟨t, Subtype.ext eq, q.permitted x, ?_⟩
  intro u
  rw [C.read]
  exact ok.serve x hx u

theorem restoreFamily {A : Type} {B D : A → Kind S → Prop}
    (codes : ∀ i, Code M (B i) (D i)) {ys : List S.Row}
    (r : RAMTable.Reduction M.table (fun i => (codes i).step) ys) (i : A) :
    let C := fromReduction (M := M) r
    Edge (model C.game) (C.node (B i)) (C.node (D i)) := by
  obtain ⟨a, ha⟩ := r.edges
  exact restore (fromReduction r) (codes i) (a i).1 (a i).2 (ha i).1 (ha i).2

def Cut.original (C : Cut M) (B : Kind C.game → Prop) : Kind S → Prop :=
  fun c => B (C.lower c)

theorem Cut.backVertex (C : Cut M) {B : Kind C.game → Prop} (v : Vertex (model C.game) B) :
    Vertex (model S) (C.original B) := by
  intro u
  obtain ⟨c, hc, av⟩ := v u
  exact ⟨C.lift c, hc, av⟩

private def enlarge (C : Cut M) (p : Program C.game) : Program S where
  L := p.L
  R := p.R
  permit := p.permit
  slow := p.slow
  fast := fun k u => ⟨relabel C.lift (p.fast k u).val, by
    rw [relabelDepth]
    exact (p.fast k u).property⟩

/-- A row restriction preserving the occupied classes cannot create a
new service edge. The promise to archive *all* IDs is used here. -/
theorem Cut.backEdge (C : Cut M) {B D : Kind C.game → Prop}
    (edge : Edge (model C.game) B D) : Edge (model S) (C.original B) (C.original D) := by
  obtain ⟨vb, vd, p, ar, use⟩ := (edgeSpecification C.game _ _).mp edge
  apply (edgeSpecification S _ _).mpr
  refine ⟨C.backVertex vb, C.backVertex vd, enlarge C p, ar, ?_⟩
  intro c hc
  obtain ⟨t, eq, write, ok⟩ := use (C.lower c) hc
  let t' : Ticket S := (⟨t.1.val,(M.listed _).mp (C.sub.subset t.1.property)⟩, t.2)
  have same : kind S t' = c := congrArg C.lift eq
  refine ⟨t', same, write, ?_⟩
  intro u
  have read : morning S (enlarge C p) t' u = C.lift (morning C.game p t u) :=
    relabelRead (S := S) _ _ _
  rw [read]
  exact ok u

/-- Equality of graphs up to the canonical identification by bitmaps. -/
def SameGraph (C : Cut M) :=
  ∀ I J, Edge (model S) I J ↔ Edge (model C.game) (C.node I) (C.node J)

theorem allEdges {ys : List S.Row}
    (reduce : ∀ (E : Unit → Step S), (∀ i, RAMTable.Valid M.table M.old (E i)) →
      RAMTable.Reduction M.table E ys)
    (C : Cut M) (eq : C.rows = ys) : SameGraph C := by
  intro I J
  constructor
  · intro h
    obtain ⟨q⟩ := compile M h
    obtain ⟨a, ha⟩ := (reduce (fun _ => q.step) (fun _ => q.valid)).edges
    refine restore C q (a ()).1 (a ()).2 (ha ()).1 ?_
    rw [eq]
    exact (ha ()).2
  · exact fun h => C.backEdge h

end RAMLink
#print axioms RAMLink.Cut.backVertex
#print axioms RAMLink.Cut.backEdge
#print axioms RAMLink.allEdges
#print axioms RAMLink.Cut.vertex
#print axioms RAMLink.Cut.archived
#print axioms RAMLink.Cut.read
#print axioms RAMLink.restore
#print axioms RAMLink.restoreFamily
#print axioms RAMLink.compile

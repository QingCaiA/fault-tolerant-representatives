import Link

/-!
E.3, part 2.  Three bounds starting at actual service policies. A single
table is used for mass, original minima, projection and booking constraints,
archive injections, and the new calendar. A square cut even preserves
the whole transition graph and all time horizons in both directions.
-/
namespace RAMPlan
open RAMLink RAMService RAMCalendar

private structure Transfer (X Y : Model) where
  node : Node X → Node Y
  vertex : ∀ {I}, Vertex X I → Vertex Y (node I)
  edge : ∀ {I J}, Edge X I J → Edge Y (node I) (node J)

variable {X Y : Model}

private theorem Transfer.walk (f : Transfer X Y) {n : Nat} {B : Nat → Node X}
    (w : Walk X B n) : Walk Y (fun i => f.node (B i)) n :=
  ⟨f.vertex w.1, fun i hi => f.edge (w.2 i hi)⟩

private theorem Transfer.through (f : Transfer X Y) {n : Nat} (h : Through X n) :
    Through Y n := by
  obtain ⟨_, w⟩ := (through_iff_walk _ _).mp h
  exact (through_iff_walk _ _).mpr ⟨_, f.walk w⟩

private theorem Transfer.period (f : Transfer X Y) {p : Nat} (hp : 0 < p)
    (h : Periodic X p) : Periodic Y p := by
  obtain ⟨_, w, back⟩ := (periodic_iff_closed _ hp).mp h
  exact (periodic_iff_closed _ hp).mpr ⟨_, f.walk w, congrArg f.node back⟩

private theorem Transfer.free (f : Transfer X Y) (h : Free X) : Free Y := by
  obtain ⟨b, r, sound⟩ := h
  let d := deploy b r
  let B := fun i => f.node (phaseUnion id d i)
  have e : ∀ i, Edge Y (B i) (B (i+1)) := fun i =>
    f.edge (phase_union_edge (M := X) (a := fun n => (r n).program) (clock := id)
      (d := d) (onNight := Forever) sound i (.inr trivial) (fun _ _ => trivial)
      (fun _ eq => congrArg Nat.succ eq))
  obtain ⟨rules, run⟩ := Classical.axiomOfChoice
    (fun i => (edge_iff_rule.mp (e i)).2.2)
  obtain ⟨start, ok, _⟩ := implement (M := Y) (onNight := Forever) (B := B) (r := rules)
    (fun _ _ => trivial) (e 0).1 (fun i _ => run i)
  exact ⟨start, rules, ok⟩

variable {S : Setup} {M : Menu S}

theorem calendars {C : Cut M} (g : SameGraph C) :
    (∀ n, Through (model S) n ↔ Through (model C.game) n) ∧
    (∀ p, 0 < p → (Periodic (model S) p ↔ Periodic (model C.game) p)) ∧
    (Free (model S) ↔ Free (model C.game)) := by
  let f : Transfer (model S) (model C.game) :=
    ⟨C.node, C.vertex, fun {_ _} h => (g _ _).mp h⟩
  let b : Transfer (model C.game) (model S) :=
    ⟨C.original, C.backVertex, C.backEdge⟩
  exact ⟨fun _ => ⟨f.through, b.through⟩,
    fun _ hp => ⟨f.period hp, b.period hp⟩, ⟨f.free, b.free⟩⟩

/-- M.raw lists all original IDs. The matching is fixed here and the
same membership predicate is used before and after deleting rows.
Physical fullness of that matching is an independent input condition. -/
structure Contract (M : Menu S) where
  names : List S.Name
  all : ∀ z, z ∈ names
  base : S.Row → Nat
  positive : ∀ x, 0 < base x
  V : Type
  A : V → Type
  E : Type
  limit : Nat
  cap : V → Nat
  proj : (v : V) → S.Row → A v
  pin : S.Row → E → Prop
  matching : E → Prop

noncomputable def Contract.test (P : Contract M) :
    RAMLedger.Context M.raw S.Name → Bits S → Bool := by
  classical
  exact RAMLedger.eligible P.names S.bit (fun w z => w z)

theorem eligible (P : Contract M) (q : RAMLedger.Context M.raw S.Name) (w : Bits S) :
    P.test q w = true ↔
      ∀ z, w z = true → RAMLedger.yesterday S.bit (fun v z => v z) q z = false ∧
        q.2 ≠ some z := by
  classical
  exact RAMLedger.eligible_iff P.names P.all S.bit (fun v z => v z) q w

def Approved (P : Contract M) (xs : List S.Row) : Prop := by
  classical
  exact (∃ wt, RAMLedger.Accounts M.raw xs P.base wt M.cost S.bit P.test) ∧
    RAMLedger.Within xs P.limit P.cap P.proj P.pin P.matching

private theorem approval {P : Contract M} {A : Type} {ys : List S.Row} {E : A → Step S}
    (a : Approved P M.old) (r : RAMTable.Reduction M.table E ys) : Approved P ys := by
  classical
  obtain ⟨⟨wt, audit⟩, fit⟩ := a
  have cert := RAMJoint.combine (base := P.base) (wt := wt) (test := P.test)
    (cap := P.cap) (limit := P.limit) (proj := P.proj) (pin := P.pin) (M := P.matching)
    audit fit r
  exact ⟨cert.assigned, cert.fit⟩

variable {P : Contract M}

noncomputable def symbolBound (M : Menu S) :=
  M.table.d * S.k * S.l₁ * S.l₂

private theorem symbolCount {T : RAMTable.Table S.Row (Bits S)} {e : Step S}
    (v : RAMTable.Valid T T.old e) :
    T.old.length ≤ T.d * S.k * S.l₁ * S.l₂ := by
  let F := fun _ : Unit => e
  have self : RAMTable.Reduction T F T.old := by
    refine ⟨List.Sublist.refl _, ?_, fun i => ((F i).sources, (F i).fast),
      fun _ => ⟨rfl, v⟩⟩
    obtain ⟨ys, _, _, all⟩ := RAMTable.squareBound T
    have red := all F (fun _ => v)
    intro x hx
    obtain ⟨y, hy, h⟩ := red.cheapest x hx
    exact ⟨y, red.sub.subset hy, h⟩
  exact Nat.le_trans (self.threeSymbols () (Nat.le_refl _)) (Nat.min_le_right _ _)

/-- The alphabet bound applies even to the entire raw menu. -/
theorem rawSymbols {I J : Kind S → Prop} (M : Menu S) (edge : Edge (model S) I J) :
    M.raw.length ≤ symbolBound M := by
  obtain ⟨q⟩ := compile M edge
  let T : RAMTable.Table S.Row (Bits S) :=
    {M.table with
      old := M.raw
      listed := List.Subset.refl _
      distinct := M.distinct
      nonempty := List.ne_nil_of_mem (M.all S.sample)}
  have raw : RAMTable.Valid T T.old q.step :=
    ⟨fun {x} _ => M.all x, q.valid.unique, q.valid.decode, q.valid.serve⟩
  exact symbolCount (S := S) raw

theorem symbols {I J : Kind S → Prop} (M : Menu S) (edge : Edge (model S) I J) :
    M.old.length ≤ symbolBound M := by
  have h : M.old.length ≤ M.raw.length := DayTrim.nodupBound M.nodup (fun {x} _ => M.all x)
  exact Nat.le_trans h (rawSymbols M edge)

/-- Uniform cut. It is chosen before any clock, edge or dispatch history. -/
theorem uniform (a : Approved P M.old) :
    ∃ C : Cut M, C.rows.length ≤ M.table.D ^ 2 ∧ C.rows.length ≤ M.table.d ^ 2 ∧
      Approved P C.rows ∧ SameGraph C := by
  obtain ⟨ys, b, d, all⟩ := RAMTable.squareBound M.table
  let E : Empty → Step S := fun e => e.elim
  have red := all E (fun i => i.elim)
  exact ⟨fromReduction red, b, d, approval a red, allEdges
    (fun F => all F) (fromReduction red) rfl⟩

/-- The same smaller table and one common weight assignment work with
every successful public clock and every finite horizon at once. -/
theorem arbitrary (a : Approved P M.old) (win : Free (model S)) :
    ∃ C : Cut M, C.rows.length ≤ min (M.table.d ^ 2) (symbolBound M) ∧
      C.rows.length ≤ M.table.D ^ 2 ∧ Approved P C.rows ∧ SameGraph C ∧
      Free (model C.game) := by
  obtain ⟨C, b, d, kept, eq⟩ := uniform a
  obtain ⟨B, _, steps⟩ := (through_iff_walk _ 1).mp (free_through win 1)
  have s := symbols M (steps 0 (by decide))
  exact ⟨C, Nat.le_min.mpr ⟨d, Nat.le_trans C.sub.length_le s⟩,
    b, kept, eq, (calendars eq).2.2.mp win⟩

/-- Exact p-edge walk, including the wrap. The service program on
each reduced edge is reassembled by restoreFamily. -/
theorem period {p : Nat} (hp : 0 < p) (a : Approved P M.old) (win : Periodic (model S) p) :
    ∃ C : Cut M,
      C.rows.length ≤ min (M.table.d * min M.table.d (p+1)) (symbolBound M) ∧
      C.rows.length ≤ M.table.D * min M.table.D (p+1) ∧ Approved P C.rows ∧
      Periodic (model C.game) p := by
  obtain ⟨B, walk, back⟩ := (periodic_iff_closed _ hp).mp win
  let codes := fun i : Fin p => Classical.choice (compile M (walk.2 i.val i.isLt))
  let E := fun i => (codes i).step
  obtain ⟨ys, b, d, r⟩ := RAMTable.periodBound (S := M.table) (F := E)
    (fun i => (codes i).valid)
  let C := fromReduction (M := M) r
  refine ⟨C, r.threeSymbols ⟨0,hp⟩ d, b, approval a r,
    (periodic_iff_closed _ hp).mpr ⟨fun i => C.node (B i),
      ⟨C.vertex walk.1, ?_⟩, congrArg C.node back⟩⟩
  intro i hi
  exact restoreFamily (B := fun i : Fin p => B i.val) (D := fun i => B (i.val+1))
    codes r ⟨i, hi⟩

/-- No date after the opening. A loop is exactly a period-one clock. -/
theorem dateless (a : Approved P M.old) (win : Feasible (model S) Forever (fun _ => 0)) :
    ∃ C : Cut M, C.rows.length ≤ min (min (2*M.table.d) (M.table.d^2)) (symbolBound M) ∧
      Approved P C.rows ∧ Feasible (model C.game) Forever (fun _ => 0) := by
  have one : ∀ X, Periodic X 1 = Feasible X Forever (fun _ => 0) := by
    intro X
    exact congrArg (Feasible X Forever) (funext Nat.mod_one)
  rw [← one] at win
  obtain ⟨C, b, _, ok, w⟩ := period (by decide : 0 < 1) a win
  rw [one] at w
  obtain ⟨d, s⟩ := Nat.le_min.mp b
  refine ⟨C, Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_, ?_⟩, s⟩, ok, w⟩
  · rw [Nat.mul_comm]
    exact Nat.le_trans d (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
  · rw [Nat.pow_two]
    exact Nat.le_trans d (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))

end RAMPlan
#print axioms RAMPlan.rawSymbols
#print axioms RAMPlan.symbols
#print axioms RAMPlan.uniform
#print axioms RAMPlan.arbitrary
#print axioms RAMPlan.period
#print axioms RAMPlan.dateless
#print axioms RAMPlan.calendars
#print axioms RAMPlan.eligible

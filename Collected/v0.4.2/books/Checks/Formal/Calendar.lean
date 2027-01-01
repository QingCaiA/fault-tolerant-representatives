import Std

/-!
End chapter, long-run criterion.  Day 0 is the FIRST ACTUAL dispatch.
There is no starting symbol in any vertex. A history lists previous bans
most recent first. Appending a day in real time therefore prepends a ban.

The interface below takes the one-night semantics as data, not the graph.
C ranges over the distinct retained occupancy classes. T is a retained
row together with its actual private write. P ranges over raw one-night
programs, including the station maps, private-write permissions, common
decoder and morning reader. `archived` checks every original and every permitted
write, including deleted rows. `uses` tests the actual ticket against this
same program. `read` denotes the class returned by its bounded morning
reader on this ticket and ban (invalid branches must fail `uses`).
Information restrictions, depth budgets and the correctness of the local
tree enumerator are obligations of this interface, not proved here.

Even a terminal day needs a retained representative, but no archive.
A raw default program is used only where no night is checked.
-/
namespace RAMCalendar

structure Model where
  C : Type
  U : Type
  T : Type
  P : Type
  emptyBan : U
  raw : P
  kind : T → C
  spare : ∀ c : C, { t : T // kind t = c }
  avoids : C → U → Prop
  follows : C → C → Prop
  archived : P → Prop
  uses : P → T → Prop
  read : P → T → U → C

abbrev Node (M : Model) := M.C → Prop
abbrev Dispatch (M : Model) := M.U → List M.U → M.T

def Vertex (M : Model) (I : Node M) : Prop :=
  ∀ u, ∃ c, I c ∧ M.avoids c u

def Answers (M : Model) (a : M.P) (t : M.T) (J : Node M) : Prop :=
  M.uses a t ∧ ∀ v, M.avoids (M.read a t v) v ∧
    M.follows (M.kind t) (M.read a t v) ∧ J (M.read a t v)

def Edge (M : Model) (I J : Node M) : Prop :=
  Vertex M I ∧ Vertex M J ∧ ∃ a, M.archived a ∧
    ∀ c, I c → ∃ t, M.kind t = c ∧ Answers M a t J

/-- k nights, hence k+1 dispatches. The zero-edge case still needs a vertex. -/
def Walk (M : Model) (B : Nat → Node M) (k : Nat) : Prop :=
  Vertex M (B 0) ∧ ∀ i, i < k → Edge M (B i) (B (i+1))

def Closed (M : Model) (p : Nat) : Prop :=
  ∃ B, Walk M B p ∧ B p = B 0

/-- A permissive semantics for necessity: the ticket can even depend on
the entire history. Only its class is forced by the preceding morning read. -/
structure Sound (M : Model) (onNight : Nat → Prop) (a : Nat → M.P)
    (d : Dispatch M) : Prop where
  first : ∀ u, M.avoids (M.kind (d u [])) u
  written : ∀ u h, onNight h.length →
    M.archived (a h.length) ∧ M.uses (a h.length) (d u h)
  next : ∀ u h, onNight h.length → ∀ v,
    M.kind (d v (u :: h)) = M.read (a h.length) (d u h) v ∧
    M.avoids (M.kind (d v (u :: h))) v ∧
    M.follows (M.kind (d u h)) (M.kind (d v (u :: h)))

/-- Each chosen representative is a ticket of exactly the required class. -/
structure Rule (M : Model) where
  program : M.P
  pick : ∀ c : M.C, { t : M.T // M.kind t = c }

variable {M : Model}

/-- An executable policy without a history register. The recursive
evaluation just replays the past. Once the reader announces a class,
the ticket comes from the NEW night's rule. -/
def deploy (b : M.U → M.C) (r : Nat → Rule M) : Dispatch M
  | u, [] => ((r 0).pick (b u)).val
  | v, u :: h =>
    ((r (h.length + 1)).pick (M.read (r h.length).program (deploy b r u h) v)).val

def Feasible (M : Model) (onNight : Nat → Prop) (clock : Nat → Nat) : Prop :=
  ∃ (b : M.U → M.C) (r : Nat → Rule M),
    Sound M onNight (fun n => (r (clock n)).program)
      (deploy b (fun n => r (clock n)))

abbrev Forever (_ : Nat) : Prop := True

def Periodic (M : Model) (p : Nat) : Prop :=
  Feasible M Forever (fun n => n % p)

def Free (M : Model) : Prop := Feasible M Forever id

def Through (M : Model) (k : Nat) : Prop := Feasible M (fun n => n < k) id

/-- This is the union of actual occupied classes over ALL histories
on ALL dates of the given phase, with no start-of-game state. -/
def phaseUnion (clock : Nat → Nat) (d : Dispatch M) (i : Nat) : Node M :=
  fun c => ∃ (u : M.U) (h : List M.U), clock h.length = i ∧ M.kind (d u h) = c

private theorem daily_vertex {onNight : Nat → Prop} {a : Nat → M.P} {d : Dispatch M}
    (s : Sound M onNight a d) (clock : Nat → Nat) (n : Nat)
    (prior : n = 0 ∨ onNight (n-1)) : Vertex M (phaseUnion clock d (clock n)) := by
  intro v
  cases n with
  | zero => exact ⟨_, ⟨v, [], rfl, rfl⟩, s.first v⟩
  | succ n =>
    let h := List.replicate n M.emptyBan
    have len : h.length = n := List.length_replicate
    have hn : onNight h.length := by
      rw [len]
      exact prior.resolve_left (Nat.succ_ne_zero n)
    exact ⟨_, ⟨v, M.emptyBan :: h, by rw [List.length_cons, len], rfl⟩,
      (s.next M.emptyBan h hn v).2.1⟩

/-- A single common program works on the phase union. Only the histories
of the source phase must have a checked outgoing night. -/
theorem phase_union_edge {onNight : Nat → Prop} {a : Nat → M.P} {d : Dispatch M}
    {clock : Nat → Nat} (s : Sound M onNight (fun n => a (clock n)) d)
    (n : Nat) (prior : n = 0 ∨ onNight (n-1))
    (active : ∀ m, clock m = clock n → onNight m)
    (coherent : ∀ m, clock m = clock n → clock (m+1) = clock (n+1)) :
    Edge M (phaseUnion clock d (clock n)) (phaseUnion clock d (clock (n+1))) := by
  have hn := active n rfl
  refine ⟨daily_vertex s clock n prior, daily_vertex s clock (n+1) (.inr hn),
    a (clock n), ?_, ?_⟩
  · have len : (List.replicate n M.emptyBan).length = n := List.length_replicate
    have hw := (s.written M.emptyBan _ (len.symm ▸ hn : onNight
      (List.replicate n M.emptyBan).length)).1
    rw [len] at hw
    exact hw
  · rintro c ⟨u, h, eq, hc⟩
    have hh := active _ eq
    refine ⟨d u h, hc, ?_⟩
    rw [← eq]
    refine ⟨(s.written u h hh).2, ?_⟩
    intro v
    obtain ⟨readEq, av, fol⟩ := s.next u h hh v
    rw [← readEq]
    exact ⟨av, fol, v, u :: h, coherent _ eq, rfl⟩


/-- A checked edge can be converted to one common rule, including choices
for unused classes. Those extra choices never enter its obligations. -/
def Realizes (r : Rule M) (I J : Node M) : Prop :=
  M.archived r.program ∧ ∀ c, I c → Answers M r.program (r.pick c).val J

theorem edge_iff_rule {I J : Node M} :
    Edge M I J ↔ Vertex M I ∧ Vertex M J ∧ ∃ r, Realizes r I J := by
  constructor
  · rintro ⟨vi, vj, a, ha, select⟩
    have picks : ∀ c, ∃ t : { t : M.T // M.kind t = c },
        I c → Answers M a t.val J := by
      intro c
      by_cases hc : I c
      · obtain ⟨t, ht, ans⟩ := select c hc
        exact ⟨⟨t, ht⟩, fun _ => ans⟩
      · exact ⟨M.spare c, fun h => False.elim (hc h)⟩
    obtain ⟨pick, hpick⟩ := Classical.skolem.mp picks
    exact ⟨vi, vj, ⟨a, pick⟩, ha, hpick⟩
  · rintro ⟨vi, vj, r, ha, ans⟩
    exact ⟨vi, vj, r.program, ha,
      fun c hc => ⟨(r.pick c).val, (r.pick c).property, ans c hc⟩⟩

private theorem choose_rules (B : Nat → Node M) (succ : Nat → Nat)
    (active : Nat → Prop) (edges : ∀ i, active i → Edge M (B i) (B (succ i))) :
    ∃ r : Nat → Rule M, ∀ i, active i → Realizes (r i) (B i) (B (succ i)) := by
  apply (Classical.skolem (p := fun (i : Nat) (r : Rule M) =>
    active i → Realizes r (B i) (B (succ i)))).mp
  intro i
  by_cases on : active i
  · obtain ⟨rule, works⟩ := (edge_iff_rule.mp (edges i on)).2.2
    exact ⟨rule, fun _ => works⟩
  · exact ⟨⟨M.raw, M.spare⟩, fun h => False.elim (on h)⟩

/-- The source is not required to be reachable from any distinguished
node. This gives a legal initial selection for every possible first ban. -/
theorem direct_entry {I : Node M} (v : Vertex M I) (r : Nat → Rule M) :
    ∃ b : M.U → M.C, ∀ u,
      I (M.kind (deploy b r u [])) ∧ M.avoids (M.kind (deploy b r u [])) u := by
  obtain ⟨b, hb⟩ := Classical.skolem.mp v
  refine ⟨b, fun u => ?_⟩
  rw [deploy, ((r 0).pick (b u)).property]
  exact hb u

private theorem deployed_ticket (r : Nat → Rule M) (b : M.U → M.C)
    (u : M.U) (h : List M.U) :
    ((r h.length).pick (M.kind (deploy b r u h))).val = deploy b r u h := by
  cases h with
  | nil => rw [deploy, ((r 0).pick (b u)).property]; rfl
  | cons v h =>
    rw [deploy, ((r (h.length + 1)).pick _).property]
    rfl

private theorem deployed_read (r : Nat → Rule M) (b : M.U → M.C)
    (v u : M.U) (h : List M.U) : M.kind (deploy b r v (u :: h)) =
    M.read (r h.length).program (deploy b r u h) v := by
  rw [deploy, ((r (h.length + 1)).pick _).property]

/-- The inductive invariant ranges over every history, not just over
a single selected course of bans. No terminal archive is demanded. -/
theorem implement {onNight : Nat → Prop} {B : Nat → Node M} {r : Nat → Rule M}
    (down : ∀ n, onNight (n+1) → onNight n) (v : Vertex M (B 0))
    (step : ∀ n, onNight n → Realizes (r n) (B n) (B (n+1))) :
    ∃ b, Sound M onNight (fun n => (r n).program) (deploy b r) ∧
      ∀ u h, (h = [] ∨ onNight (h.length-1)) →
        B h.length (M.kind (deploy b r u h)) := by
  obtain ⟨b, start⟩ := direct_entry v r
  have respond : ∀ u h, onNight h.length → B h.length (M.kind (deploy b r u h)) →
      Answers M (r h.length).program (deploy b r u h) (B (h.length+1)) := by
    intro u h hon belongs
    have ans := (step _ hon).2 _ belongs
    rw [deployed_ticket] at ans
    exact ans
  have invariant : ∀ u h, (h = [] ∨ onNight (h.length-1)) →
      B h.length (M.kind (deploy b r u h)) := by
    intro u h
    induction h generalizing u with
    | nil => exact fun _ => (start u).1
    | cons w h ih =>
      intro prior
      have hon : onNight h.length := prior.resolve_left (by simp)
      have prev : h = [] ∨ onNight (h.length-1) := by
        cases h with
        | nil => exact .inl rfl
        | cons z l => exact .inr (down _ hon)
      rw [deployed_read]
      exact ((respond w h hon (ih w prev)).2 u).2.2
  have checked : ∀ u h, onNight h.length →
      Answers M (r h.length).program (deploy b r u h) (B (h.length+1)) := by
    intro u h hon
    apply respond u h hon
    apply invariant
    cases h with
    | nil => exact .inl rfl
    | cons w h => exact .inr (down _ hon)
  refine ⟨b, ⟨fun u => (start u).2, ?_, ?_⟩, invariant⟩
  · exact fun u h hon => ⟨(step _ hon).1, (checked u h hon).1⟩
  · intro u h hon v
    obtain ⟨av, fol, _⟩ := (checked u h hon).2 v
    rw [deployed_read]
    exact ⟨rfl, av, fol⟩


theorem through_iff_walk (M : Model) (k : Nat) :
    Through M k ↔ ∃ B, Walk M B k := by
  constructor
  · rintro ⟨b, r, sound⟩
    let d := deploy b (fun n => r (id n))
    refine ⟨phaseUnion id d, daily_vertex sound id 0 (.inl rfl), ?_⟩
    intro i hi
    refine phase_union_edge (clock := id) (a := fun n => (r n).program)
      sound i (.inr (by omega)) ?_ ?_
    · intro m eq
      change m = i at eq
      exact eq.symm ▸ hi
    · intro m eq
      exact congrArg Nat.succ eq
  · rintro ⟨B, v, edges⟩
    obtain ⟨r, hr⟩ := choose_rules B Nat.succ (fun i => i < k) edges
    obtain ⟨b, hb, _⟩ := implement (onNight := fun i => i < k)
      (r := r) (fun _ h => Nat.lt_trans (Nat.lt_succ_self _) h) v hr
    exact ⟨b, r, hb⟩

/-- Phase 0 is reserved for the first dispatch and its night. The
repeating phases 1 through p begin at the second dispatch. -/
def tailClock (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => n % p + 1

def tailUnion (p : Nat) (d : Dispatch M) (i : Nat) : Node M :=
  phaseUnion (tailClock p) d (i+1)

/-- Here a history must be nonempty, so no first-day ticket contributes. -/
theorem tail_union_iff {p i : Nat} {d : Dispatch M} {c : M.C} :
    tailUnion p d i c ↔ ∃ u v h, List.length h % p = i ∧ M.kind (d u (v :: h)) = c := by
  constructor
  · rintro ⟨u, h, eq, hc⟩
    cases h with
    | nil => exact False.elim (Nat.succ_ne_zero i eq.symm)
    | cons v h => exact ⟨u, v, h, Nat.succ.inj eq, hc⟩
  · rintro ⟨u, v, h, eq, hc⟩
    exact ⟨u, v :: h, congrArg Nat.succ eq, hc⟩

/-- Even an exceptional first-night program and history-dependent writes
cannot avoid a closed walk. The p vertices use only days 2,3,... in the
book's one-based numbering, up to a cyclic shift of phase names. -/
theorem tail_necessity {p : Nat} (hp : 0 < p) {a : Nat → M.P} {d : Dispatch M}
    (s : Sound M Forever (fun n => a (tailClock p n)) d) :
    Walk M (fun i => tailUnion p d (i % p)) p ∧
    tailUnion p d (p % p) = tailUnion p d (0 % p) := by
  refine ⟨⟨daily_vertex s (tailClock p) 1 (.inr trivial), ?_⟩, ?_⟩
  · intro i _
    refine phase_union_edge (clock := tailClock p) (a := a)
      s (i+1) (.inr trivial) (fun _ _ => trivial) ?_
    intro m eq
    cases m with
    | zero => exact False.elim (Nat.succ_ne_zero (i % p) eq.symm)
    | succ m =>
      have same : m % p = i % p := Nat.succ.inj eq
      change (m + 1) % p + 1 = (i + 1) % p + 1
      rw [← Nat.mod_add_mod m p 1, same, Nat.mod_add_mod]
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hp]

/-- Under the ordinary fixed-phase protocol even the first night obeys
the specified program. We use the tail union, separating day 1 entirely. -/
theorem periodic_necessity {p : Nat} (hp : 0 < p) {a : Nat → M.P} {d : Dispatch M}
    (s : Sound M Forever (fun n => a (n % p)) d) : Closed M p := by
  let ext := fun i => a (i % p)
  have same : (fun n => ext (tailClock p n)) = (fun n => a (n % p)) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change a ((n % p + 1) % p) = a ((n + 1) % p)
      rw [Nat.mod_add_mod]
  rw [← same] at s
  exact ⟨fun i => tailUnion p d (i % p), tail_necessity hp s⟩

/-- A closed walk of the specified length yields a phase-only policy
entering its very first source, with no transient prelude. -/
theorem enter_closed {p : Nat} (hp : 0 < p) {B : Nat → Node M}
    (walk : Walk M B p) (back : B p = B 0) :
    ∃ (b : M.U → M.C) (r : Nat → Rule M),
      Sound M Forever (fun n => (r (n % p)).program)
        (deploy b (fun n => r (n % p))) ∧
      ∀ u h, B (h.length % p) (M.kind (deploy b (fun n => r (n % p)) u h)) := by
  have edges : ∀ i, i < p → Edge M (B i) (B ((i+1) % p)) := by
    intro i hi
    by_cases last : i+1 = p
    · have e := walk.2 i hi
      rw [last, back] at e
      rw [last, Nat.mod_self]
      exact e
    · rw [Nat.mod_eq_of_lt (show i+1 < p by omega)]
      exact walk.2 i hi
  obtain ⟨r, hr⟩ := choose_rules B (fun i => (i+1) % p) (fun i => i < p) edges
  have step : ∀ n, Forever n → Realizes (r (n % p)) (B (n % p)) (B ((n+1) % p)) := by
    intro n _
    have s := hr _ (Nat.mod_lt n hp)
    rw [Nat.mod_add_mod] at s
    exact s
  have start : Vertex M (B (0 % p)) := by rw [Nat.mod_eq_of_lt hp]; exact walk.1
  obtain ⟨b, hb, inv⟩ := implement (B := fun i => B (i % p))
    (r := fun i => r (i % p)) (onNight := Forever) (fun _ _ => trivial) start step
  exact ⟨b, r, hb, fun u h => inv u h (.inr trivial)⟩

theorem periodic_iff_closed (M : Model) {p : Nat} (hp : 0 < p) :
    Periodic M p ↔ Closed M p := by
  constructor
  · rintro ⟨b, r, s⟩
    exact periodic_necessity (a := fun i => (r i).program) hp s
  · rintro ⟨B, walk, back⟩
    obtain ⟨b, r, s, _⟩ := enter_closed hp walk back
    exact ⟨b, r, s⟩

theorem dateless_iff_loop (M : Model) :
    Feasible M Forever (fun _ => 0) ↔ ∃ I, Edge M I I := by
  have one : Feasible M Forever (fun _ => 0) = Periodic M 1 := by
    unfold Periodic
    simp only [Nat.mod_one]
  rw [one, periodic_iff_closed M (by decide : 0 < 1)]
  constructor
  · rintro ⟨B, w, back⟩
    have e := w.2 0 (by decide)
    rw [show 0 + 1 = 1 from rfl, back] at e
    exact ⟨B 0, e⟩
  · rintro ⟨I, e⟩
    exact ⟨fun _ => I, ⟨e.1, fun _ _ => e⟩, rfl⟩

theorem periodic_free {p : Nat} (h : Periodic M p) : Free M := by
  obtain ⟨b, r, s⟩ := h
  exact ⟨b, fun n => r (n % p), s⟩

theorem free_through (h : Free M) (k : Nat) : Through M k := by
  obtain ⟨b, r, s⟩ := h
  exact ⟨b, r, s.first, fun u l _ => s.written u l trivial,
    fun u l _ => s.next u l trivial⟩


/-! The bound counts nonempty subsets. No graph finiteness or
pigeonhole principle is assumed as a hypothesis. -/

private noncomputable def mask (I : Node M) : List M.C → Nat := by
  classical
  exact List.foldr (fun c n => (if I c then 1 else 0) + 2*n) 0

private theorem mask_lt (I : Node M) (cs : List M.C) :
    mask I cs < 2 ^ cs.length := by
  classical
  induction cs with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    rw [List.length_cons, Nat.pow_succ]
    change (if I c then 1 else 0) + 2 * mask I cs < _
    split <;> omega

private theorem mask_pos (I : Node M) {cs : List M.C} {c : M.C}
    (mem : c ∈ cs) (hc : I c) : 0 < mask I cs := by
  classical
  induction cs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons d cs ih =>
    change 0 < (if I d then 1 else 0) + 2 * mask I cs
    rcases List.mem_cons.mp mem with eq | later
    · subst d
      rw [if_pos hc]
      omega
    · have := ih later
      omega

private theorem same_bit {I J : Node M} {cs : List M.C} (eq : mask I cs = mask J cs)
    (x : M.C) (mem : x ∈ cs) : I x ↔ J x := by
  classical
  induction cs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons c cs ih =>
    change (if I c then 1 else 0) + 2 * mask I cs =
      (if J c then 1 else 0) + 2 * mask J cs at eq
    have tails : mask I cs = mask J cs := by split at eq <;> split at eq <;> omega
    rcases List.mem_cons.mp mem with he | later
    · subst x
      by_cases hi : I c <;> by_cases hj : J c <;> simp [hi, hj] at eq ⊢
        <;> omega
    · exact ih tails later

/-- N+1 samples valued in 1,...,N. Drop the first sample and replace
each occurrence of the largest value by the first sample's value. -/
private theorem repeat_index (N : Nat) (f : Nat → Nat)
    (hf : ∀ i, i ≤ N → 0 < f i ∧ f i ≤ N) :
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  induction N generalizing f with
  | zero =>
    have := hf 0 (Nat.le_refl _)
    omega
  | succ N ih =>
    let g : Nat → Nat := fun i => if f (i+1) = N+1 then f 0 else f (i+1)
    by_cases dup : ∃ i, i ≤ N ∧ f (i+1) = f 0
    · obtain ⟨i, hi, eq⟩ := dup
      exact ⟨0, i+1, Nat.zero_lt_succ _, Nat.succ_le_succ hi, eq.symm⟩
    have neq : ∀ i, i ≤ N → f (i+1) ≠ f 0 :=
      fun i hi eq => dup ⟨i, hi, eq⟩
    have hg : ∀ i, i ≤ N → 0 < g i ∧ g i ≤ N := by
      intro i hi
      have h0 := hf 0 (Nat.zero_le _)
      have hs := hf (i+1) (Nat.succ_le_succ hi)
      have hne := neq i hi
      unfold g
      split <;> omega
    obtain ⟨i, j, lt, le, eq⟩ := ih g hg
    refine ⟨i+1, j+1, Nat.succ_lt_succ lt, Nat.succ_le_succ le, ?_⟩
    have hni := neq i (Nat.le_of_lt (Nat.lt_of_lt_of_le lt le))
    have hnj := neq j le
    unfold g at eq
    split at eq <;> split at eq <;> omega

/-- No distinctness assumption is needed for the estimate. For the
book's D take a duplicate-free list of all retained classes. -/
theorem repeat_vertex {cs : List M.C} (cover : ∀ c, c ∈ cs)
    {B : Nat → Node M} (vertices : ∀ i, i ≤ 2 ^ cs.length - 1 → Vertex M (B i)) :
    ∃ i j, i < j ∧ j ≤ 2 ^ cs.length - 1 ∧ B i = B j := by
  let f := fun i => mask (B i) cs
  have range : ∀ i, i ≤ 2 ^ cs.length - 1 → 0 < f i ∧ f i ≤ 2 ^ cs.length - 1 := by
    intro i hi
    obtain ⟨c, hc, _⟩ := vertices i hi M.emptyBan
    refine ⟨mask_pos _ (cover c) hc, ?_⟩
    have upper := mask_lt (B i) cs
    unfold f
    omega
  obtain ⟨i, j, lt, le, eq⟩ := repeat_index _ f range
  exact ⟨i, j, lt, le, funext fun x => propext (same_bit eq x (cover x))⟩


/-- A simple directed cycle, including the one-vertex loop. -/
def Cycle (M : Model) (p : Nat) : Prop :=
  0 < p ∧ ∃ B, Walk M B p ∧ B p = B 0 ∧
    ∀ i j, i < j → j < p → B i ≠ B j

private theorem first_repeat {B : Nat → Node M} (k : Nat)
    (rep : ∃ i j, i < j ∧ j ≤ k ∧ B i = B j) :
    ∃ i j, i < j ∧ j ≤ k ∧ B i = B j ∧
      ∀ x y, x < y → y < j → B x ≠ B y := by
  induction k with
  | zero =>
    obtain ⟨i, j, lt, le, _⟩ := rep
    omega
  | succ k ih =>
    by_cases earlier : ∃ i j, i < j ∧ j ≤ k ∧ B i = B j
    · obtain ⟨i, j, lt, le, eq, distinct⟩ := ih earlier
      exact ⟨i, j, lt, by omega, eq, distinct⟩
    · obtain ⟨i, j, lt, le, eq⟩ := rep
      exact ⟨i, j, lt, le, eq, fun x y hxy hy he =>
        earlier ⟨x, y, hxy, by omega, he⟩⟩

theorem walk_vertex {B : Nat → Node M} {k : Nat} (w : Walk M B k) (i : Nat)
    (hi : i ≤ k) : Vertex M (B i) := by
  cases i with
  | zero => exact w.1
  | succ n => exact (w.2 n hi).2.1

/-- Repetition can be trimmed to a simple cycle. In particular a long
walk certifies a period of at most 2^D-1, independent of its prefix. -/
theorem through_cycle {cs : List M.C} (cover : ∀ c, c ∈ cs)
    (h : Through M (2 ^ cs.length - 1)) :
    ∃ p, p ≤ 2 ^ cs.length - 1 ∧ Cycle M p := by
  obtain ⟨B, w⟩ := (through_iff_walk _ _).mp h
  obtain ⟨i, j, lt, le, eq, simple⟩ :=
    first_repeat _ (repeat_vertex cover (walk_vertex w))
  refine ⟨j-i, by omega, by omega, fun a => B (i+a),
    ⟨walk_vertex w i (by omega), ?_⟩, ?_, ?_⟩
  · intro a ha
    exact w.2 (i+a) (by omega)
  · change B (i + (j-i)) = B i
    rw [Nat.add_sub_of_le (Nat.le_of_lt lt)]
    exact eq.symm
  · intro x y hxy hy
    exact simple (i+x) (i+y) (by omega) (by omega)

theorem cycle_free {p : Nat} (h : Cycle M p) : Free M := by
  obtain ⟨hp, B, walk, back, _⟩ := h
  exact periodic_free ((periodic_iff_closed M hp).mpr ⟨B, walk, back⟩)

theorem free_iff_cycle {cs : List M.C} (cover : ∀ c, c ∈ cs) :
    Free M ↔ ∃ p, Cycle M p := by
  constructor
  · intro free
    obtain ⟨p, _, h⟩ := through_cycle cover (free_through free _)
    exact ⟨p, h⟩
  · rintro ⟨_, h⟩
    exact cycle_free h

/-- Exactly 2^D dispatches are tested. Their last night is NOT tested. -/
theorem finite_horizon {cs : List M.C} (cover : ∀ c, c ∈ cs) :
    Through M (2 ^ cs.length - 1) ↔ Free M := by
  constructor
  · intro h
    obtain ⟨_, _, cycle⟩ := through_cycle cover h
    exact cycle_free cycle
  · exact fun free => free_through free _


/-! Exact guaranteed lifetime in a graph without a directed cycle. -/

/-- This time the parameter counts DAYS. Any source supports zero days. -/
def Supports (M : Model) (I : Node M) : Nat → Prop
  | 0 => True
  | k+1 => ∃ B, Walk M B k ∧ B 0 = I

def Days (M : Model) : Nat → Prop
  | 0 => True
  | k+1 => Through M k

theorem days_iff_source (M : Model) (n : Nat) :
    Days M n ↔ ∃ I, Supports M I n := by
  cases n with
  | zero => exact ⟨fun _ => ⟨fun _ => False, trivial⟩, fun _ => trivial⟩
  | succ k =>
    rw [Days, through_iff_walk]
    constructor
    · rintro ⟨B, w⟩
      exact ⟨B 0, B, w, rfl⟩
    · rintro ⟨I, B, w, _⟩
      exact ⟨B, w⟩

theorem supports_one {I : Node M} : Supports M I 1 ↔ Vertex M I := by
  constructor
  · rintro ⟨B, w, rfl⟩
    exact w.1
  · intro v
    exact ⟨fun _ => I, ⟨v, fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩, rfl⟩

theorem supports_step {I : Node M} (k : Nat) :
    Supports M I (k+2) ↔ ∃ J, Edge M I J ∧ Supports M J (k+1) := by
  constructor
  · rintro ⟨B, w, rfl⟩
    have edge := w.2 0 (Nat.zero_lt_succ _)
    exact ⟨B 1, edge, fun n => B (n+1),
      ⟨edge.2.1, fun i hi => w.2 (i+1) (Nat.succ_lt_succ hi)⟩, rfl⟩
  · rintro ⟨J, e, B, w, rfl⟩
    let A : Nat → Node M
      | 0 => I
      | i+1 => B i
    refine ⟨A, ⟨e.1, ?_⟩, rfl⟩
    intro i hi
    cases i with
    | zero => exact e
    | succ i => exact w.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem supports_down {I : Node M} {n m : Nat}
    (s : Supports M I n) (le : m ≤ n) : Supports M I m := by
  cases m with
  | zero => trivial
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨B, w, eq⟩ := s
      exact ⟨B, ⟨w.1, fun i hi => w.2 i (by omega)⟩, eq⟩

private theorem reaches_max {P : Nat → Prop} (zero : P 0) (N : Nat)
    (bounded : ∀ n, P n → n ≤ N) : ∃ k, P k ∧ ∀ n, P n → n ≤ k := by
  induction N with
  | zero => exact ⟨0, zero, bounded⟩
  | succ N ih =>
    by_cases top : P (N+1)
    · exact ⟨N+1, top, bounded⟩
    · apply ih
      intro n hn
      have := bounded n hn
      have ne : n ≠ N+1 := fun h => top (h ▸ hn)
      omega

/-- Local rank, the optimal lifetime at each source, and its global
maximum. Invalid nodes have rank zero. Sinks have rank one. At each
non-sink some successor attains the maximum, and all successors rank lower. -/
structure Lifetime (M : Model) (rank : Node M → Nat) (best : Nat) : Prop where
  source : ∀ I n, Supports M I n ↔ n ≤ rank I
  zero : ∀ I, rank I = 0 ↔ ¬ Vertex M I
  sink : ∀ I, Vertex M I → (rank I = 1 ↔ ¬ ∃ J, Edge M I J)
  drops : ∀ I J, Edge M I J → rank J + 1 ≤ rank I
  attained : ∀ I, 1 < rank I → ∃ J, Edge M I J ∧ rank I = rank J + 1
  maximum : ∀ I, rank I ≤ best
  witness : ∃ I, rank I = best
  exactDays : ∀ n, Days M n ↔ n ≤ best

private theorem local_ranks {cs : List M.C} (cover : ∀ c, c ∈ cs)
    (no : ¬ Free M) :
    ∃ rank : Node M → Nat, ∀ I n, Supports M I n ↔ n ≤ rank I := by
  have get : ∀ I, ∃ k, ∀ n, Supports M I n ↔ n ≤ k := by
    intro I
    have bound : ∀ n, Supports M I n → n ≤ 2 ^ cs.length - 1 := by
      intro n hn
      apply Classical.byContradiction
      intro h
      have short : Supports M I ((2 ^ cs.length - 1)+1) := supports_down hn (by omega)
      exact no ((finite_horizon cover).mp ((days_iff_source M _).mpr ⟨I, short⟩))
    obtain ⟨k, hk, hi⟩ := reaches_max (P := Supports M I) trivial _ bound
    exact ⟨k, fun n => ⟨hi n, supports_down hk⟩⟩
  exact Classical.skolem.mp get


theorem acyclic_lifetime {cs : List M.C} (cover : ∀ c, c ∈ cs)
    (acyclic : ¬ ∃ p, Cycle M p) :
    ∃ rank best, Lifetime M rank best ∧ best ≤ 2 ^ cs.length - 1 := by
  have no : ¬ Free M := fun h => acyclic ((free_iff_cycle cover).mp h)
  obtain ⟨rank, source⟩ := local_ranks cover no
  have positive : ∀ I, Vertex M I ↔ 1 ≤ rank I :=
    fun I => supports_one.symm.trans (source I 1)
  have zero : ∀ I, rank I = 0 ↔ ¬ Vertex M I := by
    intro I
    rw [positive]
    omega
  have drops : ∀ I J, Edge M I J → rank J + 1 ≤ rank I := by
    intro I J e
    have pos := (positive J).mp e.2.1
    have s := (source J (rank J - 1 + 1)).mpr (by omega)
    have t : Supports M I (rank J - 1 + 2) :=
      (supports_step _).mpr ⟨J, e, s⟩
    have := (source I _).mp t
    omega
  have attained : ∀ I, 1 < rank I → ∃ J, Edge M I J ∧ rank I = rank J + 1 := by
    intro I hi
    have s := (source I (rank I - 2 + 2)).mpr (by omega)
    obtain ⟨J, e, t⟩ := (supports_step _).mp s
    have low := (source J _).mp t
    have high := drops I J e
    exact ⟨J, e, by omega⟩
  have sink : ∀ I, Vertex M I → (rank I = 1 ↔ ¬ ∃ J, Edge M I J) := by
    intro I v
    constructor
    · rintro h ⟨J, e⟩
      have := (positive J).mp e.2.1
      have := drops I J e
      omega
    · intro terminal
      have pos := (positive I).mp v
      have small : ¬ 1 < rank I := by
        intro lt
        obtain ⟨J, e, _⟩ := attained I lt
        exact terminal ⟨J, e⟩
      omega
  have bound : ∀ n, Days M n → n ≤ 2 ^ cs.length - 1 := by
    intro n hn
    obtain ⟨I, hs⟩ := (days_iff_source M n).mp hn
    apply Classical.byContradiction
    intro h
    have short : Supports M I ((2 ^ cs.length - 1)+1) := supports_down hs (by omega)
    exact no ((finite_horizon cover).mp
      ((days_iff_source M _).mpr ⟨I, short⟩))
  obtain ⟨best, has, max⟩ := reaches_max (P := Days M) trivial _ bound
  have upper : ∀ I, rank I ≤ best := fun I =>
    max _ ((days_iff_source M _).mpr ⟨I, (source I _).mpr (Nat.le_refl _)⟩)
  obtain ⟨I, hs⟩ := (days_iff_source M best).mp has
  have att : rank I = best := Nat.le_antisymm (upper I) ((source I _).mp hs)
  exact ⟨rank, best, ⟨source, zero, sink, drops, attained, upper, ⟨I, att⟩,
    fun n => ⟨max n, fun le =>
      (days_iff_source M _).mpr ⟨I, supports_down hs le⟩⟩⟩, bound best has⟩

theorem no_vertices_iff_zero {rank : Node M → Nat} {best : Nat}
    (l : Lifetime M rank best) :
    (¬ ∃ I, Vertex M I) ↔ best = 0 := by
  constructor
  · intro h
    obtain ⟨I, eq⟩ := l.witness
    exact eq.symm.trans ((l.zero I).mpr (fun v => h ⟨I, v⟩))
  · rintro hb ⟨I, v⟩
    have := l.maximum I
    exact (l.zero I).mp (by omega) v


/-- In arbitrary-date mode, even the permissive all-history semantics can
be normalized to an implementable rule on each date. This applies to both
the finite and infinite horizon. -/
theorem normalize_dates {onNight : Nat → Prop}
    (down : ∀ n, onNight (n+1) → onNight n) :
    (∃ a d, Sound M onNight a d) ↔ Feasible M onNight id := by
  constructor
  · rintro ⟨a, d, s⟩
    let B := phaseUnion id d
    have edges : ∀ n, onNight n → Edge M (B n) (B (n+1)) := by
      intro n hn
      have prior : n = 0 ∨ onNight (n-1) := by
        cases n with
        | zero => exact .inl rfl
        | succ n => exact .inr (down n hn)
      refine phase_union_edge (clock := id) (a := a) s n prior ?_ ?_
      · intro m eq
        change m = n at eq
        exact eq.symm ▸ hn
      · intro m eq
        exact congrArg Nat.succ eq
    obtain ⟨r, hr⟩ := choose_rules B Nat.succ onNight edges
    obtain ⟨b, hb, _⟩ := implement (B := B) (r := r) down
      (daily_vertex s id 0 (.inl rfl)) hr
    exact ⟨b, r, hb⟩
  · rintro ⟨b, r, s⟩
    exact ⟨_, _, s⟩

theorem normalize_periodic (M : Model) {p : Nat} (hp : 0 < p) :
    (∃ (a : Nat → M.P) (d : Dispatch M), Sound M Forever (fun n => a (n % p)) d)
      ↔ Periodic M p := by
  constructor
  · rintro ⟨a, d, s⟩
    exact (periodic_iff_closed M hp).mpr (periodic_necessity hp s)
  · rintro ⟨b, r, s⟩
    exact ⟨fun i => (r i).program, _, s⟩


/-! Boolean powers on a supplied vertex list. The edge checker and
completeness of this enumeration are explicit premises. No equality
test for predicates is needed, because only positive powers are used. -/

/-- Entry (I,J) of the (k+1)-st Boolean power of the adjacency matrix. -/
def positivePower (nodes : List (Node M)) (adj : Node M → Node M → Bool) :
    Nat → Node M → Node M → Bool
  | 0, I, J => adj I J
  | k+1, I, J => nodes.any (fun K => adj I K && positivePower nodes adj k K J)

theorem power_entry {nodes : List (Node M)} {adj : Node M → Node M → Bool}
    (complete : ∀ I, Vertex M I → I ∈ nodes)
    (exactEdge : ∀ I J, adj I J = true ↔ Edge M I J)
    (k : Nat) (I J : Node M) :
    positivePower nodes adj k I J = true ↔
      ∃ B, Walk M B (k+1) ∧ B 0 = I ∧ B (k+1) = J := by
  induction k generalizing I with
  | zero =>
    rw [positivePower, exactEdge]
    constructor
    · intro e
      let B : Nat → Node M
        | 0 => I
        | _+1 => J
      refine ⟨B, ⟨e.1, ?_⟩, rfl, rfl⟩
      intro n hn
      have h : n = 0 := by omega
      subst n
      exact e
    · rintro ⟨B, w, rfl, rfl⟩
      exact w.2 0 (Nat.zero_lt_succ _)
  | succ k ih =>
    rw [positivePower, List.any_eq_true]
    constructor
    · rintro ⟨K, _, and⟩
      rw [Bool.and_eq_true, exactEdge, ih] at and
      obtain ⟨e, B, w, rfl, rfl⟩ := and
      let A : Nat → Node M
        | 0 => I
        | i+1 => B i
      refine ⟨A, ⟨e.1, ?_⟩, rfl, rfl⟩
      intro i hi
      cases i with
      | zero => exact e
      | succ i => exact w.2 i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨B, w, rfl, rfl⟩
      have e := w.2 0 (Nat.zero_lt_succ _)
      refine ⟨B 1, complete _ e.2.1, ?_⟩
      rw [Bool.and_eq_true, exactEdge, ih]
      exact ⟨e, fun n => B (n+1), ⟨e.2.1,
        fun i hi => w.2 (i+1) (Nat.succ_lt_succ hi)⟩, rfl, rfl⟩

theorem diagonal_iff_periodic {nodes : List (Node M)} {adj : Node M → Node M → Bool}
    (complete : ∀ I, Vertex M I → I ∈ nodes)
    (exactEdge : ∀ I J, adj I J = true ↔ Edge M I J) (k : Nat) :
    nodes.any (fun I => positivePower nodes adj k I I) = true ↔ Periodic M (k+1) := by
  rw [List.any_eq_true, periodic_iff_closed M (Nat.zero_lt_succ k)]
  constructor
  · rintro ⟨I, _, hit⟩
    obtain ⟨B, w, eq, back⟩ := (power_entry complete exactEdge k I I).mp hit
    exact ⟨B, w, back.trans eq.symm⟩
  · rintro ⟨B, w, back⟩
    exact ⟨B 0, complete _ w.1, (power_entry complete exactEdge _ _ _).mpr
      ⟨B, w, rfl, back⟩⟩


/-- Rotation is legitimate at every chosen position, including in a
closed walk with repeated vertices. There is no requirement to first
reach the chosen position from a separate distinguished source. -/
theorem enter_at {p j : Nat} {B : Nat → Node M} (hj : j < p)
    (walk : Walk M B p) (back : B p = B 0) :
    ∃ (b : M.U → M.C) (r : Nat → Rule M),
      Sound M Forever (fun n => (r (n % p)).program)
        (deploy b (fun n => r (n % p))) ∧
      (∀ u, B j (M.kind (deploy b (fun n => r (n % p)) u []))) ∧
      ∀ u h, B ((j+h.length) % p) (M.kind (deploy b (fun n => r (n % p)) u h)) := by
  have hp : 0 < p := by omega
  let A := fun n => B ((j+n) % p)
  have start : A 0 = B j := by
    unfold A
    rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
  have endEq : A p = A 0 := by
    unfold A
    rw [Nat.add_mod_right, Nat.add_zero]
  have rotated : Walk M A p := by
    refine ⟨start.symm ▸ walk_vertex walk j (Nat.le_of_lt hj), ?_⟩
    intro n _
    have h := Nat.mod_lt (j+n) hp
    have edge := walk.2 _ h
    unfold A
    rw [← Nat.add_assoc, ← Nat.mod_add_mod (j+n) p 1]
    by_cases last : (j+n) % p + 1 = p
    · rw [last, back] at edge
      rw [last, Nat.mod_self]
      exact edge
    · rw [Nat.mod_eq_of_lt (show (j+n) % p + 1 < p by omega)]
      exact edge
  obtain ⟨b, r, s, inv⟩ := enter_closed hp rotated endEq
  refine ⟨b, r, s, ?_, ?_⟩
  · intro u
    have h := inv u []
    rw [List.length_nil, Nat.mod_eq_of_lt hp, start] at h
    exact h
  · intro u h
    have fact := inv u h
    unfold A at fact
    rw [Nat.add_mod_mod] at fact
    exact fact


end RAMCalendar

#print axioms RAMCalendar.phase_union_edge
#print axioms RAMCalendar.edge_iff_rule
#print axioms RAMCalendar.direct_entry
#print axioms RAMCalendar.implement
#print axioms RAMCalendar.through_iff_walk
#print axioms RAMCalendar.tail_union_iff
#print axioms RAMCalendar.tail_necessity
#print axioms RAMCalendar.periodic_necessity
#print axioms RAMCalendar.enter_closed
#print axioms RAMCalendar.periodic_iff_closed
#print axioms RAMCalendar.dateless_iff_loop
#print axioms RAMCalendar.periodic_free
#print axioms RAMCalendar.free_through
#print axioms RAMCalendar.repeat_vertex
#print axioms RAMCalendar.walk_vertex
#print axioms RAMCalendar.through_cycle
#print axioms RAMCalendar.cycle_free
#print axioms RAMCalendar.free_iff_cycle
#print axioms RAMCalendar.finite_horizon
#print axioms RAMCalendar.days_iff_source
#print axioms RAMCalendar.supports_one
#print axioms RAMCalendar.supports_step
#print axioms RAMCalendar.acyclic_lifetime
#print axioms RAMCalendar.no_vertices_iff_zero
#print axioms RAMCalendar.normalize_dates
#print axioms RAMCalendar.normalize_periodic
#print axioms RAMCalendar.power_entry
#print axioms RAMCalendar.diagonal_iff_periodic
#print axioms RAMCalendar.enter_at

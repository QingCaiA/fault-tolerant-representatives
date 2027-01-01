import Std

/-!
E.3. Binary probes with a common-answer stopping rule.

X is the set of possible hidden inputs, Q the set of names one may
probe, and A the type of answers. Every probe uses the actual bit
of the same hidden input. At a leaf a single answer has to work for
all still possible inputs. Empty initial groups need no program.

The logical predicate applies to arbitrary types. For finite input lists
with Boolean acceptance and complete lists of questions and answers,
the executable test below implements it. No runtime bound is asserted.
-/
namespace RAMProbe

variable {X Q A I : Type}

inductive Tree (Q A : Type) where
  | leaf (answer : A)
  | ask (name : Q) (no yes : Tree Q A)

def depth : Tree Q A → Nat
  | .leaf _ => 0
  | .ask _ no yes => max (depth no) (depth yes) + 1

def run (bit : X → Q → Bool) (x : X) : Tree Q A → A
  | .leaf a => a
  | .ask q no yes => if bit x q then run bit x yes else run bit x no

def Live (G : X → Prop) : Prop := ∃ x, G x

def side (bit : X → Q → Bool) (G : X → Prop) (q : Q) (b : Bool) : X → Prop :=
  fun x => G x ∧ bit x q = b

def Proper (bit : X → Q → Bool) (G : X → Prop) : Tree Q A → Prop
  | .leaf _ => True
  | .ask q no yes =>
    Live (side bit G q false) ∧ Live (side bit G q true) ∧
      Proper bit (side bit G q false) no ∧ Proper bit (side bit G q true) yes

/-- Remove constant probes recursively, preserving each individual answer. -/
theorem prune (bit : X → Q → Bool) (G : X → Prop) (t : Tree Q A) :
    ∃ u : Tree Q A, Proper bit G u ∧ depth u ≤ depth t ∧
      ∀ x, G x → run bit x u = run bit x t := by
  induction t generalizing G with
  | leaf a => exact ⟨.leaf a, True.intro, Nat.le_refl _, fun _ _ => rfl⟩
  | ask q no yes ih₀ ih₁ =>
    by_cases h₀ : Live (side bit G q false)
    · by_cases h₁ : Live (side bit G q true)
      · obtain ⟨u, hu, du, eu⟩ := ih₀ (side bit G q false)
        obtain ⟨v, hv, dv, ev⟩ := ih₁ (side bit G q true)
        refine ⟨.ask q u v, ⟨h₀, h₁, hu, hv⟩, ?_, ?_⟩
        · simp only [depth]; omega
        · intro x hx
          cases b : bit x q with
          | false => simpa [run, b] using eu x ⟨hx, b⟩
          | true => simpa [run, b] using ev x ⟨hx, b⟩
      · obtain ⟨u, hu, du, eu⟩ := ih₀ G
        refine ⟨u, hu, by simp only [depth]; omega, ?_⟩
        intro x hx
        have b : bit x q ≠ true := fun h => h₁ ⟨x, hx, h⟩
        simpa [run, b] using eu x hx
    · obtain ⟨v, hv, dv, ev⟩ := ih₁ G
      refine ⟨v, hv, by simp only [depth]; omega, ?_⟩
      intro x hx
      have b : bit x q = true := by
        cases h : bit x q with
        | true => rfl
        | false => exact False.elim (h₀ ⟨x, hx, h⟩)
      simpa [run, b] using ev x hx

def Common (G : X → Prop) (ok : X → A → Prop) : Prop :=
  ∃ a, ∀ x, G x → ok x a

/-- Stop at any depth if one answer works. Otherwise both children of the
chosen true-bit question must be nonempty and pass the smaller budget. -/
def Search (bit : X → Q → Bool) (ok : X → A → Prop) : Nat → (X → Prop) → Prop
  | 0, G => Common G ok
  | n + 1, G => Common G ok ∨ ∃ q,
      Live (side bit G q false) ∧ Live (side bit G q true) ∧
      Search bit ok n (side bit G q false) ∧ Search bit ok n (side bit G q true)

def Works (bit : X → Q → Bool) (ok : X → A → Prop)
    (n : Nat) (G : X → Prop) (t : Tree Q A) : Prop :=
  depth t ≤ n ∧ ∀ x, G x → ok x (run bit x t)

variable {bit : X → Q → Bool} {ok : X → A → Prop} {n : Nat} {G : X → Prop}

/-- Every successful recursive test produces a tree with no constant probe. -/
theorem construct (h : Search bit ok n G) :
    ∃ t, Proper bit G t ∧ Works bit ok n G t := by
  induction n generalizing G with
  | zero =>
    obtain ⟨a, good⟩ := h
    exact ⟨.leaf a, True.intro, Nat.zero_le _, good⟩
  | succ n ih =>
    rcases h with ⟨a, good⟩ | ⟨q, h₀, h₁, left, right⟩
    · exact ⟨.leaf a, True.intro, Nat.zero_le _, good⟩
    obtain ⟨u, hu, du, eu⟩ := ih left
    obtain ⟨v, hv, dv, ev⟩ := ih right
    refine ⟨.ask q u v, ⟨h₀, h₁, hu, hv⟩, Nat.succ_le_succ (Nat.max_le.mpr ⟨du, dv⟩), ?_⟩
    intro x hx
    cases b : bit x q with
    | false => simpa [run, b] using eu x ⟨hx, b⟩
    | true => simpa [run, b] using ev x ⟨hx, b⟩

private theorem complete {t : Tree Q A} (proper : Proper bit G t)
    (works : Works bit ok n G t) : Search bit ok n G := by
  obtain ⟨budget, serve⟩ := works
  induction t generalizing G n with
  | leaf a =>
    cases n with
    | zero => exact ⟨a, serve⟩
    | succ n => exact Or.inl ⟨a, serve⟩
  | ask q no yes ih₀ ih₁ =>
    simp only [depth] at budget
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨h₀, h₁, p₀, p₁⟩ := proper
      refine Or.inr ⟨q, h₀, h₁, ih₀ p₀ (by omega) ?_, ih₁ p₁ (by omega) ?_⟩
      · rintro x ⟨hx, b⟩
        simpa [run, b] using serve x hx
      · rintro x ⟨hx, b⟩
        simpa [run, b] using serve x hx

/-- The right-hand side permits arbitrary adaptive trees of depth at most n. -/
theorem searchIff : Search bit ok n G ↔ ∃ t, Works bit ok n G t := by
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := construct h
    exact ⟨t, ht⟩
  · rintro ⟨t, ht, good⟩
    obtain ⟨u, hu, du, eq⟩ := prune bit G t
    refine complete hu ⟨Nat.le_trans du ht, ?_⟩
    intro x hx
    rw [eq x hx]
    exact good x hx


/-- A single family of programs indexed only by public information.
There is no entry to synthesize for an empty group. -/
def Programs (bits : X → Q → Bool) (groups : I → X → Prop)
    (accept : I → X → A → Prop) (budget : Nat) : Prop :=
  ∃ code : {i // Live (groups i)} → Tree Q A,
    ∀ i, Works bits (accept i.val) budget (groups i.val) (code i)

theorem programsIff {groups : I → X → Prop} {accept : I → X → A → Prop} :
    Programs bit groups accept n ↔
      ∀ i, Live (groups i) → Search bit (accept i) n (groups i) := by
  constructor
  · rintro ⟨code, good⟩ i hi
    exact searchIff.mpr ⟨code ⟨i, hi⟩, good ⟨i, hi⟩⟩
  · intro h
    exact Classical.axiomOfChoice (fun i : {j // Live (groups j)} =>
      searchIff.mp (h i.val i.property))

variable {R W K U : Type}

/-- The relation write allows multiple permitted keys for a raw row.
The archive test includes every such pair, even for non-dispatched rows. -/
def cell (raw : R → Prop) (write : R → K → Prop) (k : K) (x : R) : Prop :=
  raw x ∧ write x k

def Archive (raw : R → Prop) (write : R → K → Prop) (bitmap : R → W)
    (bits : W → Q → Bool) (s : Nat) : Prop :=
  Programs (fun x => bits (bitmap x)) (cell raw write) (fun _ x y => y = x) s

theorem archiveIff (raw : R → Prop) (write : R → K → Prop) (bitmap : R → W)
    (bits : W → Q → Bool) (s : Nat) :
    Archive raw write bitmap bits s ↔
      ∀ k, Live (cell raw write k) →
        Search (fun x => bits (bitmap x)) (fun x y => y = x) s (cell raw write k) :=
  programsIff

/-- On a nonempty archive group, the common-answer test is exactly
the singleton test, even without decidable equality on the row type. -/
theorem archiveStop (h : Live G) :
    Common G (fun x y => y = x) ↔ ∀ x y, G x → G y → x = y := by
  constructor
  · rintro ⟨a, good⟩ x y hx hy
    exact (good x hx).symm.trans (good y hy)
  · intro unique
    obtain ⟨a, ha⟩ := h
    exact ⟨a, fun x hx => unique a x ha hx⟩

/-- Only the designated source rows enter morning groups. The permitted
writing relation is the same one used in the archive. The second component
of the public index is today's ban; it is not supplied to the archive. -/
def morningGroup (raw source : R → Prop) (write : R → K → Prop)
    (bitmap : R → W) (i : K × U) (w : W) : Prop :=
  ∃ x, cell raw write i.1 x ∧ source x ∧ bitmap x = w

def answer (target : W → Prop) (avoids : W → U → Prop)
    (follows : W → W → Prop) (i : K × U) (w v : W) : Prop :=
  target v ∧ avoids v i.2 ∧ follows w v

def Morning (raw source : R → Prop) (write : R → K → Prop) (bitmap : R → W)
    (bits : W → Q → Bool) (target : W → Prop) (avoids : W → U → Prop)
    (follows : W → W → Prop) (f : Nat) : Prop :=
  Programs bits (morningGroup raw source write bitmap) (answer target avoids follows) f

/-- Both readers can be built simultaneously with the specified write
relation iff the two recursive tests succeed on their own live groups. -/
theorem bothIff (raw source : R → Prop) (write : R → K → Prop) (bitmap : R → W)
    (bits : W → Q → Bool) (target : W → Prop) (avoids : W → U → Prop)
    (follows : W → W → Prop) (s f : Nat) :
    Archive raw write bitmap bits s ∧
      Morning raw source write bitmap bits target avoids follows f ↔
    (∀ k, Live (cell raw write k) →
      Search (fun x => bits (bitmap x)) (fun x y => y = x) s (cell raw write k)) ∧
    (∀ i : K × U, Live (morningGroup raw source write bitmap i) →
      Search bits (answer target avoids follows i) f (morningGroup raw source write bitmap i)) :=
  and_congr (archiveIff _ _ _ _ _) programsIff

variable {raw : R → Prop} {write : R → K → Prop} {bitmap : R → W}
  {bits : W → Q → Bool} {s : Nat} {k : K} {x y : R}

private theorem sameAnswers (t : Tree Q A) {x₁ x₂ : X}
    (eq : ∀ q, bit x₁ q = bit x₂ q) : run bit x₁ t = run bit x₂ t := by
  induction t with
  | leaf a => rfl
  | ask q no yes hn hy => simp only [run, eq q, hn, hy]

/-- Same key and identical true bits force identical raw IDs, at any depth. -/
theorem Archive.unique (h : Archive raw write bitmap bits s)
    (hx : cell raw write k x) (hy : cell raw write k y)
    (eq : ∀ q, bits (bitmap x) q = bits (bitmap y) q) : x = y := by
  obtain ⟨code, good⟩ := h
  let i : {j // Live (cell raw write j)} := ⟨k, x, hx⟩
  exact ((good i).2 x hx).symm.trans
    ((sameAnswers (bit := fun z => bits (bitmap z)) (x₁ := x) (x₂ := y) (code i) eq).trans
      ((good i).2 y hy))


private theorem splitLength (rows : List R) (p : R → Bool) :
    (rows.filter (fun x => !(p x))).length + (rows.filter p).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem treeCount (tests : R → Q → Bool) (t : Tree Q R) (rows : List R)
    (nodup : rows.Nodup) (good : ∀ r ∈ rows, run tests r t = r) :
    rows.length ≤ 2 ^ depth t := by
  induction t generalizing rows with
  | leaf a =>
    cases rows with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp [depth]
      | cons y ys =>
        have hx : a = x := good x (by simp)
        have hy : a = y := good y (by simp)
        exact False.elim ((List.nodup_cons.mp nodup).1 (by simp [← hx, ← hy]))
  | ask q no yes ih₀ ih₁ =>
    let p := fun r => tests r q
    have left := ih₀ (rows.filter fun r => !(p r)) (nodup.sublist List.filter_sublist)
      (by
        intro r hr
        obtain ⟨mem, b⟩ := List.mem_filter.mp hr
        have eq : tests r q = false := by simpa [p] using b
        simpa [run, eq] using good r mem)
    have right := ih₁ (rows.filter p) (nodup.sublist List.filter_sublist)
      (by
        intro r hr
        obtain ⟨mem, b⟩ := List.mem_filter.mp hr
        have eq : tests r q = true := b
        simpa [run, eq] using good r mem)
    have l := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_max_left (depth no) (depth yes))
    have r := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_max_right (depth no) (depth yes))
    have len := splitLength rows p
    rw [depth, Nat.pow_succ]
    omega

/-- Any list of different raw IDs that may write one fixed key has length
at most 2^s. This counts the original menu, not only the deployed rows. -/
theorem Archive.capacity (h : Archive raw write bitmap bits s)
    (rows : List R) (nodup : rows.Nodup) (same : ∀ x ∈ rows, cell raw write k x) :
    rows.length ≤ 2 ^ s := by
  by_cases empty : rows = []
  · simp [empty]
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil rows empty
  obtain ⟨code, good⟩ := h
  let i : {j // Live (cell raw write j)} := ⟨k, z, same z hz⟩
  have count := treeCount (fun r => bits (bitmap r)) (code i) rows nodup
    (fun r hr => (good i).2 r (same r hr))
  exact Nat.le_trans count (Nat.pow_le_pow_right (by decide : 2 > 0) (good i).1)

section Finite

private def trimGroup (test : X → Q → Bool) (xs : List X) (q : Q) (b : Bool) :=
  xs.filter fun x => decide (test x q = b)

private def stop (accept : X → A → Bool) (answers : List A) (xs : List X) :=
  answers.any fun a => xs.all fun x => accept x a

/-- Executable test for an active group. As in Programs, callers skip
empty initial groups. Both recursive calls are on nonempty groups. -/
def checkGroup (test : X → Q → Bool) (accept : X → A → Bool)
    (names : List Q) (answers : List A) : Nat → List X → Bool
  | 0, xs => stop accept answers xs
  | n + 1, xs => stop accept answers xs || names.any fun q =>
    let no := trimGroup test xs q false
    let yes := trimGroup test xs q true
    (no.any fun _ => true) && ((yes.any fun _ => true) &&
      (checkGroup test accept names answers n no &&
       checkGroup test accept names answers n yes))

private theorem stopIff (accept : X → A → Bool) {answers : List A}
    (allA : ∀ a, a ∈ answers) (xs : List X) :
    stop accept answers xs = true ↔
      Common (fun x => x ∈ xs) (fun x a => accept x a = true) := by
  simp only [stop, List.any_eq_true, List.all_eq_true, allA, true_and, Common]

private theorem branch (test : X → Q → Bool) (xs : List X) (q : Q) (b : Bool) :
    (fun x => x ∈ trimGroup test xs q b) = side test (fun x => x ∈ xs) q b := by
  funext x
  simp [trimGroup, side]

private theorem checkSearch (test : X → Q → Bool) (accept : X → A → Bool)
    {names : List Q} {answers : List A} (allQ : ∀ q, q ∈ names)
    (allA : ∀ a, a ∈ answers) (budget : Nat) (xs : List X) :
    checkGroup test accept names answers budget xs = true ↔
      Search test (fun x a => accept x a = true) budget (fun x => x ∈ xs) := by
  induction budget generalizing xs with
  | zero => exact stopIff accept allA xs
  | succ n ih =>
    simp only [checkGroup, Bool.or_eq_true, stopIff accept allA, List.any_eq_true,
      allQ, true_and, Bool.and_eq_true, ih, Search]
    simp only [Live, and_true, branch]

/-- Equivalence to actual bounded trees, with no proper-split restriction
on the tree supplied by the right-hand side. -/
theorem checkGroupIff (test : X → Q → Bool) (accept : X → A → Bool)
    {names : List Q} {answers : List A} (allQ : ∀ q, q ∈ names)
    (allA : ∀ a, a ∈ answers) (budget : Nat) (xs : List X) :
    checkGroup test accept names answers budget xs = true ↔
      ∃ t, Works test (fun x a => accept x a = true) budget (fun x => x ∈ xs) t :=
  (checkSearch test accept allQ allA budget xs).trans searchIff

end Finite

end RAMProbe

#print axioms RAMProbe.prune
#print axioms RAMProbe.construct
#print axioms RAMProbe.searchIff
#print axioms RAMProbe.programsIff
#print axioms RAMProbe.archiveIff
#print axioms RAMProbe.archiveStop
#print axioms RAMProbe.bothIff
#print axioms RAMProbe.Archive.unique
#print axioms RAMProbe.Archive.capacity
#print axioms RAMProbe.checkGroupIff

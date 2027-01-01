import Link

/-!
E.2.  A Boolean test for any proposed pair of station tables, one private
letter per original ID, and a list of retained source representatives.
The existential equivalence below also covers services which previously
permitted multiple private letters per ID. The bounded trees themselves
are searched, not supplied as witnesses to the test.
-/
namespace RAMTest
open RAMLink RAMService RAMCalendar RAMProbe
variable {S : Setup}

structure Catalogue (S : Setup) where
  names : List S.Name
  classes : List (Kind S)
  bans : List (Ban S)
  keys : List (Key S)
  allNames : ∀ z, z ∈ names
  allClasses : ∀ c, c ∈ classes
  allBans : ∀ u, u ∈ bans
  allKeys : ∀ k, k ∈ keys

structure Layout (S : Setup) where
  left : S.Left → Fin S.l₁
  right : S.Right → Fin S.l₂
  write : S.Row → Fin S.k
  sources : List S.Row

def key (l : Layout S) (x : S.Row) : Key S :=
  (l.write x, l.left (S.left x), l.right (S.right x))

abbrev Mask (S : Setup) := Kind S → Bool
def node (I : Mask S) : Kind S → Prop := fun c => I c = true

def clear (c : Kind S) : Ban S → Bool
  | none => true
  | some z => !(c.val z)

theorem clearIff (c : Kind S) (u : Ban S) : clear c u = true ↔ avoids S c u := by
  cases u <;> simp [clear,avoids]

variable (D : Catalogue S)

private theorem allList {A : Type} (xs : List A) (full : ∀ x, x ∈ xs) (p : A → Bool) :
    xs.all p = true ↔ ∀ x, p x = true := by
  rw [List.all_eq_true]
  exact ⟨fun h x => h x (full x), fun h x _ => h x⟩

def vertex (I : Mask S) : Bool :=
  D.bans.all fun u => D.classes.any fun c => I c && clear c u

theorem vertexIff (I : Mask S) : vertex D I = true ↔ Vertex (model S) (node I) := by
  unfold vertex
  rw [allList _ D.allBans]
  simp only [List.any_eq_true, Bool.and_eq_true, clearIff]
  exact ⟨fun h u => by obtain ⟨c, _, H⟩ := h u; exact ⟨c,H⟩,
    fun h u => by obtain ⟨c,H⟩ := h u; exact ⟨c,D.allClasses c,H⟩⟩

def legal (J : Mask S) (u : Ban S) (x : S.Row) (c : Kind S) : Bool :=
  (clear c u && D.names.all (fun z => !(S.bit x z) || !(c.val z))) && J c

theorem legalIff (J : Mask S) (u : Ban S) (x : S.Row) (c : Kind S) :
    legal D J u x c = true ↔
      avoids S c u ∧ (∀ z, S.bit x z = true → c.val z = false) ∧ node J c := by
  unfold legal
  rw [Bool.and_eq_true, Bool.and_eq_true, clearIff, allList _ D.allNames, and_assoc]
  have law : ∀ a b : Bool, (!a || !b) = true ↔ (a = true → b = false) := by
    intro a b
    cases a <;> cases b <;> decide
  simp only [law, node]

def covers (I : Mask S) (l : Layout S) : Bool :=
  D.classes.all fun c => !(I c) || l.sources.any fun x =>
    D.names.all fun z => S.bit x z == c.val z

theorem coversIff (I : Mask S) (l : Layout S) :
    covers D I l = true ↔ ∀ c, node I c → c.val ∈ l.sources.map S.bit := by
  unfold covers
  rw [allList _ D.allClasses]
  have hit : ∀ (c : Kind S) (x : S.Row),
      (D.names.all fun z => S.bit x z == c.val z) = true ↔ S.bit x = c.val := by
    intro c x
    rw [allList _ D.allNames, funext_iff]
    simp
  simp only [Bool.or_eq_true, Bool.not_eq_true, List.any_eq_true, hit, List.mem_map, node]
  apply forall_congr'
  intro c
  cases I c <;> simp

def groupRows (xs : List S.Row) (l : Layout S) (k : Key S) : List S.Row :=
  xs.filter fun x => decide (key l x = k)

variable [DecidableEq S.Row] (M : Menu S)

def slow (l : Layout S) (k : Key S) : Bool :=
  checkGroup S.bit (fun x y => decide (y = x)) D.names M.raw S.s (groupRows M.raw l k)

def fast (J : Mask S) (l : Layout S) (k : Key S) (u : Ban S) : Bool :=
  checkGroup S.bit (legal D J u) D.names D.classes S.f (groupRows l.sources l k)

theorem slowIff (l : Layout S) (k : Key S) :
    slow D M l k = true ↔
      ∃ r : Reader S S.Row S.s, ∀ x, key l x = k → run S.bit x r.val = x := by
  unfold slow
  rw [checkGroupIff _ _ D.allNames M.all]
  simp only [Works, groupRows, List.mem_filter, M.all, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨t, depth, ok⟩ => ⟨⟨t, depth⟩, ok⟩,
    fun ⟨r, ok⟩ => ⟨r.val, r.property, ok⟩⟩

omit [DecidableEq S.Row] in
theorem fastIff (J : Mask S) (l : Layout S) (k : Key S) (u : Ban S) :
    fast D J l k u = true ↔
      ∃ r : Reader S (Kind S) S.f, ∀ x, x ∈ l.sources → key l x = k →
        legal D J u x (run S.bit x r.val) = true := by
  unfold fast
  rw [checkGroupIff _ _ D.allNames D.allClasses]
  simp only [Works, groupRows, List.mem_filter, decide_eq_true_eq, and_imp]
  exact ⟨fun ⟨t, depth, ok⟩ => ⟨⟨t, depth⟩, ok⟩,
    fun ⟨r, ok⟩ => ⟨r.val, r.property, ok⟩⟩

/-- A successful layout needs only to cover the desired classes.
Duplicate or superfluous representatives are allowed, but all of them
must pass the morning tests. A valid edge supplies a duplicate-free list. -/
def check (I J : Mask S) (l : Layout S) : Bool :=
  vertex D I && (vertex D J && ((l.sources.all fun x => decide (x ∈ M.old)) &&
    (covers D I l && D.keys.all fun k =>
      slow D M l k && D.bans.all (fast D J l k))))

private theorem unpack (I J : Mask S) (l : Layout S) :
    check D M I J l = true ↔
      Vertex (model S) (node I) ∧ Vertex (model S) (node J) ∧
      (∀ x ∈ l.sources, x ∈ M.old) ∧ (∀ c, node I c → c.val ∈ l.sources.map S.bit) ∧
      ∀ k, slow D M l k = true ∧ ∀ u, fast D J l k u = true := by
  unfold check
  simp only [Bool.and_eq_true, vertexIff, coversIff, allList _ D.allKeys,
    allList _ D.allBans, List.all_eq_true, decide_eq_true_eq]

theorem sound {I J : Mask S} {l : Layout S} (ok : check D M I J l = true) :
    Edge (model S) (node I) (node J) := by
  obtain ⟨vi, vj, sub, full, works⟩ := (unpack D M _ _ _).mp ok
  obtain ⟨ar, ha⟩ := Classical.axiomOfChoice
    (fun k => (slowIff D M l k).mp (works k).1)
  obtain ⟨fr, hf⟩ := Classical.axiomOfChoice (fun k => Classical.axiomOfChoice
    (fun u => (fastIff D J l k u).mp ((works k).2 u)))
  let p : Program S := ⟨l.left, l.right, fun x z => z = l.write x, ar, fr⟩
  apply (edgeSpecification S _ _).mpr
  refine ⟨vi, vj, p, ⟨fun x => ⟨l.write x, rfl⟩, ?_⟩, ?_⟩
  · intro x z hz
    change z = l.write x at hz
    subst z
    exact ha (key l x) x rfl
  · intro c hc
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp (full c hc)
    let t : Ticket S := (⟨x,(M.listed x).mp (sub x hx)⟩, l.write x)
    refine ⟨t, Subtype.ext eq, rfl, ?_⟩
    intro u
    exact (legalIff D J u x _).mp (hf (key l x) u x hx rfl)

omit [DecidableEq S.Row] in
private theorem sameRead {A : Type} (x : S.Row) (t : Tree S.Name A) :
    run (fun v : Bits S => v) (S.bit x) t = run S.bit x t := by
  induction t with
  | leaf => rfl
  | ask q no yes a b => simp only [run,a,b]

theorem complete {I J : Mask S} (h : Edge (model S) (node I) (node J)) :
    ∃ l, check D M I J l = true ∧ (l.sources.map S.bit).Nodup ∧
      (∀ c : Kind S, c.val ∈ l.sources.map S.bit → node I c) := by
  obtain ⟨q⟩ := compile M h
  let l : Layout S := ⟨q.p.L, q.p.R, q.write, q.xs⟩
  refine ⟨l, (unpack D M _ _ _).mpr ⟨q.fromVertex, q.toVertex, fun _ hx => q.valid.stored hx,
    q.covers, ?_⟩, q.valid.unique, q.only⟩
  intro k
  refine ⟨(slowIff D M l k).mpr ⟨q.p.slow k, ?_⟩, ?_⟩
  · intro x eq
    subst k
    exact q.archival.2 x _ (q.permitted x)
  · intro u
    apply (fastIff D J l k u).mpr
    refine ⟨q.p.fast k u, ?_⟩
    intro x hx eq
    subst k
    apply (legalIff D J u x _).mpr
    rw [← sameRead]
    exact q.valid.serve x hx u

/-- All depths and both grouping tests use exactly the same layout.
No additional search hypothesis is needed for unoccupied keys. -/
theorem edgeIff (I J : Mask S) :
    Edge (model S) (node I) (node J) ↔ ∃ l, check D M I J l = true := by
  constructor
  · intro h
    obtain ⟨l, ok, _⟩ := complete D M h
    exact ⟨l, ok⟩
  · rintro ⟨_, h⟩
    exact sound D M h

/-- Enumerate maps on observed arguments only. This does not require
finiteness of the ambient Left or Right types. -/
def assignments {A B : Type} [DecidableEq A] (ys : List B) (z : B) : List A → List (A → B)
  | [] => [fun _ => z]
  | x :: xs => ys.flatMap fun y => (assignments ys z xs).map fun f =>
      fun a => if a = x then y else f a

omit [DecidableEq S.Row] in
private theorem assignAll {A B : Type} [DecidableEq A] (ys : List B) (z : B)
    (all : ∀ b, b ∈ ys) (xs : List A) (f : A → B) :
    ∃ g ∈ assignments ys z xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨fun _ => z, by simp [assignments], by simp⟩
  | cons x xs ih =>
    obtain ⟨g, mem, eq⟩ := ih
    refine ⟨(fun a => if a = x then f x else g a), ?_, ?_⟩
    · rw [assignments]
      exact List.mem_flatMap.mpr ⟨f x, all _, List.mem_map.mpr ⟨g, mem, rfl⟩⟩
    · intro a ha
      by_cases h : a = x
      · simp [h]
      · simp only [if_neg h]
        exact eq _ ((List.mem_cons.mp ha).resolve_left h)

def words {A : Type} (xs : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap fun x => (words xs n).map fun w => x :: w

omit [DecidableEq S.Row] in
private theorem wordAll {A : Type} {xs : List A} (ys : List A) (sub : ys ⊆ xs)
    (n : Nat) (b : ys.length ≤ n) : ys ∈ words xs n := by
  induction ys generalizing n with
  | nil => cases n <;> simp [words]
  | cons y ys ih =>
    cases n with
    | zero => simp at b
    | succ n =>
      rw [words]
      have tail : ys ⊆ xs := fun _ h => sub (List.mem_cons.mpr (.inr h))
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨y, sub (List.mem_cons.mpr (.inl rfl)), List.mem_map.mpr
          ⟨ys, ih tail n (Nat.le_of_succ_le_succ b), rfl⟩⟩))

def writes {A : Type} [DecidableEq A] {n : Nat} (hn : 0 < n) (xs : List A) :=
  assignments (List.ofFn (fun y : Fin n => y)) ⟨0,hn⟩ xs

omit [DecidableEq S.Row] in
private theorem writesAll {A : Type} [DecidableEq A] {n : Nat} (hn : 0 < n)
    (xs : List A) (f : A → Fin n) :
    ∃ g ∈ writes hn xs, ∀ x ∈ xs, g x = f x :=
  assignAll _ _ (fun b => List.mem_ofFn.mpr ⟨b, rfl⟩) _ f

variable [DecidableEq S.Left] [DecidableEq S.Right]

/-- A deliberately exhaustive reference algorithm. The table length
limits the search for source words. No list of possible layouts is given. -/
def adjacent (I J : Mask S) : Bool :=
  (writes S.positiveL (M.raw.map S.left)).any fun L =>
  (writes S.positiveR (M.raw.map S.right)).any fun R =>
  (writes S.positiveK M.raw).any fun W =>
  (words M.old M.old.length).any fun xs => check D M I J ⟨L,R,W,xs⟩

omit [DecidableEq S.Left] [DecidableEq S.Right] in
private theorem unchanged {l m : Layout S} (I J : Mask S) (eq : l.sources = m.sources)
    (same : key l = key m) : check D M I J l = check D M I J m := by
  have hf : fast D J l = fast D J m := by
    funext k u
    simp only [fast, groupRows, eq, same]
  simp only [check, covers, slow, hf, groupRows, eq, same]

theorem adjacentIff (I J : Mask S) :
    adjacent D M I J = true ↔ Edge (model S) (node I) (node J) := by
  unfold adjacent
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, h⟩
    exact sound D M h
  · intro h
    obtain ⟨l, ok, nd, _⟩ := complete D M h
    obtain ⟨L, hL, eL⟩ := writesAll S.positiveL (M.raw.map S.left) l.left
    obtain ⟨R, hR, eR⟩ := writesAll S.positiveR (M.raw.map S.right) l.right
    obtain ⟨W, hW, eW⟩ := writesAll S.positiveK M.raw l.write
    have sub : l.sources ⊆ M.old := fun {x} => ((unpack D M I J l).mp ok).2.2.1 x
    have len := DayTrim.nodupBound nd (List.map_subset S.bit sub)
    simp only [List.length_map] at len
    refine ⟨L,hL,R,hR,W,hW,l.sources,wordAll _ sub _ len, ?_⟩
    refine (unchanged D M (l := ⟨L,R,W,l.sources⟩) (m := l) I J rfl ?_).trans ok
    funext x
    have a := eL _ (List.mem_map.mpr ⟨x,M.all x,rfl⟩)
    have b := eR _ (List.mem_map.mpr ⟨x,M.all x,rfl⟩)
    simp only [key, a, b, eW x (M.all x)]

/-- Exhaustive finite inputs can be made from the menu and the list of names.
Class duplicates are harmless. They can make the free-calendar cutoff larger. -/
def catalogue (names : List S.Name) (all : ∀ z, z ∈ names) : Catalogue S where
  names := names
  classes := M.old.attach.map fun x => ⟨S.bit x.val, x.val, (M.listed _).mp x.property, rfl⟩
  bans := none :: names.map some
  keys := (List.ofFn (fun i : Fin S.k => i)).flatMap fun i =>
    (List.ofFn (fun j : Fin S.l₁ => j)).flatMap fun j =>
      (List.ofFn (fun k : Fin S.l₂ => k)).map fun k => (i,j,k)
  allNames := all
  allClasses := by
    intro c
    obtain ⟨x,hx,eq⟩ := c.property
    exact List.mem_map.mpr ⟨⟨x,(M.listed x).mpr hx⟩, List.mem_attach _ _, Subtype.ext eq⟩
  allBans := by
    intro u
    cases u with
    | none => simp
    | some z => simp [all z]
  allKeys := by
    rintro ⟨i,j,k⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i,rfl⟩, List.mem_flatMap.mpr
      ⟨j, List.mem_ofFn.mpr ⟨j,rfl⟩, List.mem_map.mpr ⟨k,List.mem_ofFn.mpr ⟨k,rfl⟩,rfl⟩⟩⟩

def decideKind : DecidableEq (Kind S) := fun c d =>
  if h : (D.names.all fun z => c.val z == d.val z) = true then
    isTrue (Subtype.ext (funext (fun z =>
      eq_of_beq ((List.all_eq_true.mp h) z (D.allNames z)))))
  else isFalse (by
    intro eq
    apply h
    rw [eq]
    simp)

def masks : List (Mask S) :=
  @assignments (Kind S) Bool (decideKind D) [false,true] false D.classes

omit [DecidableEq S.Row] [DecidableEq S.Left] [DecidableEq S.Right] in
theorem coversNodes (I : Node (model S)) : I ∈ (masks D).map node := by
  classical
  let f : Mask S := fun c => decide (I c)
  letI : DecidableEq (Kind S) := decideKind D
  obtain ⟨g, hg, h⟩ := assignAll [false,true] false (by intro b; cases b <;> simp)
    D.classes f
  refine List.mem_map.mpr ⟨g,hg,?_⟩
  funext c
  change (g c = true) = I c
  rw [h c (D.allClasses c)]
  simp [f]

def power : Nat → Mask S → Mask S → Bool
  | 0, I, J => adjacent D M I J
  | k+1, I, J => (masks D).any fun T => adjacent D M I T && power k T J

private noncomputable def refEdge (I J : Node (model S)) : Bool := by
  classical
  exact decide (Edge (model S) I J)

omit [DecidableEq S.Row] [DecidableEq S.Left] [DecidableEq S.Right] in
private theorem refIff (I J : Node (model S)) :
    refEdge (S := S) I J = true ↔ Edge (model S) I J := by
  classical
  simp [refEdge]

private theorem correspondence (k : Nat) (I J : Mask S) :
    power D M k I J =
      positivePower (M := model S) ((masks D).map node) (refEdge (S := S)) k (node I) (node J) := by
  have eq : ∀ A B : Mask S, adjacent D M A B = refEdge (S := S) (node A) (node B) := by
    intro A B
    exact Bool.eq_iff_iff.mpr ((adjacentIff D M A B).trans (refIff _ _).symm)
  induction k generalizing I with
  | zero => exact eq I J
  | succ k ih => simp only [power, positivePower, List.any_map, Function.comp_def, eq, ih]

def periodicCheck (k : Nat) : Bool := (masks D).any fun I => power D M k I I

/-- k means k+1 nights. The reference checker is exhaustive, with no
efficiency or agreement claim for a separate implementation. -/
theorem periodicIff (k : Nat) :
    periodicCheck D M k = true ↔ Periodic (model S) (k+1) := by
  rw [← diagonal_iff_periodic (M := model S) (nodes := (masks D).map node)
    (adj := refEdge (S := S)) (fun I _ => coversNodes D I) (refIff (S := S)) k]
  simp only [periodicCheck, List.any_map, Function.comp_def, correspondence]

theorem loopIff :
    periodicCheck D M 0 = true ↔ Feasible (model S) Forever (fun _ => 0) := by
  rw [periodicIff]
  exact Iff.of_eq (congrArg (Feasible (model S) Forever) (funext Nat.mod_one))

def throughCheck : Nat → Bool
  | 0 => (masks D).any (vertex D)
  | k+1 => (masks D).any fun I => (masks D).any fun J => power D M k I J

theorem powerIff (k : Nat) (I J : Mask S) :
    power D M k I J = true ↔
      ∃ B, Walk (model S) B (k+1) ∧ B 0 = node I ∧ B (k+1) = node J := by
  rw [correspondence]
  exact power_entry (fun A _ => coversNodes D A) (refIff (S := S)) k _ _

/-- n checked nights mean n+1 actual dispatches. -/
theorem throughIff (n : Nat) : throughCheck D M n = true ↔ Through (model S) n := by
  rw [through_iff_walk]
  cases n with
  | zero =>
    simp only [throughCheck, List.any_eq_true, vertexIff]
    constructor
    · rintro ⟨I,_,h⟩
      exact ⟨fun _ => node I, h, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · rintro ⟨B, h⟩
      obtain ⟨I,hi,eq⟩ := List.mem_map.mp (coversNodes D (B 0))
      exact ⟨I,hi,eq.symm ▸ h.1⟩
  | succ k =>
    simp only [throughCheck, List.any_eq_true, powerIff]
    constructor
    · rintro ⟨_,_,_,_,B,w,_⟩
      exact ⟨B,w⟩
    · rintro ⟨B,h⟩
      obtain ⟨I,hi,eq⟩ := List.mem_map.mp (coversNodes D (B 0))
      obtain ⟨J,hj,back⟩ := List.mem_map.mp (coversNodes D (B (k+1)))
      exact ⟨I,hi,J,hj,B,h,eq.symm,back.symm⟩

def freeCheck : Bool := throughCheck D M (2 ^ D.classes.length - 1)

theorem freeIff : freeCheck D M = true ↔ Free (model S) :=
  (throughIff D M _).trans (finite_horizon (M := model S) D.allClasses)

/-- Remove repeats using finite bit comparisons, so that the cutoff
counts classes even when many original IDs share their bitmap. -/
private def uniq {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | x :: xs => let ys := uniq xs
               if x ∈ ys then ys else x :: ys

private theorem uniqSpec {A : Type} [DecidableEq A] (xs : List A) :
    (uniq xs).Nodup ∧ ∀ x, x ∈ uniq xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniq]
  | cons a xs ih =>
    simp only [uniq]
    by_cases h : a ∈ uniq xs
    · rw [if_pos h]
      refine ⟨ih.1, ?_⟩
      intro x
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun eq => eq.symm ▸ (ih.2 a).mp h) id⟩
    · rw [if_neg h]
      exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩, fun _ => by simp [ih.2]⟩

def compact : Catalogue S :=
  letI := decideKind D
  { D with classes := uniq D.classes,
           allClasses := fun c => ((uniqSpec D.classes).2 c).mpr (D.allClasses c) }

omit [DecidableEq S.Row] [DecidableEq S.Left] [DecidableEq S.Right] in
theorem compactNodup : (compact D).classes.Nodup := by
  letI := decideKind D
  exact (uniqSpec D.classes).1

omit [DecidableEq S.Row] [DecidableEq S.Left] [DecidableEq S.Right] in
private theorem compactMap (xs : List (Kind S)) [DecidableEq (Kind S)] :
    (uniq xs).map Subtype.val = RAMTable.values (xs.map Subtype.val) := by
  classical
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    change (if c ∈ uniq xs then uniq xs else c :: uniq xs).map Subtype.val =
      (if c.val ∈ RAMTable.values (xs.map Subtype.val) then
        RAMTable.values (xs.map Subtype.val) else c.val :: RAMTable.values (xs.map Subtype.val))
    rw [← ih]
    by_cases h : c ∈ uniq xs
    · rw [if_pos h, if_pos (List.mem_map.mpr ⟨c,h,rfl⟩)]
    · have hn : c.val ∉ (uniq xs).map Subtype.val := by
        intro m
        obtain ⟨d, hd, eq⟩ := List.mem_map.mp m
        exact h ((Subtype.ext eq : d = c) ▸ hd)
      rw [if_neg h, if_neg hn]
      rfl

omit [DecidableEq S.Row] [DecidableEq S.Left] [DecidableEq S.Right] in
theorem classCount (names : List S.Name) (all : ∀ z, z ∈ names) :
    (compact (catalogue M names all)).classes.length = M.table.D := by
  let c := catalogue M names all
  letI := decideKind c
  change (uniq c.classes).length = (RAMTable.values (M.old.map S.bit)).length
  have eq : c.classes.map Subtype.val = M.old.map S.bit := by
    simp only [c, catalogue, List.map_map, Function.comp_def]
    exact List.attach_map_val
  rw [← List.length_map (as := uniq c.classes) Subtype.val, compactMap, eq]

theorem exactHorizon (names : List S.Name) (all : ∀ z, z ∈ names) :
    freeCheck (compact (catalogue M names all)) M = true ↔
      Through (model S) (2 ^ M.table.D - 1) := by
  rw [freeCheck, classCount]
  exact throughIff _ _ _

end RAMTest
#print axioms RAMTest.compactNodup
#print axioms RAMTest.classCount
#print axioms RAMTest.exactHorizon
#print axioms RAMTest.powerIff
#print axioms RAMTest.throughIff
#print axioms RAMTest.freeIff
#print axioms RAMTest.coversNodes
#print axioms RAMTest.periodicIff
#print axioms RAMTest.loopIff
#print axioms RAMTest.adjacentIff
#print axioms RAMTest.sound
#print axioms RAMTest.complete
#print axioms RAMTest.edgeIff
#print axioms RAMTest.clearIff
#print axioms RAMTest.vertexIff
#print axioms RAMTest.legalIff
#print axioms RAMTest.coversIff
#print axioms RAMTest.slowIff
#print axioms RAMTest.fastIff

import Service
import Rotation

/-!
E.4. Four-phase synchronization from actual single-name bans.
R denotes ordinary roles, Z the tag type and L the left record alphabet.
Check classes carry the pair they copy. Extra forward restrictions
(e.g. for the two columns) are parameters.
-/
namespace RAMSync

abbrev Phase := Fin 4
abbrev Flag := Fin 3
variable {R Z L : Type}
structure Class (R Z : Type) where
  phase : Phase
  incoming : Flag
  outgoing : Flag
  check : Bool
  desc : R × Z

structure Slip (R Z L : Type) where
  c : Class R Z
  symbol : L

def role (x : Class R Z) : Option R := if x.check then none else some x.desc.1
def side (x : Class R Z) : Nat := x.phase.val % 2
def key (x : Slip R Z L) := (x.c.outgoing,x.symbol)

abbrev Restriction (R Z : Type) := Class R Z → Class R Z → Prop

def Forward (A : Restriction R Z) (x y : Class R Z) : Prop :=
  y.phase = x.phase + 1 ∧ y.incoming = x.outgoing ∧
  (x.check = false → y.check = true → y.desc = x.desc) ∧ A x y

inductive Name (R Z : Type)
  | own (x : Class R Z)
  | gate (e : Fin 2) (r : Option R) (g : Flag)
  | pair (x y : Class R Z)

def hit (A : Restriction R Z) (x : Class R Z) : Name R Z → Prop
  | .own a => x = a
  | .gate e r g => side x = e.val ∧ (role x ≠ r ∨ x.outgoing ≠ g)
  | .pair a b => side a ≠ side b ∧ ¬Forward A a b ∧ ¬Forward A b a ∧ (x = a ∨ x = b)

def Disjoint (A : Restriction R Z) (x y : Class R Z) : Prop :=
  ∀ n, hit A x n → ¬hit A y n

private theorem other (i j : Flag) : ∃ g, g ≠ i ∧ g ≠ j := by
  apply Classical.byContradiction
  have spare : ∀ a b : Flag, ¬(∀ g : Flag, ¬(g ≠ a ∧ g ≠ b)) := by decide
  exact fun h => spare i j (fun g hg => h ⟨g,hg⟩)

private theorem parity : ∀ x : Phase, (x+1).val % 2 ≠ x.val % 2 := by decide
private theorem directed : ∀ x : Phase, x ≠ x+1+1 := by decide
private theorem cancel : ∀ x y : Phase, x+1 = y+1 → x=y := by decide

variable {A : Restriction R Z}

def here (x : Class R Z) : Fin 2 := ⟨side x, Nat.mod_lt _ (by decide)⟩
def there (x : Class R Z) : Fin 2 := ⟨1-side x, by omega⟩

theorem opposite {x y : Class R Z} (d : Disjoint A x y) : side x ≠ side y := by
  intro e
  obtain ⟨g,a,b⟩ := other x.outgoing y.outgoing
  exact d (.gate (here x) none g) ⟨rfl,.inr a.symm⟩ ⟨e.symm,.inr b.symm⟩

private theorem differentSide {x y : Class R Z} (f : Forward A x y) : side x ≠ side y := by
  unfold side
  rw [f.1]
  exact (parity _).symm

theorem relation (x y : Class R Z) : Disjoint A x y ↔ Forward A x y ∨ Forward A y x := by
  constructor
  · intro h
    exact Classical.byContradiction fun no =>
      h (.pair x y) ⟨opposite h,fun f => no (.inl f),fun f => no (.inr f),.inl rfl⟩
        ⟨opposite h,fun f => no (.inl f),fun f => no (.inr f),.inr rfl⟩
  · intro h n hx hy
    have ne : side x ≠ side y := h.elim differentSide (fun f => (differentSide f).symm)
    cases n with
    | own z => exact ne (congrArg side (hx.trans hy.symm))
    | gate _ _ _ => exact ne (hx.1.trans hy.1.symm)
    | pair a b =>
      obtain ⟨_,no,rev,e⟩ := hx
      rcases e with eq|eq <;> rcases hy.2.2.2 with ey|ey <;> rw [eq,ey] at ne h
      · exact ne rfl
      · exact h.elim no rev
      · exact h.elim rev no
      · exact ne rfl

private theorem sideEq {x y : Class R Z} (n : side x ≠ side y) : side y = (there x).val := by
  simp only [there,side] at *
  omega

private theorem gate {y : Class R Z} {e : Fin 2} {r : Option R} {g : Flag}
    (h : ¬hit A y (.gate e r g)) (eq : side y = e.val) : role y = r ∧ y.outgoing = g :=
  ⟨Classical.byContradiction (fun ne => h ⟨eq, .inl ne⟩),
   Classical.byContradiction (fun ne => h ⟨eq, .inr ne⟩)⟩

structure Trace (A : Restriction R Z) (V : Nat → Slip R Z L → Prop) : Prop where
  star : ∀ t x y, V t x → V t y → x.c.check = true → y.c.check = true →
    x.c.outgoing = y.c.outgoing → x.symbol = y.symbol
  latest : ∀ t n, ∃ y, V t y ∧ ¬hit A y.c n
  serve : ∀ t x, V t x → ∀ n, ∃ y, V (t+1) y ∧ ¬hit A y.c n ∧
    ∀ z, V t z → key z = key x → Disjoint A z.c y.c

variable {V : Nat → Slip R Z L → Prop} {t : Nat} {x y : Slip R Z L}

private theorem isCheck (c : Class R Z) : role c = none ↔ c.check = true := by
  cases h : c.check <;> simp [role,h]

private theorem advance {a b : Class R Z} (ok : Disjoint A a b)
    (mark : b.outgoing ≠ a.incoming) : Forward A a b :=
  ((relation _ _).mp ok).resolve_right (fun r => mark r.2.1.symm)

theorem sameRecord (tr : Trace A V) (hx : V t x) (hy : V t y) (e : key y = key x) :
    x.c.phase = y.c.phase := by
  obtain ⟨g,u,v⟩ := other x.c.incoming y.c.incoming
  obtain ⟨z,_,hn,h⟩ := tr.serve t x hx (.gate (there x.c) none g)
  have f := h x hx rfl
  have b := h y hy e
  have out := (gate hn (sideEq (opposite f))).2
  exact cancel _ _ ((advance f (out ▸ u)).1.symm.trans (advance b (out ▸ v)).1)

private theorem starStep (tr : Trace A V) (hx : V t x) (g : Flag) (u : g ≠ x.c.incoming) :
    ∃ z, V (t+1) z ∧ z.c.check = true ∧ z.c.outgoing = g ∧ Forward A x.c z.c ∧
      ∀ y, V t y → key y = key x → Disjoint A y.c z.c := by
  obtain ⟨z,hz,hn,h⟩ := tr.serve t x hx (.gate (there x.c) none g)
  have f := h x hx rfl
  obtain ⟨ch,out⟩ := gate hn (sideEq (opposite f))
  exact ⟨z,hz,(isCheck _).mp ch,out,advance f (out ▸ u),h⟩

theorem synchronized (tr : Trace A V) (hx : V t x) (hy : V t y) :
    x.c.phase = y.c.phase := by
  obtain ⟨g,u,v⟩ := other x.c.incoming y.c.incoming
  obtain ⟨a,ha,ca,oa,fa,_⟩ := starStep tr hx g u
  obtain ⟨b,hb,cb,ob,fb,_⟩ := starStep tr hy g v
  have eq := ob.trans oa.symm
  have phase := sameRecord tr ha hb (Prod.ext eq (tr.star _ b a hb ha cb ca eq))
  exact cancel _ _ (fa.1.symm.trans (phase.trans fb.1))

theorem moves (tr : Trace A V) (hx : V t x) (hy : V (t+1) y) :
    y.c.phase = x.c.phase + 1 := by
  obtain ⟨g,u,_⟩ := other x.c.incoming x.c.incoming
  obtain ⟨z,hz,_,_,f,_⟩ := starStep tr hx g u
  exact (synchronized tr hy hz).trans f.1

theorem forwardOnly (tr : Trace A V) (hx : V t x) (hy : V (t+1) y)
    (ok : Disjoint A x.c y.c) : Forward A x.c y.c := by
  refine ((relation _ _).mp ok).resolve_right ?_
  intro rev
  have h := rev.1
  rw [moves tr hx hy] at h
  exact directed _ h

theorem separate (tr : Trace A V) (hx : V t x) (hy : V t y)
    (a : x.c.check = false) (b : y.c.check = false) (e : key y = key x) :
    x.c.desc = y.c.desc := by
  obtain ⟨g,u,_⟩ := other x.c.incoming x.c.incoming
  obtain ⟨z,hz,ch,_,f,h⟩ := starStep tr hx g u
  have r := forwardOnly tr hy hz (h _ hy e)
  exact (f.2.2.1 a ch).symm.trans (r.2.2.1 b ch)

theorem slots (tr : Trace A V) (t : Nat) (r : Option R) (g : Flag) :
    ∃ z, V t z ∧ role z.c = r ∧ z.c.outgoing = g := by
  obtain ⟨x,hx,_⟩ := tr.latest t (.gate 0 r g)
  obtain ⟨y,hy,ok⟩ := tr.latest t (.gate (here x.c) r g)
  exact ⟨y,hy,gate ok (by simp only [here,side,synchronized tr hy hx])⟩

theorem toSlot (tr : Trace A V) (hx : V t x) (r : Option R) (g : Flag) :
    ∃ z, V (t+1) z ∧ role z.c = r ∧ z.c.outgoing = g ∧ Forward A x.c z.c := by
  obtain ⟨z,hz,hn,h⟩ := tr.serve t x hx (.gate (there x.c) r g)
  have f := h x hx rfl
  obtain ⟨ch,out⟩ := gate hn (sideEq (opposite f))
  exact ⟨z,hz,ch,out,forwardOnly tr hx hz f⟩

theorem everyIncoming (tr : Trace A V) (t : Nat) (r : Option R) (a g : Flag) :
    ∃ z, V (t+1) z ∧ role z.c = r ∧ z.c.incoming = a ∧ z.c.outgoing = g := by
  obtain ⟨x,hx,_,e⟩ := slots tr t none a
  obtain ⟨z,hz,h,o,f⟩ := toSlot tr hx r g
  exact ⟨z,hz,h,f.2.1.trans e,o⟩


open RAMCalendar RAMService

/-- Only one right message, one private state and zero morning probes.
    All tags in the original menu and all retained rows are parameters. -/
structure Input (R Z L : Type) where
  original : Slip R Z L → Prop
  kept : Slip R Z L → Prop
  sample : Slip R Z L
  legal : original sample
  used : kept sample
  alphabet : Nat
  pos : 0 < alphabet
  budget : Nat
  reserved : ∀ x y, original x → original y → x.c.check = true → y.c.check = true →
    x.c.outgoing = y.c.outgoing → x.symbol = y.symbol

noncomputable def occupied (A : Restriction R Z) (x : Class R Z) (n : Name R Z) : Bool := by
  classical
  exact decide (hit A x n)

private theorem occ (A : Restriction R Z) (x : Class R Z) (n : Name R Z) :
    occupied A x n = true ↔ hit A x n := by
  classical
  simp [occupied]

noncomputable def setup (A : Restriction R Z) (I : Input R Z L) : Setup where
  Row := {x // I.original x}
  Name := Name R Z
  Left := Flag × L
  Right := Class R Z
  left x := key x.val
  right x := x.val.c
  bit x := occupied A x.val.c
  kept x := I.kept x.val
  sample := ⟨I.sample,I.legal⟩
  hasSample := I.used
  k := 1
  l₁ := I.alphabet
  l₂ := 1
  positiveK := by decide
  positiveL := I.pos
  positiveR := by decide
  f := 0
  s := I.budget

variable {I : Input R Z L}
abbrev paper (w : Ticket (setup A I)) : Slip R Z L := w.1.val.val

private theorem common (p : Program (setup A I)) (x y : Ticket (setup A I))
    (e : key (paper x) = key (paper y)) (u : Ban (setup A I)) :
    morning (setup A I) p x u = morning (setup A I) p y u := by
  have one (x y : Fin 1) : x = y := Fin.ext (by omega)
  have same : encode _ p x.1.val x.2 = encode _ p y.1.val y.2 :=
    Prod.ext (one _ _) (Prod.ext (congrArg p.L e) (one _ _))
  unfold morning
  rw [same]
  have zero {B Q X : Type} (t : RAMProbe.Tree Q B) (h : RAMProbe.depth t ≤ 0)
      (f : X → Q → Bool) (a b : X) : RAMProbe.run f a t = RAMProbe.run f b t := by
    cases t with
    | leaf => rfl
    | ask => simp [RAMProbe.depth] at h
  exact zero _ (p.fast _ _).property _ _ _

def reached (clock : Nat → Nat) (A : Restriction R Z) (I : Input R Z L)
    (d : Dispatch (model (setup A I))) (t : Nat) (x : Slip R Z L) : Prop :=
  ∃ u h, clock (List.length h) = clock t ∧ paper (A := A) (I := I) (d u h) = x

/-- Actual histories give a trace. The morning reader is only required
    to agree on its reported class, not on the original row to dispatch. -/
theorem traceByClock (A : Restriction R Z) (I : Input R Z L)
    (clock : Nat → Nat)
    (consistent : ∀ t u, clock t = clock u → clock (t+1) = clock (u+1))
    {p : Nat → Program (setup A I)} {d : Dispatch (model (setup A I))}
    (safe : Sound (model (setup A I)) Forever (fun t => p (clock t)) d) :
    Trace A (reached clock A I d) := by
  let S := setup A I
  have openBan (n : Name R Z) (h : List (Ban S)) :
      avoids S (kind S (d (some n) h)) (some n) := by
    cases h with
    | nil => exact safe.first _
    | cons u h => exact (safe.next u h trivial (some n)).2.1
  have clear (n : Name R Z) (h : List (Ban S)) :
      ¬ hit A (paper (A:=A) (I:=I) (d (some n) h)).c n := by
    intro bad
    have eq := (occ A _ _).mpr bad
    exact Bool.eq_false_iff.mp (openBan n h n rfl) eq
  constructor
  · rintro t x y ⟨u,h,_,rfl⟩ ⟨v,k,_,rfl⟩
    exact I.reserved _ _ (d u h).1.val.property (d v k).1.val.property
  · intro t n
    let h : List (Ban S) := List.replicate t none
    exact ⟨_,⟨some n,h,congrArg clock List.length_replicate,rfl⟩,clear n h⟩
  · rintro t x ⟨u,h,ht,rfl⟩ n
    refine ⟨_,⟨some n,u::h,consistent _ _ ht,rfl⟩,clear n _,?_⟩
    rintro z ⟨v,k,kt,rfl⟩ e m hz hy
    obtain ⟨eh,_,_⟩ := safe.next u h trivial (some n)
    obtain ⟨ek,_,ok⟩ := safe.next v k trivial (some n)
    rw [kt] at ek
    rw [ht] at eh
    have same : kind S (d (some n) (v::k)) = kind S (d (some n) (u::h)) :=
      ek.trans ((common (p (clock t)) (d v k) (d u h) e (some n)).trans eh.symm)
    have no : (kind S (d (some n) (v::k))).val m = false :=
      ok m ((occ A _ _).mpr hz)
    rw [same] at no
    exact Bool.eq_false_iff.mp no ((occ A _ _).mpr hy)

theorem traceOfSound (A : Restriction R Z) (I : Input R Z L)
    {p : Nat → Program (setup A I)} {d : Dispatch (model (setup A I))}
    (safe : Sound (model (setup A I)) Forever p d) : Trace A (reached id A I d) :=
  traceByClock A I id (fun _ _ h => congrArg Nat.succ h) (p := p) safe


/-- One of the two columns. The fields concern individual legal labels,
    dedicated symbols, and the indicated pairs in the forward relation.
    No synchronization, carry recurrence or rotation is assumed. -/
structure Column (A : Restriction R Z) (V : Nat → Slip R Z L → Prop) (n : Nat) where
  pos : 0 < n
  station : Nat → R
  x : Z → Nat
  c : Z → Nat
  v : Z → Nat
  fixed : ∀ i, i < n → ∀ t a b, V t a → V t b →
    role a.c = some (station i) → role b.c = some (station i) → a.symbol = b.symbol
  start : ∀ t a, V t a → role a.c = some (station 0) → c a.c.desc.2 = 0
  stop : ∀ t a, V t a → role a.c = some (station (n-1)) → c a.c.desc.2 + x a.c.desc.2 = 1
  stay : ∀ i, i < n → ∀ a b, role a = some (station i) → role b = some (station i) →
    A a b → v b.desc.2 = c a.desc.2
  shift : ∀ i, i < n → ∀ a b, role a = some (station i) → role b = some (station ((i+1)%n)) →
    A a b → x b.desc.2 = x a.desc.2 ∧ (i+1 < n → v b.desc.2 = c a.desc.2 + x a.desc.2)

private theorem ordinary {a : Class R Z} {r : R} (h : role a = some r) : a.check = false := by
  cases b : a.check
  · rfl
  · simp [role,b] at h

variable {n : Nat}

noncomputable def tag (tr : Trace A V) (w : Column A V n) (t i : Nat) : Z :=
  (Classical.choose (slots tr t (some (w.station i)) 0)).c.desc.2

theorem uniqueTag (tr : Trace A V) (w : Column A V n) (i : Nat) (hi : i < n)
    (hx : V t x) (r : role x.c = some (w.station i)) (g : x.c.outgoing = 0) :
    x.c.desc.2 = tag tr w t i := by
  unfold tag
  obtain ⟨ha,b,e⟩ := Classical.choose_spec (slots tr t (some (w.station i)) 0)
  have h := separate tr hx ha (ordinary r) (ordinary b)
    (Prod.ext (e.trans g.symm) (w.fixed i hi _ _ _ ha hx b r))
  exact congrArg Prod.snd h

/-- Both forced destinations use outgoing mark zero. In particular
    these identities hold for every source mark, not just zero. -/
theorem columnStep (tr : Trace A V) (w : Column A V n) (i : Nat) (hi : i < n)
    (hx : V t x) (r : role x.c = some (w.station i)) :
    w.v (tag tr w (t+1) i) = w.c x.c.desc.2 ∧
    w.x (tag tr w (t+1) ((i+1)%n)) = w.x x.c.desc.2 ∧
    (i+1 < n → w.v (tag tr w (t+1) (i+1)) = w.c x.c.desc.2 + w.x x.c.desc.2) := by
  obtain ⟨a,ha,ra,ga,fa⟩ := toSlot tr hx (some (w.station i)) 0
  obtain ⟨b,hb,rb,gb,fb⟩ := toSlot tr hx (some (w.station ((i+1)%n))) 0
  have u := w.stay i hi _ _ r ra fa.2.2.2
  have v := w.shift i hi _ _ r rb fb.2.2.2
  rw [uniqueTag tr w i hi ha ra ga] at u
  rw [uniqueTag tr w _ (Nat.mod_lt _ w.pos) hb rb gb] at v
  refine ⟨u,v.1,fun lt => ?_⟩
  simpa [Nat.mod_eq_of_lt lt] using v.2 lt

theorem recurrence (tr : Trace A V) (w : Column A V n) (t i : Nat) (hi : i < n) :
    w.v (tag tr w (t+1) i) = w.c (tag tr w t i) ∧
    w.x (tag tr w (t+1) ((i+1)%n)) = w.x (tag tr w t i) ∧
    (i+1 < n → w.v (tag tr w (t+1) (i+1)) = w.c (tag tr w t i) + w.x (tag tr w t i)) :=
  let h := Classical.choose_spec (slots tr t (some (w.station i)) 0)
  columnStep tr w i hi h.1 h.2.1

private theorem increases (tr : Trace A V) (w : Column A V n) (t i : Nat) (hi : i+1 < n) :
    w.c (tag tr w t (i+1)) = w.c (tag tr w t i) + w.x (tag tr w t i) :=
  (recurrence tr w t (i+1) hi).1.symm.trans ((recurrence tr w t i (by omega)).2.2 hi)

theorem oneMarker (tr : Trace A V) (w : Column A V n) (t : Nat) :
    ((List.range n).map (fun i => w.x (tag tr w t i))).sum = 1 := by
  let carry (i : Nat) := if i < n then w.c (tag tr w t i) else 1
  apply RAMRotation.oneMarker _ _ carry
  · simp only [carry,w.pos,↓reduceIte]
    have h := Classical.choose_spec (slots tr t (some (w.station 0)) 0)
    exact w.start _ _ h.1 h.2.1
  · intro i hi
    simp only [carry,hi,↓reduceIte]
    split
    · next lt => exact increases tr w t i lt
    · next ge =>
      have h := Classical.choose_spec (slots tr t (some (w.station (n-1))) 0)
      rw [show i = n-1 by omega]
      exact (w.stop _ _ h.1 h.2.1).symm
  · simp [carry]

private theorem oneIndex {f : Nat → Nat} {l : List Nat} (h : (l.map f).sum = 1) :
    ∃ i ∈ l, f i = 1 ∧ ∀ j ∈ l, f j = 1 → j = i := by
  have zero (u : List Nat) (hu : (u.map f).sum = 0) (j : Nat) (hj : j ∈ u) : f j = 0 := by
    induction u with
    | nil => simp at hj
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons] at hu
      rcases List.mem_cons.mp hj with e|e
      · rw [e]; omega
      · exact ih (by omega) e
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases h₁ : f a = 1
    · refine ⟨a, by simp, h₁, ?_⟩
      intro j hj eq
      rcases List.mem_cons.mp hj with e|e
      · exact e
      · have := zero l (by omega) j e
        omega
    · obtain ⟨i,hi,oi,u⟩ := ih (by omega)
      refine ⟨i,List.mem_cons_of_mem _ hi,oi,?_⟩
      intro j hj eq
      rcases List.mem_cons.mp hj with e|e
      · exact False.elim (h₁ (e ▸ eq))
      · exact u j e eq

theorem marker (tr : Trace A V) (w : Column A V n) :
    ∃ i < n, ∀ t j, j < n → (w.x (tag tr w t j) = 1 ↔ j = (i+t)%n) := by
  obtain ⟨i,hi,x,_⟩ := oneIndex (oneMarker tr w 0)
  have walk (t : Nat) : w.x (tag tr w t ((i+t)%n)) = 1 := by
    induction t with
    | zero => simpa [Nat.mod_eq_of_lt (List.mem_range.mp hi)] using x
    | succ t ih =>
      have e := (recurrence tr w t ((i+t)%n) (Nat.mod_lt _ w.pos)).2.1.trans ih
      rw [Nat.mod_add_mod] at e
      exact e
  refine ⟨i,List.mem_range.mp hi,?_⟩
  intro t j hj
  obtain ⟨k,_,_,u⟩ := oneIndex (oneMarker tr w t)
  exact ⟨fun eq => (u j (List.mem_range.mpr hj) eq).trans
    (u _ (List.mem_range.mpr (Nat.mod_lt _ w.pos)) (walk t)).symm,
    fun eq => eq ▸ walk t⟩


private theorem phaseStep (tr : Trace A V) (a : Slip R Z L) (h : V 0 a)
    (j : Nat) (x : Slip R Z L) (hx : V j x) :
    x.c.phase.val = (a.c.phase.val+j)%4 := by
  induction j generalizing x with
  | zero =>
    rw [synchronized tr hx h]
    simp [Nat.mod_eq_of_lt a.c.phase.isLt]
  | succ j ih =>
    obtain ⟨b,hb,_,_⟩ := slots tr j none 0
    rw [moves tr hb hx]
    change (b.c.phase.val+1)%4 = _
    rw [ih _ hb,Nat.mod_add_mod]
    rfl

private theorem markerBack (tr : Trace A V) (w : Column A V n) (p : Nat)
    (again : V p = V 0) : ∃ i, i% n = (i+p)%n := by
  obtain ⟨i,hi,pos⟩ := marker tr w
  obtain ⟨z,hz,rz,gz⟩ := slots tr p (some (w.station i)) 0
  have e := uniqueTag tr w i hi hz rz gz
  rw [again] at hz
  have e' := uniqueTag tr w i hi hz rz gz
  have one : w.x (tag tr w p i) = 1 := by
    rw [← e, e']
    exact (pos 0 i hi).mpr (by simp [Nat.mod_eq_of_lt hi])
  exact ⟨i,(Nat.mod_eq_of_lt hi).trans ((pos p i hi).mp one)⟩

/-- A return of the active set forces the simultaneous return of
    the common phase and the two derived markers. -/
theorem returnDivides {m : Nat} (tr : Trace A V) (X : Column A V m) (Y : Column A V n)
    (om : m%2=1) (on' : n%2=1) (co : Nat.gcd m n = 1) (p : Nat)
    (again : V p = V 0) : 4*m*n ∣ p := by
  obtain ⟨a,ha,_,_⟩ := slots tr 0 none 0
  obtain ⟨i,hi⟩ := markerBack tr X p again
  obtain ⟨j,hj⟩ := markerBack tr Y p again
  have eq := phaseStep tr a ha p a (by rw [again]; exact ha)
  apply (RAMRotation.returnIff om on' co a.c.phase.val i j 0 p).mp
  simp only [RAMRotation.clock,Nat.zero_add,Nat.add_zero,Prod.mk.injEq]
  exact ⟨(Nat.mod_eq_of_lt a.c.phase.isLt).trans eq,hi,hj⟩

/-- Periodic programs may still dispatch different original IDs over
    different histories. We use a phase union and never assume that the
    individual dispatches are themselves periodic. -/
theorem periodNecessity {m : Nat} (A : Restriction R Z) (I : Input R Z L)
    (p : Nat) (om : m%2=1) (on' : n%2=1) (co : Nat.gcd m n = 1)
    (X : ∀ V, (∀ t x, V t x → I.kept x) → Column A V m)
    (Y : ∀ V, (∀ t x, V t x → I.kept x) → Column A V n)
    (safe : Periodic (model (setup A I)) p) : 4*m*n ∣ p := by
  obtain ⟨b,r,good⟩ := safe
  let clock := fun j => j % p
  let d := deploy b (fun j => r (clock j))
  let V := reached clock A I d
  have h (a b : Nat) (e : clock a = clock b) : clock (a+1) = clock (b+1) := by
    change a%p = b%p at e
    change (a+1)%p = (b+1)%p
    rw [← Nat.mod_add_mod a p 1, e, Nat.mod_add_mod]
  have tr : Trace A V := traceByClock A I clock h (p := fun j => (r j).program) good
  have kept (t : Nat) (x : Slip R Z L) (hx : V t x) : I.kept x := by
    obtain ⟨u,h,_,rfl⟩ := hx
    exact (d u h).1.property
  apply returnDivides tr (X V kept) (Y V kept) om on' co p
  funext x
  simp only [V,reached,clock,Nat.mod_self,Nat.zero_mod]


variable {m : Nat}

/-- Local rules for the backup roles. In particular the exceptional
    record must already be excluded from the retained H rows. No
    constraint of the form "P is blocked" or "Q is available" is assumed. -/
structure Ports (X : Column A V m) (Y : Column A V n) where
  B : Nat → R
  C : Nat → R
  H : Nat → R
  P : Nat → L
  Q : Nat → L
  distinctH : ∀ i, i<m → ∀ j, j<m → H i = H j → i=j
  distinctB : ∀ i, i<m → B i ≠ H i
  distinctC : ∀ i, i<n → ∀ j, j<m → C i ≠ H j
  regular : ∀ t x, V t x → ∀ k, k<m → role x.c = some (H k) →
    x.symbol = P k ∨ ∃ j, j<n ∧ x.symbol = Q j
  useP : ∀ t x y, V t x → V (t+1) y → ∀ i, i<m →
    role x.c = some (X.station i) → role y.c = some (B i) → A x.c y.c →
    X.x x.c.desc.2 = 1 → y.symbol = P i
  useQ : ∀ t x y, V t x → V (t+1) y → ∀ j, j<n →
    role x.c = some (Y.station j) → role y.c = some (C j) → A x.c y.c →
    Y.x x.c.desc.2 ≠ 1 → y.symbol = Q j

private theorem noShare (tr : Trace A V) (hx : V t x) (hy : V t y)
    {r s : R} (a : role x.c = some r) (b : role y.c = some s)
    (e : x.c.outgoing = y.c.outgoing) (ne : r ≠ s) : x.symbol ≠ y.symbol := by
  intro eq
  have same := separate tr hx hy (ordinary a) (ordinary b) (Prod.ext e.symm eq.symm)
  have h : role x.c = role y.c := by simp [role,ordinary a,ordinary b,same]
  exact ne (Option.some.inj (a.symm.trans (h.trans b)))

variable {X : Column A V m} {Y : Column A V n}

private theorem blocked (tr : Trace A V) (ports : Ports X Y)
    {i : Nat} (hi : i<m) (one : X.x (tag tr X t i) = 1)
    (hy : V (t+1) y) (ry : role y.c = some (ports.H i)) : y.symbol ≠ ports.P i := by
  obtain ⟨x,hx,rx,gx⟩ := slots tr t (some (X.station i)) 0
  obtain ⟨z,hz,rz,gz,f⟩ := toSlot tr hx (some (ports.B i)) y.c.outgoing
  have used := ports.useP t x z hx hz i hi rx rz f.2.2.2
    (by rw [uniqueTag tr X i hi hx rx gx]; exact one)
  rw [← used]
  exact (noShare tr hz hy rz ry gz (ports.distinctB i hi)).symm

private theorem reserved (tr : Trace A V) (ports : Ports X Y)
    {j k : Nat} (hj : j<n) (hk : k<m) (off : Y.x (tag tr Y t j) ≠ 1)
    (hy : V (t+1) y) (ry : role y.c = some (ports.H k)) : y.symbol ≠ ports.Q j := by
  obtain ⟨x,hx,rx,gx⟩ := slots tr t (some (Y.station j)) 0
  obtain ⟨z,hz,rz,gz,f⟩ := toSlot tr hx (some (ports.C j)) y.c.outgoing
  have used := ports.useQ t x z hx hz j hj rx rz f.2.2.2
    (by rw [uniqueTag tr Y j hj hx rx gx]; exact off)
  rw [← used]
  exact (noShare tr hz hy rz ry gz (ports.distinctC j hj k hk)).symm

theorem forced (tr : Trace A V) (ports : Ports X Y) {i j k : Nat}
    (hi : i<m) (hk : k<m) (one : X.x (tag tr X t i) = 1)
    (unique : ∀ l, l<n → Y.x (tag tr Y t l) = 1 → l=j)
    (hy : V (t+1) y) (ry : role y.c = some (ports.H k)) :
    y.symbol = if k=i then ports.Q j else ports.P k := by
  have commonQ (z : Slip R Z L) (hz : V (t+1) z) (l : Nat) (hl : l<m)
      (rz : role z.c = some (ports.H l)) (np : z.symbol ≠ ports.P l) :
      z.symbol = ports.Q j := by
    obtain ⟨u,hu,eq⟩ := (ports.regular _ z hz _ hl rz).resolve_left np
    have lit : Y.x (tag tr Y t u) = 1 :=
      Classical.byContradiction fun no => reserved tr ports hu hl no hz rz eq
    rw [← unique u hu lit]
    exact eq
  split
  · next e =>
    subst k
    exact commonQ y hy _ hi ry (blocked tr ports hi one hy ry)
  · next ne =>
    obtain ⟨z,hz,rz,gz⟩ := slots tr (t+1) (some (ports.H i)) y.c.outgoing
    have taken := commonQ z hz _ hi rz (blocked tr ports hi one hz rz)
    have diff : ports.H k ≠ ports.H i := fun e => ne (ports.distinctH k hk i hi e)
    exact Classical.byContradiction fun np =>
      noShare tr hy hz ry rz gz.symm diff ((commonQ y hy _ hk ry np).trans taken.symm)

/-- Each counted H record is realized by an actual dispatch. -/
def stock (V : Nat → Slip R Z L → Prop) (H : Nat → R) (P Q : Nat → L) :
    RAMRotation.Stock :=
  fun s k a g opt => ∃ t y, V (t+1) y ∧ y.c.phase.val = s ∧ role y.c = some (H k) ∧
    y.c.incoming.val = a ∧ y.c.outgoing.val = g ∧
    y.symbol = match opt with | none => P k | some u => Q u

/-- Supply all Day hypotheses of the older Rotation argument directly
    from the transition rules. -/
theorem backups (tr : Trace A V) (ports : Ports X Y) (hm : 2 ≤ m)
    (om : m%2=1) (on' : n%2=1) (co : Nat.gcd m n = 1)
    (s k a g : Nat) (hs : s<4) (hk : k<m) (ha : a<3) (hg : g<3) :
    let S := stock V ports.H ports.P ports.Q
    S s k a g none ∧ ∀ j<n, S s k a g (some j) := by
  obtain ⟨z,hz,_,_⟩ := slots tr 0 none 0
  obtain ⟨b,_,mx⟩ := marker tr X
  obtain ⟨c,_,my⟩ := marker tr Y
  apply RAMRotation.allBackups hm om on' co (z.c.phase.val + 1) b c _ _ _ _ _ hs hk ha hg
  intro t _ h hh
  let i := (b+t)%m
  let j := (c+t)%n
  have hi : i < m := Nat.mod_lt _ X.pos
  have one := (mx t i hi).mpr rfl
  let pick (l : Nat) := if l=i then some j else none
  refine ⟨⟨pick,?_,?_,?_,?_⟩⟩
  · simp [pick,i]
  · intro l _ u eq
    by_cases e : l=i
    · simpa [pick,e,eq_comm] using eq
    · simp [pick,e] at eq
  · intro l _ u _ e f
    simp [pick] at e f
    exact e.1.trans f.1.symm
  · intro l hl u hu
    obtain ⟨y,hy,ry,ay,gy⟩ := everyIncoming tr t (some (ports.H l)) ⟨u,hu⟩ ⟨h,hh⟩
    refine ⟨t,y,hy,?_,ry,congrArg Fin.val ay,congrArg Fin.val gy,?_⟩
    · rw [phaseStep tr z hz (t+1) y hy]
      congr 1
      omega
    · have eq := forced tr ports (j:=j) hi hl one (fun v hv => (my t v hv).mp) hy ry
      by_cases e : l=i <;> simpa [pick,e] using eq


/-- Every backup is retained by the very same input table.
    The two column descriptions and the P/Q ports concern local row
    formats. They must be valid on every subfamily of retained rows. -/
theorem requiredRecords (A : Restriction R Z) (I : Input R Z L) (hm : 2 ≤ m)
    (om : m%2=1) (on' : n%2=1) (co : Nat.gcd m n = 1)
    (X : ∀ V, (∀ t x, V t x → I.kept x) → Column A V m)
    (Y : ∀ V, (∀ t x, V t x → I.kept x) → Column A V n)
    (ports : ∀ V h, Ports (X V h) (Y V h))
    (safe : Free (model (setup A I))) :
    ∃ (V : Nat → Slip R Z L → Prop) (h : ∀ t x, V t x → I.kept x),
      Trace A V ∧ ∀ s k a g, s < 4 → k < m → a < 3 → g < 3 →
      let p := ports V h
      let S := stock (fun _ => I.kept) p.H p.P p.Q
      S s k a g none ∧ ∀ j < n, S s k a g (some j) := by
  obtain ⟨b,r,good⟩ := safe
  let d := deploy b (fun t => r (id t))
  let V := reached id A I d
  have h (t : Nat) (x : Slip R Z L) (hx : V t x) : I.kept x := by
    obtain ⟨u,k,_,rfl⟩ := hx
    exact (d u k).1.property
  have tr : Trace A V := traceOfSound A I (p := fun t => (r (id t)).program) good
  refine ⟨V,h,tr,?_⟩
  intro s k a g hs hk ha hg
  let p := ports V h
  have lift (o : Option Nat) (present : stock V p.H p.P p.Q s k a g o) :
      stock (fun _ => I.kept) p.H p.P p.Q s k a g o := by
    obtain ⟨t,y,hy,w⟩ := present
    exact ⟨t,y,h _ _ hy,w⟩
  obtain ⟨first,rest⟩ := backups tr p hm om on' co s k a g hs hk ha hg
  exact ⟨lift none first,fun j hj => lift _ (rest j hj)⟩

end RAMSync
#print axioms RAMSync.opposite
#print axioms RAMSync.relation
#print axioms RAMSync.sameRecord
#print axioms RAMSync.synchronized
#print axioms RAMSync.moves
#print axioms RAMSync.forwardOnly
#print axioms RAMSync.separate
#print axioms RAMSync.slots
#print axioms RAMSync.toSlot
#print axioms RAMSync.everyIncoming
#print axioms RAMSync.traceByClock
#print axioms RAMSync.traceOfSound
#print axioms RAMSync.uniqueTag
#print axioms RAMSync.columnStep
#print axioms RAMSync.recurrence
#print axioms RAMSync.oneMarker
#print axioms RAMSync.marker
#print axioms RAMSync.returnDivides
#print axioms RAMSync.periodNecessity
#print axioms RAMSync.forced
#print axioms RAMSync.backups
#print axioms RAMSync.requiredRecords

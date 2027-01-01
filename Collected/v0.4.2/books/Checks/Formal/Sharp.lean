import Service
import Ledger
import DayTrim

/-!
E.3, dateless sharpness.  For every d ≥ 10 build the pentagon
on d classes. The raw rows of class i are (i,false) and (i,true),
respectively the cheap and expensive row. The proof uses actual
occupied bits, the service's probe trees and the ledger's original
winner requirement. All projection caps are loose. The physical
preassignment can be the same on every row (for instance empty).
-/
namespace RAMPentagon
open RAMService RAMCalendar
abbrev G := Fin 5
abbrev Row (d : Nat) := Fin d × Bool

def Adj (a b : G) : Prop := b = a+1 ∨ a = b+1
instance (a b : G) : Decidable (Adj a b) := by unfold Adj; infer_instance

private theorem symm : ∀ a b : G, Adj a b → Adj b a := by decide
private theorem irref : ∀ a : G, ¬ Adj a a := by decide
private theorem indep : ∀ a b c : G, Adj c a → Adj c b → ¬ Adj a b := by decide
private theorem diff : ∀ a b : G, a ≠ b → ∃ c, Adj a c ∧ ¬ Adj b c := by
  intro a b ne
  apply Classical.byContradiction
  intro none
  have no := fun c h => none ⟨c,h⟩
  exact (by decide : ∀ p q : G, p ≠ q → ¬ (∀ c, ¬ (Adj p c ∧ ¬ Adj q c))) a b ne no
private theorem walk4 : ∀ a b : G,
    ∃ x y z, Adj a x ∧ Adj x y ∧ Adj y z ∧ Adj z b := by
  intro a b
  apply Classical.byContradiction
  intro none
  have no := fun x y z h => none ⟨x,y,z,h⟩
  exact (by decide : ∀ p q : G, ¬ (∀ x y z, ¬ (Adj p x ∧ Adj x y ∧ Adj y z ∧ Adj z q))) a b no
private theorem labels : ∀ a : G, a ≠ a+1 ∧ a ≠ a+2 ∧ a+1 ≠ a+2 := by decide

variable {d : Nat}
def group (i : Fin d) : G := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
def first (hd : 10 ≤ d) (g : G) : Fin d := ⟨g.val, by omega⟩
def second (hd : 10 ≤ d) (g : G) : Fin d := ⟨g.val+5, by omega⟩

@[simp] private theorem groupF (hd : 10 ≤ d) (g : G) : group (first hd g) = g :=
  Fin.ext (Nat.mod_eq_of_lt g.isLt)
@[simp] private theorem groupS (hd : 10 ≤ d) (g : G) : group (second hd g) = g := by
  apply Fin.ext
  simp only [group, second]
  omega

def left (x : Row d) : G :=
  if x.2 then group x.1 else group x.1 + (if x.1.val < 5 then 1 else 2)

private theorem left_ne (i : Fin d) : left (i,false) ≠ group i := by
  simp only [left, Bool.false_eq_true, ↓reduceIte]
  split
  · exact (labels _).1.symm
  · exact (labels _).2.1.symm

/-- Redundant codes (reversed pairs, invalid pairs or unused exclusions)
    duplicate an existing name or the empty ban. -/
inductive Mark (d : Nat)
  | own (i : Fin d)
  | pair (i j : Fin d)
  | force (g : G) (j : Fin d)

def bit (i : Fin d) : Mark d → Bool
  | .own j => decide (i = j)
  | .pair j k => decide (¬ Adj (group j) (group k) ∧ (i = j ∨ i = k))
  | .force g j => decide (Adj g (group j) ∧ Adj g (group i) ∧ i ≠ j)

def clear (i : Fin d) (u : Option (Mark d)) := ∀ z, u = some z → bit i z = false
def apart (i j : Fin d) := ∀ z, bit i z = true → bit j z = false

theorem distinguish (i j : Fin d) : bit i = bit j ↔ i = j := by
  constructor
  · intro eq
    have h := congrFun eq (.own i)
    simpa [bit, eq_comm] using h
  · rintro rfl; rfl

theorem compatible (i j : Fin d) : apart i j ↔ Adj (group i) (group j) := by
  constructor
  · intro h
    by_cases a : Adj (group i) (group j)
    · exact a
    · have f := h (.pair i j) (by simp [bit, a])
      simp [bit, a] at f
  · intro a z hi
    apply Bool.eq_false_iff.mpr
    intro hj
    cases z with
    | own k =>
      simp only [bit, decide_eq_true_eq] at hi hj
      exact irref _ (by rw [hi,hj] at a; exact a)
    | pair k l =>
      simp only [bit, decide_eq_true_eq] at hi hj
      obtain ⟨na, h⟩ := hi
      rcases h with h|h <;> rcases hj.2 with e|e <;> rw [h, e] at a
      · exact irref _ a
      · exact na a
      · exact na (symm _ _ a)
      · exact irref _ a
    | force g k =>
      simp only [bit, decide_eq_true_eq] at hi hj
      exact indep _ _ g hi.2.1 hj.2.1 a

theorem target (g : G) (i j : Fin d) (hi : Adj g (group i)) (hj : Adj g (group j))
    (ok : clear j (some (.force g i))) : j = i := by
  have h := ok _ rfl
  by_cases e : j = i
  · exact e
  · simp [bit, hi, hj, e] at h

private theorem different (hd : 10 ≤ d) (g : G) (i : Fin d) :
    ∃ j, group j = g ∧ j ≠ i := by
  by_cases h : first hd g = i
  · refine ⟨second hd g, groupS hd g, ?_⟩
    rw [← h]
    simp only [first, second, ne_eq, Fin.mk.injEq]
    omega
  · exact ⟨first hd g, groupF hd g, h⟩

/-- A legal continuation exists even after an arbitrary one-name ban. -/
theorem escape (hd : 10 ≤ d) (g : G) (u : Option (Mark d)) :
    ∃ i, Adj g (group i) ∧ clear i u := by
  have plus : Adj g (g+1) := Or.inl rfl
  have minus : Adj g (g+4) := (by decide : ∀ a : G, Adj a (a+4)) g
  have ne : g + 1 ≠ g + 4 := (by decide : ∀ a : G, a+1 ≠ a+4) g
  cases u with
  | none => exact ⟨first hd (g+1), by simpa using plus, by simp [clear]⟩
  | some z =>
    suffices ∃ i, Adj g (group i) ∧ bit i z = false by simpa [clear] using this
    cases z with
    | own i =>
      obtain ⟨j,e,h⟩ := different hd (g+1) i
      exact ⟨j, e ▸ plus, by simp [bit,h]⟩
    | pair i j =>
      obtain ⟨x,ex,hx⟩ := different hd (g+1) i
      by_cases eq : x = j
      · obtain ⟨y,ey,hy⟩ := different hd (g+4) i
        have f : y ≠ j := fun h => ne (ex.symm.trans ((congrArg group (eq.trans h.symm)).trans ey))
        exact ⟨y, ey ▸ minus, by simp [bit,hy,f]⟩
      · exact ⟨x, ex ▸ plus, by simp [bit,hx,eq]⟩
    | force k i =>
      by_cases eq : g = k
      · subst k
        by_cases hi : Adj g (group i)
        · exact ⟨i, hi, by simp [bit]⟩
        · exact ⟨first hd (g+1), by simpa using plus, by simp [bit,hi]⟩
      · obtain ⟨a,yes,no⟩ := diff g k eq
        exact ⟨first hd a, by simpa using yes, by simp [bit,no]⟩


private theorem inRange (i : Fin d) : i ∈ List.finRange d := by
  have h : i.val < (List.finRange d).length := by simp
  have eq : (List.finRange d)[i.val] = i := by rw [List.getElem_finRange]; rfl
  exact eq ▸ List.getElem_mem h

private theorem ndMap {A B : Type} {l : List A} (nd : l.Nodup)
    (f : A → B) (inj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (inj _ _ eq)) nd)

private theorem uniqueRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_, ndMap ih _ (fun _ _ => Fin.succ_inj.mp)⟩
    intro h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero x e

def menu (n : Nat) : List (Row n) :=
  ((List.finRange n).map fun i => (i,false)) ++ ((List.finRange n).map fun i => (i,true))

theorem size (n : Nat) : (menu n).length = 2*n := by simp [menu, Nat.two_mul]

theorem unique (n : Nat) : (menu n).Nodup := by
  refine List.pairwise_append.mpr ⟨ndMap (uniqueRange n) _ (fun _ _ e => congrArg Prod.fst e),
    ndMap (uniqueRange n) _ (fun _ _ e => congrArg Prod.fst e), ?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  simp

theorem member (x : Row d) : x ∈ menu d := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [menu, inRange]

/-- All original rows may be yesterday. -/
abbrev Query (n : Nat) := Option (Row n) × Option (Mark n)
def feasible (q : Query d) (j : Fin d) : Prop :=
  (∀ x, q.1 = some x → apart x.1 j) ∧ clear j q.2
noncomputable def test (q : Query d) (j : Fin d) : Bool := by
  classical
  exact decide (feasible q j)
private theorem pass (q : Query d) (j : Fin d) : test q j = true ↔ feasible q j := by
  classical
  exact decide_eq_true_eq (p := feasible q j) |>.to_iff

def price (x : Row d) : Int := if x.2 then 2 else 1

def Books (xs : List (Row d)) (w : Row d → Nat) : Prop :=
  RAMLedger.Accounts (menu d) xs (fun _ => 1) w price Prod.fst test

theorem fullBooks (hd : 10 ≤ d) : Books (menu d) (fun _ => 1) :=
  RAMLedger.menu_accounts _ _ _ _ _ (List.length_pos_iff.mp (by rw [size]; omega))
    (unique d) (by simp)

/-- This uses the original-winner clause only. The same lower bound
    therefore holds regardless of the permitted positive weight domain. -/
theorem mustCheap (hd : 10 ≤ d) {xs : List (Row d)}
    (winner : ∀ q : Query d, ∀ r ∈ menu d, test q r.1 = true →
      ∃ x ∈ xs, RAMLedger.Wins (menu d) price (test q ∘ Prod.fst) x)
    (i : Fin d) : (i,false) ∈ xs := by
  let y := first hd (group i + 1)
  have a : Adj (group y) (group i) := by
    rw [show group y = _ from groupF hd (group i + 1)]
    exact Or.inr rfl
  let q : Query d := (some (y,false), some (.force (group y) i))
  have good : test q i = true := by
    apply (pass _ _).mpr
    constructor
    · intro x hx
      have e : x = (y,false) := Option.some.inj hx.symm
      subst x
      exact (compatible _ _).mpr a
    · intro z ez
      have e : z = .force (group y) i := Option.some.inj ez.symm
      subst z
      simp [bit]
  obtain ⟨⟨j,b⟩,mem,_,ok,minimal⟩ := winner q (i,false) (member _) good
  have valid := (pass q j).mp ok
  have aj := (compatible _ _).mp (valid.1 (y,false) rfl)
  have eq := target (group y) i j a aj valid.2
  subst j
  have cheap := minimal (i,false) (member _) good
  cases b
  · exact mem
  · simp [price] at cheap

def setup (xs : List (Row d)) (sample : Row d) (mem : sample ∈ xs) : Setup where
  Row := Row d
  Name := Mark d
  Left := G
  Right := Row d
  left := left
  right := id
  bit x := bit x.1
  kept x := x ∈ xs
  sample := sample
  hasSample := mem
  k := 1
  l₁ := 5
  l₂ := 1
  positiveK := by decide
  positiveL := by decide
  positiveR := by decide
  f := 0
  s := d-1

private theorem onto (f : G → G) (inj : ∀ x y, f x = f y → x = y) (a : G) :
    ∃ x, f x = a := by
  apply Classical.byContradiction
  intro absent
  have more : (a :: (List.finRange 5).map f).Nodup := List.nodup_cons.mpr
    ⟨fun h => by obtain ⟨i,_,e⟩ := List.mem_map.mp h; exact absent ⟨i,e⟩,
     ndMap (uniqueRange 5) _ inj⟩
  have bound := DayTrim.nodupBound (ys := List.finRange 5) more (fun i _ => inRange i)
  simp at bound

/-- Five disjoint nonempty sets of actual left symbols force one
    symbol per group. Both cheap offsets are present in each group. -/
theorem leftForced (hd : 10 ≤ d) (pick : Fin d → Bool)
    (disjoint : ∀ i j, left (i,pick i) = left (j,pick j) → group i = group j)
    (i : Fin d) : pick i = true := by
  let f (g : G) := left (first hd g, pick (first hd g))
  have inj : ∀ x y, f x = f y → x = y := by
    intro x y eq
    simpa using disjoint (first hd x) (first hd y) eq
  have same (j : Fin d) : left (j,pick j) = f (group j) := by
    obtain ⟨x,ex⟩ := onto f inj (left (j,pick j))
    have e := disjoint (first hd x) j ex
    rw [groupF] at e
    rw [← e]; exact ex.symm
  have fixed (g : G) : f g = g := by
    have hf := same (first hd g)
    have hs := same (second hd g)
    have lt : (first hd g).val < 5 := g.isLt
    have ge : ¬ (second hd g).val < 5 := by simp [second]
    cases a : pick (first hd g) <;> cases b : pick (second hd g) <;>
      simp only [left, groupF, groupS, lt, ge, a, b, Bool.false_eq_true, ↓reduceIte] at hf hs
    · exact False.elim ((labels g).2.2 (hf.trans hs.symm))
    · exact hs.symm
    · exact hf.symm
    · exact hf.symm
  have hi := (same i).trans (fixed _)
  cases e : pick i with
  | false => rw [e] at hi; exact False.elim (left_ne i hi)
  | true => rfl


private theorem depthZero {A X Q : Type} (f : X → Q → Bool)
    (t : RAMProbe.Tree Q A) (h : RAMProbe.depth t ≤ 0) (x y : X) :
    RAMProbe.run f x t = RAMProbe.run f y t := by
  cases t with
  | leaf => rfl
  | ask => simp [RAMProbe.depth] at h

/-- A self-loop on any deployed table forces every expensive row.
    Neither the archive test nor the static weights enter this direction. -/
theorem mustDear (hd : 10 ≤ d) {xs : List (Row d)} {r : Row d} (mem : r ∈ xs)
    (run : Feasible (model (setup xs r mem)) Forever (fun _ => 0))
    (i : Fin d) : (i,true) ∈ xs := by
  let S := setup xs r mem
  obtain ⟨I,loop⟩ := (dateless_iff_loop (model S)).mp run
  obtain ⟨v,_,p,_,sel⟩ := (edgeSpecification S I I).mp loop
  let active (j : Fin d) := ∃ c : Kind S, I c ∧ c.val = bit j
  let reply (g : G) (u : Option (Mark d)) : Kind S :=
    RAMProbe.run S.bit r (p.fast (⟨0,S.positiveK⟩,p.L g,⟨0,S.positiveR⟩) u).val
  have step (j : Fin d) (hj : active j) :
      ∃ b : Bool, (j,b) ∈ xs ∧ ∀ u, ∃ k, active k ∧ Adj (group j) (group k) ∧
        clear k u ∧ (reply (left (j,b)) u).val = bit k := by
    obtain ⟨c,hc,e⟩ := hj
    obtain ⟨⟨⟨⟨l,b⟩,mb⟩,priv⟩,eq,_,ans⟩ := sel c hc
    have sym : bit l = bit j := (congrArg Subtype.val eq).trans e
    have lj := (distinguish _ _).mp sym
    subst l
    refine ⟨b,mb,?_⟩
    intro u
    let ticket : Ticket S := (⟨(j,b),mb⟩,priv)
    let c' := morning S p ticket u
    obtain ⟨⟨k,y⟩,_,ek⟩ := c'.property
    change bit k = c'.val at ek
    obtain ⟨av,fo,inc⟩ := ans u
    have single (t : Fin 1) : t = 0 := Fin.ext (by omega)
    have key : encode S p (j,b) priv =
        (⟨0,S.positiveK⟩,p.L (left (j,b)),⟨0,S.positiveR⟩) :=
      Prod.ext (single priv) (Prod.ext rfl (single _))
    have re : reply (left (j,b)) u = c' := by
      change _ = RAMProbe.run S.bit (j,b) (p.fast (encode S p (j,b) priv) u).val
      rw [key]
      exact depthZero S.bit _ (p.fast _ _).property _ _
    refine ⟨k,⟨c',inc,ek.symm⟩,(compatible _ _).mp ?_,?_,?_⟩
    · intro z hz
      rw [ek]
      exact fo z hz
    · intro z hz
      rw [ek]
      exact av z hz
    · rw [re]; exact ek.symm
  have expand (j k : Fin d) (hj : active j) (a : Adj (group j) (group k)) : active k := by
    obtain ⟨b,_,hb⟩ := step j hj
    obtain ⟨l,hl,al,clearL,_⟩ := hb (some (.force (group j) k))
    exact (target _ _ _ a al clearL) ▸ hl
  obtain ⟨c,hc,_⟩ := v none
  obtain ⟨⟨base,b⟩,_,e⟩ := c.property
  have start : active base := ⟨c,hc,e.symm⟩
  have allActive (j : Fin d) : active j := by
    obtain ⟨x,y,z,ax,ay,az,aj⟩ := walk4 (group base) (group j)
    have hx := expand base (first hd x) start (by simpa using ax)
    have hy := expand _ (first hd y) hx (by simpa using ay)
    have hz := expand _ (first hd z) hy (by simpa using az)
    exact expand _ _ hz (by simpa using aj)
  obtain ⟨pick,hpick⟩ := Classical.skolem.mp (fun j => step j (allActive j))
  have sep (j k : Fin d) (eq : left (j,pick j) = left (k,pick k)) :
      group j = group k := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,a,n⟩ := diff _ _ ne
    let dest := first hd x
    have ad : Adj (group j) (group dest) := by simpa [dest] using a
    let u := some (Mark.force (group j) dest)
    obtain ⟨l,_,al,ok,re⟩ := (hpick j).2 u
    obtain ⟨m,_,am,_,re'⟩ := (hpick k).2 u
    rw [eq] at re
    have lm := (distinguish _ _).mp (re.symm.trans re')
    have ld := target _ _ _ ad al ok
    rw [← lm,ld] at am
    exact n (by simpa [dest] using am)
  have h := (hpick i).1
  rwa [leftForced hd pick sep i] at h


/-- The archive first identifies the class by private-name probes.
    At a leaf the class and the raw left symbol determine its price tag. -/
def recover (g : G) (i : Fin d) : Row d := (i,decide (g = group i))

theorem decode (x : Row d) : recover (left x) x.1 = x := by
  rcases x with ⟨i,b⟩
  cases b
  · simp [recover, left_ne]
  · simp [recover, left]

def archiveTree (fallback : Fin d) (g : G) : List (Fin d) → RAMProbe.Tree (Mark d) (Row d)
  | [] => .leaf (recover g fallback)
  | i :: rest => if rest = [] then .leaf (recover g i) else
      .ask (.own i) (archiveTree fallback g rest) (.leaf (recover g i))

theorem archiveBudget (fallback : Fin d) (g : G) (l : List (Fin d)) :
    RAMProbe.depth (archiveTree fallback g l) ≤ l.length - 1 := by
  induction l with
  | nil => simp [archiveTree,RAMProbe.depth]
  | cons i t ih =>
    rw [archiveTree]
    split
    · simp [RAMProbe.depth]
    · next ne =>
      have h := List.length_pos_iff.mpr ne
      simp only [RAMProbe.depth,List.length_cons]
      omega

theorem archiveWorks (fallback : Fin d) (l : List (Fin d)) (x : Row d)
    (mem : x.1 ∈ l) :
    RAMProbe.run (fun y : Row d => bit y.1) x (archiveTree fallback (left x) l) = x := by
  induction l with
  | nil => simp at mem
  | cons i t ih =>
    rw [archiveTree]
    by_cases hit : x.1 = i
    · subst i
      split <;> simp [RAMProbe.run,bit,decode]
    · have rest := (List.mem_cons.mp mem).resolve_left hit
      have ne := List.ne_nil_of_mem rest
      simp [ne,RAMProbe.run,bit,hit,ih rest]

/-- The full menu has a stationary program. All IDs, even the cheap
    rows that are never dispatched, pass the slow-reader test. -/
theorem fullLoop (hd : 10 ≤ d) (r : Row d) :
    Feasible (model (setup (menu d) r (member r))) Forever (fun _ => 0) := by
  let S := setup (menu d) r (member r)
  let cls (i : Fin d) : Kind S := ⟨bit i, (i,true), member _, rfl⟩
  obtain ⟨next,legal⟩ := Classical.skolem.mp (fun g => Classical.skolem.mp (escape hd g))
  let program : Program S := {
    L := id
    R := fun _ => ⟨0,S.positiveR⟩
    permit := fun _ _ => True
    slow := fun k => ⟨archiveTree r.1 k.2.1 (List.finRange d),
      by simpa only [List.length_finRange] using archiveBudget r.1 k.2.1 (List.finRange d)⟩
    fast := fun k u => ⟨.leaf (cls (next k.2.1 u)), Nat.le_refl _⟩ }
  let I : Kind S → Prop := fun _ => True
  have v : ∀ u, ∃ c, I c ∧ avoids S c u :=
    fun u => ⟨cls (next 0 u), trivial, (legal 0 u).2⟩
  apply (dateless_iff_loop (model S)).mpr
  refine ⟨I,(edgeSpecification S I I).mpr ⟨v,v,program,?_,?_⟩⟩
  · refine ⟨fun _ => ⟨⟨0,S.positiveK⟩,trivial⟩, ?_⟩
    intro x _ _
    exact archiveWorks r.1 (List.finRange d) x (inRange _)
  · intro c _
    obtain ⟨⟨i,b⟩,_,e⟩ := c.property
    let t : Ticket S := (⟨(i,true), member _⟩,⟨0,S.positiveK⟩)
    refine ⟨t, Subtype.ext e, trivial, ?_⟩
    intro u
    exact ⟨(legal (group i) u).2, (compatible _ _).mpr (legal (group i) u).1, trivial⟩

def Deploy (xs : List (Row d)) : Prop :=
  ∃ (w : Row d → Nat) (r : Row d) (mem : r ∈ xs), Books xs w ∧
    Feasible (model (setup xs r mem)) Forever (fun _ => 0)

/-- The full menu deploys. Conversely, every deployment contains
    every original ID. The count is independent of row order. -/
theorem datelessSharp (hd : 10 ≤ d) :
    Deploy (menu d) ∧ (menu d).length = 2*d ∧
    ∀ xs : List (Row d), Deploy xs → (∀ x, x ∈ xs) ∧ xs.length = 2*d := by
  let r := (first hd 0,true)
  refine ⟨⟨fun _ => 1,r,member r,fullBooks hd,fullLoop hd r⟩,size d,?_⟩
  rintro xs ⟨w,s,mem,a,run⟩
  have incl (x : Row d) : x ∈ xs := by
    rcases x with ⟨i,b⟩
    cases b
    · exact mustCheap hd a.witness i
    · exact mustDear hd mem run i
  have lower := DayTrim.nodupBound (ys := xs) (unique d) (fun x _ => incl x)
  have upper := DayTrim.nodupBound (ys := menu d) a.nodup (fun x _ => member x)
  exact ⟨incl,(Nat.le_antisymm upper lower).trans (size d)⟩

end RAMPentagon
#print axioms RAMPentagon.distinguish
#print axioms RAMPentagon.compatible
#print axioms RAMPentagon.target
#print axioms RAMPentagon.escape
#print axioms RAMPentagon.size
#print axioms RAMPentagon.unique
#print axioms RAMPentagon.member
#print axioms RAMPentagon.fullBooks
#print axioms RAMPentagon.mustCheap
#print axioms RAMPentagon.leftForced
#print axioms RAMPentagon.mustDear
#print axioms RAMPentagon.decode
#print axioms RAMPentagon.archiveBudget
#print axioms RAMPentagon.archiveWorks
#print axioms RAMPentagon.fullLoop
#print axioms RAMPentagon.datelessSharp

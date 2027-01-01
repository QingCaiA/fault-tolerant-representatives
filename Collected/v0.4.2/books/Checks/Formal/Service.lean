import Calendar
import Observation

/-! Concrete two-station instance of the E.2 calendar model.
    Row ranges over every original ID, including unselected IDs.
    bit r z tests a name in row r. Only kept types may be returned.
    The private sender may select any permitted write for that ID.
    Every allowed write must decode under injection, even off the play path.
    No executable compiler from a JSON document is assumed here. -/
namespace RAMService
open RAMCalendar
structure Setup where
  Row : Type
  Name : Type
  Left : Type
  Right : Type
  left : Row → Left
  right : Row → Right
  bit : Row → Name → Bool
  kept : Row → Prop
  sample : Row
  hasSample : kept sample
  k : Nat
  l₁ : Nat
  l₂ : Nat
  positiveK : 0 < k
  positiveL : 0 < l₁
  positiveR : 0 < l₂
  f : Nat
  s : Nat

variable (S : Setup)
abbrev Kind := {w : S.Name → Bool // ∃ x, S.kept x ∧ S.bit x = w}
abbrev Ticket := {x : S.Row // S.kept x} × Fin S.k
abbrev Key := Fin S.k × Fin S.l₁ × Fin S.l₂
abbrev Ban := Option S.Name
abbrev Reader (A : Type) (n : Nat) :=
  {t : RAMProbe.Tree S.Name A // RAMProbe.depth t ≤ n}

def kind (t : Ticket S) : Kind S := ⟨S.bit t.1.val, t.1.val, t.1.property, rfl⟩
def avoids (c : Kind S) (u : Ban S) : Prop :=
  ∀ z, u = some z → c.val z = false
def follows (x y : Kind S) : Prop :=
  ∀ z, x.val z = true → y.val z = false

structure Program where
  L : S.Left → Fin S.l₁
  R : S.Right → Fin S.l₂
  permit : S.Row → Fin S.k → Prop
  slow : Key S → Reader S S.Row S.s
  fast : Key S → Ban S → Reader S (Kind S) S.f

def encode (p : Program S) (x : S.Row) (z : Fin S.k) : Key S :=
  (z, p.L (S.left x), p.R (S.right x))

def archived (p : Program S) : Prop :=
  (∀ x, ∃ z, p.permit x z) ∧
  ∀ x z, p.permit x z → RAMProbe.run S.bit x (p.slow (encode S p x z)).val = x

def morning (p : Program S) (t : Ticket S) (u : Ban S) : Kind S :=
  RAMProbe.run S.bit t.1.val (p.fast (encode S p t.1.val t.2) u).val

private theorem congruent {A : Type} (t : RAMProbe.Tree S.Name A) {x y : S.Row}
    (bits : S.bit x = S.bit y) :
    RAMProbe.run S.bit x t = RAMProbe.run S.bit y t := by
  induction t with
  | leaf => rfl
  | ask q no yes a b => simp only [RAMProbe.run,bits,a,b]

theorem originalUnique {p : Program S} (ok : archived S p)
    {x y : S.Row} {r t : Fin S.k} (hx : p.permit x r) (hy : p.permit y t)
    (key : encode S p x r = encode S p y t) (bits : S.bit x = S.bit y) : x = y := by
  have a := ok.2 x r hx
  rw [key,congruent S _ bits] at a
  exact a.symm.trans (ok.2 y t hy)

theorem commonReply (p : Program S) (x y : Ticket S) (u : Ban S)
    (key : encode S p x.1.val x.2 = encode S p y.1.val y.2)
    (bits : S.bit x.1.val = S.bit y.1.val) :
    morning S p x u = morning S p y u := by
  unfold morning
  rw [key]
  exact congruent S _ bits

private def initial : Ticket S := (⟨S.sample,S.hasSample⟩,⟨0,S.positiveK⟩)
private def raw : Program S where
  L := fun _ => ⟨0,S.positiveL⟩
  R := fun _ => ⟨0,S.positiveR⟩
  permit := fun _ _ => True
  slow := fun _ => ⟨.leaf S.sample,Nat.zero_le _⟩
  fast := fun _ _ => ⟨.leaf (kind S (initial S)),Nat.zero_le _⟩

private noncomputable def spare (c : Kind S) : {t : Ticket S // kind S t = c} :=
  let r := Classical.choose c.property
  let spec := Classical.choose_spec c.property
  ⟨(⟨r,spec.1⟩,⟨0,S.positiveK⟩),Subtype.ext spec.2⟩

noncomputable def model : Model where
  C := Kind S
  U := Ban S
  T := Ticket S
  P := Program S
  emptyBan := none
  raw := raw S
  kind := kind S
  spare := spare S
  avoids := avoids S
  follows := follows S
  archived := archived S
  uses := fun p t => p.permit t.1.val t.2
  read := morning S

/-- Unfolding an edge makes explicit that the whole archive and all sources
    must share one pair of station functions and the same private alphabet. -/
theorem edgeSpecification (I J : Kind S → Prop) :
    Edge (model S) I J ↔
      (∀ u, ∃ c, I c ∧ avoids S c u) ∧
      (∀ u, ∃ c, J c ∧ avoids S c u) ∧
      ∃ p : Program S, archived S p ∧
        ∀ c, I c → ∃ t : Ticket S, kind S t = c ∧ p.permit t.1.val t.2 ∧
          ∀ u, avoids S (morning S p t u) u ∧
            follows S (kind S t) (morning S p t u) ∧ J (morning S p t u) := Iff.rfl

theorem periodTest {p : Nat} (hp : 0 < p) :
    (∃ (a : Nat → Program S) (d : Ban S → List (Ban S) → Ticket S),
      Sound (model S) Forever (fun n => a (n % p)) d) ↔ Closed (model S) p :=
  (normalize_periodic (model S) hp).trans (periodic_iff_closed (model S) hp)

theorem arbitraryTest {cs : List (Kind S)} (cover : ∀ c, c ∈ cs) :
    (∃ (a : Nat → Program S) (d : Ban S → List (Ban S) → Ticket S),
      Sound (model S) Forever a d) ↔ ∃ p, Cycle (model S) p :=
  (normalize_dates (M := model S) (onNight := Forever) (fun _ _ => trivial)).trans
    (free_iff_cycle cover)

end RAMService
#print axioms RAMService.originalUnique
#print axioms RAMService.commonReply
#print axioms RAMService.edgeSpecification
#print axioms RAMService.periodTest
#print axioms RAMService.arbitraryTest

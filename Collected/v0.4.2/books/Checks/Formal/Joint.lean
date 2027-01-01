import TableBound
import Ledger

/-!
  E.3: one subtable, one redistribution and a whole family of transition
  witnesses. The inputs are a deployed table, its frozen matching and
  already verified one-night programs (RAMTable.Valid). This uses the
  actual output of the row bound. Accounting cannot introduce new rows.
-/
namespace RAMJoint

open RAMTable RAMLedger
variable {R W Q V E K P I : Type} {T : Table R W}
variable {A : V → Type} {limit : Nat} {cap : V → Nat}
variable {proj : (v : V) → R → A v} {pin : R → E → Prop} {M : E → Prop}
variable {test : Q → W → Bool} {base wt : R → Nat}
variable [DecidableEq R] [DecidableEq W] [∀ v, DecidableEq (A v)]

structure Certified (T : Table R W) (F : I → Edge R W K P) (ys : List R)
    (base : R → Nat) (test : Q → W → Bool) (limit : Nat) (cap : V → Nat)
    (proj : (v : V) → R → A v) (pin : R → E → Prop) (M : E → Prop) : Prop where
  reduced : Reduction T F ys
  fit : Within ys limit cap proj pin M
  assigned : ∃ w, Accounts T.raw ys base w T.cost T.bitmap test

theorem combine {ys : List R} {F : I → Edge R W K P}
    (audit : Accounts T.raw T.old base wt T.cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M)
    (r : Reduction T F ys) :
    Certified T F ys base test limit cap proj pin M :=
  ⟨r, within_subtable fit r.sub, ⟨_,trim_accounts audit r.sub r.cheapest⟩⟩

theorem jointPeriod {p : Nat} {F : Fin p → Edge R W K P}
    (audit : Accounts T.raw T.old base wt T.cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M)
    (ok : ∀ i, Valid T T.old (F i)) :
    ∃ ys : List R, ys.length ≤ T.d * min T.d (p+1) ∧
      Certified T F ys base test limit cap proj pin M := by
  obtain ⟨ys, _, bound, red⟩ := periodBound ok
  exact ⟨ys,bound,combine audit fit red⟩

theorem jointNoDate {e : Edge R W K P}
    (audit : Accounts T.raw T.old base wt T.cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M)
    (ok : Valid T T.old e) :
    ∃ ys : List R, ys.length ≤ min (2*T.d) (T.d^2) ∧
      Certified T (fun _ : Fin 1 => e) ys base test limit cap proj pin M := by
  obtain ⟨ys, bound, red⟩ := noDateBound ok
  exact ⟨ys,bound,combine audit fit red⟩

/-- Both identifiers and weights can be fixed before specifying the edge family. -/
theorem jointSquare (T : Table R W)
    (audit : Accounts T.raw T.old base wt T.cost T.bitmap test)
    (fit : Within T.old limit cap proj pin M) :
    ∃ ys : List R, ∃ newWt : R → Nat, ys.length ≤ T.d^2 ∧
      Within ys limit cap proj pin M ∧
      Accounts T.raw ys base newWt T.cost T.bitmap test ∧
      ∀ {J A' B : Type} (F : J → Edge R W A' B),
        (∀ i, Valid T T.old (F i)) → Reduction T F ys := by
  obtain ⟨ys,_,bound,allEdges⟩ := squareBound T
  have red := allEdges (fun j : Empty => (j.elim : Edge R W Unit Unit))
    (fun j => j.elim)
  exact ⟨ys,_,bound,within_subtable fit red.sub,trim_accounts audit red.sub red.cheapest,allEdges⟩

end RAMJoint
#print axioms RAMJoint.combine
#print axioms RAMJoint.jointPeriod
#print axioms RAMJoint.jointNoDate
#print axioms RAMJoint.jointSquare

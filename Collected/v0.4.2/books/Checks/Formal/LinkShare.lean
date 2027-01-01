import LinkPlan
import ScaleJoint

/-!
E.3 with rational prices and weights. The ledger uses a single equal
share per retained class. The calendar runs on exactly those rows.
No predicate about abstract table edges is an input to these bounds.
-/
namespace RAMRational
open RAMLink RAMService RAMCalendar RAMPlan RAMShare RAMScale RAMLedger
variable {S : Setup} {V E Q : Type} {A : V → Type} [∀ v, DecidableEq (A v)]
variable {limit : Nat} {cap : V → Nat} {proj : (v : V) → S.Row → A v}
variable {pin : S.Row → E → Prop} {matching : E → Prop}
variable {base w : S.Row → Mass} {cost : S.Row → Price} {test : Q → Bits S → Bool}

/-- Install the supplied rational cost schedule at a common scale. -/
def quote (M : Menu S) (c : S.Row → Price) : Menu S :=
  {M with cost := scaledCost M.raw c}

theorem period (M : Menu S) {p : Nat} (hp : 0 < p)
    (a : AccountsQ M.raw M.old base w cost S.bit test)
    (fit : Within M.old limit cap proj pin matching)
    (win : Periodic (model S) p) :
    ∃ C : Cut (quote M cost), ∃ v,
      C.rows.length ≤ min (M.table.d * min M.table.d (p+1)) (symbolBound M) ∧
      C.rows.length ≤ M.table.D * min M.table.D (p+1) ∧
      StaticQ M.table C.rows base w v cost test limit cap proj pin matching ∧
      Periodic (model C.game) p := by
  classical
  obtain ⟨B, walk, back⟩ := (periodic_iff_closed _ hp).mp win
  let codes := fun i : Fin p => Classical.choice (compile (quote M cost) (walk.2 i.val i.isLt))
  let F := fun i => (codes i).step
  obtain ⟨ys, b, d, r⟩ := RAMTable.periodBound (S := (quote M cost).table) (F := F)
    (fun i => (codes i).valid)
  obtain ⟨v, ledger⟩ := RAMShare.attach (T := M.table) a fit r
  let C := fromReduction (M := quote M cost) r
  refine ⟨C, v, r.threeSymbols ⟨0,hp⟩ d, b, ledger,
    (periodic_iff_closed _ hp).mpr ⟨fun i => C.node (B i),
      ⟨C.vertex walk.1, ?_⟩, congrArg C.node back⟩⟩
  intro i hi
  exact restoreFamily (B := fun i : Fin p => B i.val) (D := fun i => B (i.val+1))
    codes r ⟨i,hi⟩

theorem dateless (M : Menu S)
    (a : AccountsQ M.raw M.old base w cost S.bit test)
    (fit : Within M.old limit cap proj pin matching)
    (win : Feasible (model S) Forever (fun _ => 0)) :
    ∃ C : Cut (quote M cost), ∃ v,
      C.rows.length ≤ min (min (2*M.table.d) (M.table.d^2)) (symbolBound M) ∧
      StaticQ M.table C.rows base w v cost test limit cap proj pin matching ∧
      Feasible (model C.game) Forever (fun _ => 0) := by
  have one : ∀ X, Periodic X 1 = Feasible X Forever (fun _ => 0) :=
    fun X => congrArg (Feasible X Forever) (funext Nat.mod_one)
  rw [← one] at win
  obtain ⟨C,v,b,_,ok,h⟩ := period M (by decide : 0 < 1) a fit win
  rw [one] at h
  obtain ⟨d,s⟩ := Nat.le_min.mp b
  refine ⟨C,v,Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_,?_⟩,s⟩,ok,h⟩
  · rw [Nat.mul_comm]
    exact Nat.le_trans d (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
  · rw [Nat.pow_two]
    exact Nat.le_trans d (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))

theorem uniform (M : Menu S)
    (a : AccountsQ M.raw M.old base w cost S.bit test)
    (fit : Within M.old limit cap proj pin matching) :
    ∃ C : Cut (quote M cost), ∃ v,
      C.rows.length ≤ M.table.D ^ 2 ∧ C.rows.length ≤ M.table.d ^ 2 ∧
      StaticQ M.table C.rows base w v cost test limit cap proj pin matching ∧
      SameGraph C := by
  classical
  obtain ⟨ys, b, d, all⟩ := RAMTable.squareBound (quote M cost).table
  let F : Empty → Step S := fun e => e.elim
  have red := all F (fun i => i.elim)
  obtain ⟨v, ledger⟩ := RAMShare.attach (T := M.table) a fit red
  let C := fromReduction (M := quote M cost) red
  exact ⟨C, v, b, d, ledger, allEdges (fun G => all G) C rfl⟩

theorem arbitrary (M : Menu S)
    (a : AccountsQ M.raw M.old base w cost S.bit test)
    (fit : Within M.old limit cap proj pin matching)
    (win : Free (model S)) :
    ∃ C : Cut (quote M cost), ∃ v,
      C.rows.length ≤ min (M.table.d ^ 2) (symbolBound M) ∧
      C.rows.length ≤ M.table.D ^ 2 ∧
      StaticQ M.table C.rows base w v cost test limit cap proj pin matching ∧
      SameGraph C ∧ Free (model C.game) := by
  obtain ⟨C,v,b,d,ledger,g⟩ := uniform M a fit
  obtain ⟨B,_,steps⟩ := (through_iff_walk _ 1).mp (free_through win 1)
  have s := symbols M (steps 0 (by decide))
  exact ⟨C,v,Nat.le_min.mpr ⟨d,Nat.le_trans C.sub.length_le s⟩,
    b,ledger,g,(calendars g).2.2.mp win⟩

end RAMRational
#print axioms RAMRational.period
#print axioms RAMRational.dateless
#print axioms RAMRational.uniform
#print axioms RAMRational.arbitrary

import Price
import ProbePriceCut

/-!
Theorem E.7, §E.8. The private key is fixed on all original identifiers
in each phase. A normalized policy and its edge potentials are inputs.
The output uses a single price prefix, an actual answer tree at each key
and a dispatch function chosen simultaneously across all phases.
All prices and potentials have been put on the same integer scale.
-/
namespace RAMRun

open RAMPrice RAMProbe RAMScale RAMLedger
variable {P R Q K U V E I : Type} [DecidableEq K]
variable {menu old : List R} {bits : R → Q → Bool} {cost : R → Int}
  {classes : List (Q → Bool)} {bucket : (Q → Bool) → List R}
  {f s : Nat}

noncomputable abbrev trimmed (old : List R) (classes : List (Q → Bool))
    (bucket : (Q → Bool) → List R) (f s : Nat) :=
  cut old classes bucket (cutoff classes.length f s)

structure Schedule (P U : Type) (menu old : List R) (bits : R → Q → Bool)
    (key : P → R → K) (cost : R → Int) (classes : List (Q → Bool))
    (bucket : (Q → Bool) → List R) (f s : Nat) (lam : Int) where
  next : P → P
  gone : P → List R
  stay : P → List R
  fast : P → K → U → Tree Q (Q → Bool)
  goal : P → (Q → Bool) → U → (Q → Bool)
  pot : P → (Q → Bool) → Int
  legal : (Q → Bool) → U → (Q → Bool) → Prop
  archive : ∀ p, Frozen menu bits (key p) s
  deleted : ∀ p x, x ∈ gone p → x ∈ old ∧ x ∉ trimmed old classes bucket f s
  retained : ∀ p, stay p ⊆ trimmed old classes bucket f s
  unique : ∀ p, ((gone p ++ stay p).map bits).Nodup
  short : ∀ p k u, depth (fast p k u) ≤ f
  correct : ∀ p x, x ∈ gone p ++ stay p → ∀ u,
    run bits x (fast p (key p x) u) = goal p (bits x) u
  edge : ∀ p w, w ∈ (gone p ++ stay p).map bits → ∀ u,
    legal w u (goal p w u) ∧
    ∃ y ∈ gone (next p) ++ stay (next p), bits y = goal p w u ∧
      cost y - lam + pot (next p) (bits y) ≤ pot p w

variable {key : P → R → K} {lam : Int}
  (a : Schedule P U menu old bits key cost classes bucket f s lam)

def Active (p : P) (w : Q → Bool) := w ∈ (a.gone p ++ a.stay p).map bits

structure Realized (row : P → (Q → Bool) → R) (code : P → K → U → Tree Q R) : Prop where
  bounded : ∀ p k u, depth (code p k u) ≤ f
  stored : ∀ p w, Active a p w → row p w ∈ trimmed old classes bucket f s ∧ bits (row p w) = w
  transition : ∀ p w, Active a p w → ∀ u,
    let v := a.goal p w u
    let out := run bits (row p w) (code p (key p (row p w)) u)
    out = row (a.next p) v ∧ Active a (a.next p) v ∧ a.legal w u (bits out) ∧
    cost out - lam + a.pot (a.next p) (bits out) ≤ a.pot p w

omit [DecidableEq K] in
private theorem sameClass {xs : List R} (nd : (xs.map bits).Nodup)
    {x y : R} (hx : x ∈ xs) (hy : y ∈ xs) (eq : bits x = bits y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons z xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl | hx2 <;> rcases List.mem_cons.mp hy with rfl | hy2
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hy2,eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hx2,eq⟩))
    · exact ih nd.2 hx2 hy2

theorem phases [Inhabited R] (order : Sorted old bits cost classes bucket)
    (sub : old ⊆ menu) : ∃ row code, Realized a row code := by
  classical
  have h := fun p => priceProgram order sub (a.archive p) (a.deleted p) (a.retained p)
    (a.unique p) (a.fast p) (a.goal p) (fun _ w => w) (a.short p) (a.correct p)
  let pairs := fun p => Classical.choose (h p)
  let raw := fun p => Classical.choose (Classical.choose_spec (h p))
  have packed := fun p => Classical.choose_spec (Classical.choose_spec (h p))
  let roster := fun p => chosen (pairs p) ++ a.stay p
  have pick : ∀ p w, ∃ r : R, Active a p w →
      r ∈ roster p ∧ bits r = w ∧
      (∀ x ∈ a.gone p ++ a.stay p, bits x = w → cost r ≤ cost x) := by
    intro p w
    by_cases hw : Active a p w
    · obtain ⟨x,hx,ex⟩ := List.mem_map.mp hw
      suffices ∃ r ∈ roster p, bits r = bits x ∧ cost r ≤ cost x by
        obtain ⟨r,hr,er,le⟩ := this
        refine ⟨r,fun _ => ⟨hr,er.trans ex,?_⟩⟩
        intro y hy ey
        rw [sameClass (a.unique p) hy hx (ey.trans ex.symm)]
        exact le
      rcases List.mem_append.mp hx with hg | hs
      · have hpack : Packed _ _ _ _ _ _ _ (pairs p) := (packed p).1
        rw [← hpack.input] at hg
        obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hg
        exact ⟨pair.2,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨pair,hp,rfl⟩)),
          hpack.cheaper pair hp⟩
      · exact ⟨x,List.mem_append.mpr (.inr hs),rfl,Int.le_refl _⟩
    · exact ⟨default,fun he => False.elim (hw he)⟩
  let row := fun p w => Classical.choose (pick p w)
  have pickSpec := fun p w => Classical.choose_spec (pick p w)
  let code := fun p k u => relabel (row (a.next p)) (raw p k u)
  have read : ∀ p w, Active a p w → ∀ u,
      run bits (row p w) (code p (key p (row p w)) u) = row (a.next p) (a.goal p w u) := by
    intro p w hw u
    have e := pickSpec p w hw
    have cor : run bits (row p w) (raw p (key p (row p w)) u) = a.goal p (bits (row p w)) u :=
      (packed p).2.2.2.2 _ e.1 u
    unfold code
    rw [(relabelCorrect _ _ _ _).2,cor,show bits (row p w) = w from e.2.1]
  refine ⟨row,code,?_,?_,?_⟩
  · intro p k u
    unfold code
    rw [(relabelCorrect (row (a.next p)) bits default (raw p k u)).1]
    exact (packed p).2.2.2.1 k u
  · intro p w hw
    exact ⟨(packed p).2.1 (pickSpec p w hw).1,(pickSpec p w hw).2.1⟩
  · intro p w hw u
    obtain ⟨ok,y,hy,ey,price⟩ := a.edge p w hw u
    have nextLive : Active a (a.next p) (a.goal p w u) := List.mem_map.mpr ⟨y,hy,ey⟩
    have e := pickSpec _ _ nextLive
    have le : cost (row (a.next p) (a.goal p w u)) ≤ cost y := e.2.2 _ hy ey
    have er : bits (row (a.next p) (a.goal p w u)) = a.goal p w u := e.2.1
    dsimp only
    rw [read p w hw u,er]
    rw [ey] at price
    exact ⟨rfl,nextLive,ok,by omega⟩

variable {row : P → (Q → Bool) → R} {code : P → K → U → Tree Q R}

/-- Execute exactly the chosen tree on the previous dispatch. -/
def trace (code : P → K → U → Tree Q R) (p : P) (x : R) (ban : Nat → U) :
    Nat → P × R
  | 0 => (p,x)
  | n+1 =>
    let z := trace code p x ban n
    (a.next z.1, run bits z.2 (code z.1 (key z.1 z.2) (ban n)))

omit [DecidableEq K] in
theorem invariant (real : Realized a row code) {p : P} {w : Q → Bool}
    (init : Active a p w) (ban : Nat → U) (n : Nat) :
    let z := trace a code p (row p w) ban n
    z.2 ∈ trimmed old classes bucket f s ∧ Active a z.1 (bits z.2) ∧
      z.2 = row z.1 (bits z.2) := by
  induction n with
  | zero =>
    have h := real.stored _ _ init
    simp only [trace,h.2]
    exact ⟨h.1,init,True.intro⟩
  | succ n ih =>
    let z := trace a code p (row p w) ban n
    let y := a.goal z.1 (bits z.2) (ban n)
    have step := real.transition z.1 (bits z.2) ih.2.1 (ban n)
    have eq : z.2 = row z.1 (bits z.2) := ih.2.2
    have out : run bits z.2 (code z.1 (key z.1 z.2) (ban n)) = row (a.next z.1) y := by
      have h := step.1
      rw [← eq] at h
      exact h
    have active : Active a (a.next z.1) y := step.2.1
    have ok := real.stored _ _ active
    change run bits z.2 (code z.1 (key z.1 z.2) (ban n)) ∈ _ ∧ _
    simp only [trace,show trace a code p (row p w) ban n = z from rfl,out,ok.2]
    exact ⟨ok.1,active,True.intro⟩

omit [DecidableEq K] in
theorem stepLegal (real : Realized a row code) {p : P} {w : Q → Bool}
    (init : Active a p w) (ban : Nat → U) (n : Nat) :
    let t := trace a code p (row p w) ban
    a.legal (bits (t n).2) (ban n) (bits (t (n+1)).2) ∧
    cost (t (n+1)).2 - lam + a.pot (t (n+1)).1 (bits (t (n+1)).2) ≤
      a.pot (t n).1 (bits (t n).2) := by
  let z := trace a code p (row p w) ban n
  have inv := invariant a real init ban n
  have h := (real.transition z.1 (bits z.2) inv.2.1 (ban n)).2.2
  have eq : z.2 = row z.1 (bits z.2) := inv.2.2
  rw [← eq] at h
  exact h

omit [DecidableEq K] in
/-- A uniform additive error, independent of the ban path and horizon. -/
theorem allPrefixes (real : Realized a row code) {p : P} {w : Q → Bool}
    (init : Active a p w) (nonneg : ∀ q v, Active a q v → 0 ≤ a.pot q v)
    (ban : Nat → U) (n : Nat) :
    let t := trace a code p (row p w) ban
    total (fun j => cost (t (j+1)).2 - lam) n ≤ a.pot p w := by
  let t := trace a code p (row p w) ban
  have h := path (fun j => cost (t (j+1)).2 - lam)
    (fun j => a.pot (t j).1 (bits (t j).2)) (fun j => (stepLegal a real init ban j).2) n
  have last := nonneg (t n).1 (bits (t n).2) (invariant a real init ban n).2.1
  have first : a.pot (t 0).1 (bits (t 0).2) = a.pot p w := by
    simp only [t,trace,(real.stored _ _ init).2]
  rw [first] at h
  exact Int.le_trans (Int.le_add_of_nonneg_right last) h

/-- The same selected rows have valid static accounts and compiled
programs for every supplied normalized schedule, with arbitrary successor
on the phase type P. No reweighting depends on the schedule. -/
theorem sameTable {N : V → Type} [∀ v, DecidableEq (N v)]
    {limit : Nat} {cap : V → Nat} {proj : (v : V) → R → N v}
    {pin : R → E → Prop} {M : E → Prop} {test : I → (Q → Bool) → Bool}
    {base wt : R → Mass} {c : R → Price}
    (order : Sorted old bits (scaledCost menu c) classes bucket)
    (acc : AccountsQ menu old base wt c bits test)
    (fit : Within old limit cap proj pin M) (f s : Nat) :
    let kept := trimmed old classes bucket f s
    ∃ v, Within kept limit cap proj pin M ∧ AccountsQ menu kept base v c bits test ∧
      kept.length ≤ classes.length * cutoff classes.length f s ∧
      ∀ (k : P → R → K) (lam0 : Int)
        (a : Schedule P U menu old bits k (scaledCost menu c) classes bucket f s lam0),
        ∃ row code, Realized a row code := by
  obtain ⟨v,_,bound,fit',_,audit,_⟩ := priceAccounts order acc fit f s
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil old acc.nonempty
  letI : Inhabited R := ⟨x⟩
  exact ⟨v,fit',audit,bound,fun _ _ a => phases a order acc.subset⟩

omit [DecidableEq K] in
/-- Include the opening price. For every positive integer denominator q,
the actual mean is eventually below lam + 1/q. The time is uniform in
the entire future ban stream. All quantities are in the scaled units. -/
theorem meanBound (real : Realized a row code) {p : P} {w : Q → Bool}
    (init : Active a p w) (nonneg : ∀ p w, Active a p w → 0 ≤ a.pot p w)
    (q : Nat) (hq : 0 < q) :
    ∃ N : Nat, ∀ n ≥ N, ∀ ban : Nat → U,
      let t := trace a code p (row p w) ban
      (q : Int) * (cost (row p w) - lam + total (fun j => cost (t (j+1)).2 - lam) n)
        < (n : Int) + 1 := by
  let C := (q : Int) * (cost (row p w) - lam + a.pot p w)
  refine ⟨C.toNat,?_⟩
  intro n hn ban
  have e := allPrefixes a real init nonneg ban n
  have le := Int.mul_le_mul_of_nonneg_left (Int.add_le_add_left e (cost (row p w) - lam))
    (show 0 ≤ (q : Int) by omega)
  exact Int.lt_of_le_of_lt le (show C < (n : Int) + 1 by omega)

end RAMRun
#print axioms RAMRun.phases
#print axioms RAMRun.invariant
#print axioms RAMRun.stepLegal
#print axioms RAMRun.allPrefixes
#print axioms RAMRun.sameTable



#print axioms RAMRun.meanBound



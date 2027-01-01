import DayTrim

/-!
II §13. Once the degree-two graph is decomposed into cycles, a complete
matching is a Boolean choice per component. The ordinary state and deletion
of a nonbaseline edge are both served by the baseline. A deletion on a
baseline edge of component i requires the i-th switch.
-/
namespace RAMSupply
variable {C : Type} [DecidableEq C]

def pay (cost : C → Nat) (x : C → Bool) : List C → Nat
  | [] => 0
  | i :: rest => (if x i then cost i else 0) + pay cost x rest

def needed (u : Option C) (i : C) := decide (u = some i)

def allows (u : Option C) (x : C → Bool) := ∀ i, u = some i → x i = true

def exact (cs : List C) (cost : C → Nat) (rows : List (C → Bool)) :=
  ∀ u ∈ (none :: cs.map some), ∃ x ∈ rows, allows u x ∧
    ∀ y, allows u y → pay cost x cs ≤ pay cost y cs

omit [DecidableEq C] in
theorem monotone (cs : List C) (cost : C → Nat) (x y : C → Bool)
    (sub : ∀ i, x i = true → y i = true) :
    pay cost x cs ≤ pay cost y cs := by
  induction cs with
  | nil => simp [pay]
  | cons i cs ih =>
    have h := sub i
    simp only [pay]
    cases xx : x i <;> cases yy : y i <;> simp_all <;> omega

omit [DecidableEq C] in
theorem strict (cs : List C) (cost : C → Nat) (x y : C → Bool)
    (positive : ∀ i, 0 < cost i) (sub : ∀ i, x i = true → y i = true)
    (i : C) (hi : i ∈ cs) (off : x i = false) (onBit : y i = true) :
    pay cost x cs < pay cost y cs := by
  induction cs with
  | nil => simp at hi
  | cons j cs ih =>
    simp only [pay]
    rcases List.mem_cons.mp hi with eq | later
    · subst j
      simp only [off,onBit]
      have := monotone cs cost x y sub
      have h := positive i
      simp
      omega
    · have h := ih later
      have v := sub j
      cases xx : x j <;> cases yy : y j <;> simp_all <;> omega

theorem feasible (u : Option C) : allows u (needed u) := by
  intro i hi
  simp [needed,hi]

theorem forced (cs : List C) (cost : C → Nat) (all : ∀ i, i ∈ cs)
    (positive : ∀ i, 0 < cost i) (rows : List (C → Bool)) (ok : exact cs cost rows)
    (u : Option C) (hu : u ∈ none :: cs.map some) : needed u ∈ rows := by
  obtain ⟨x,hx,can,best⟩ := ok u hu
  have sub : ∀ j, needed u j = true → x j = true := by
    intro j hj
    exact can j (of_decide_eq_true hj)
  suffices needed u = x by rw [this]; exact hx
  funext i
  cases hi : needed u i with
  | true => exact (sub i hi).symm
  | false =>
    cases he : x i with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_lt (strict cs cost _ _ positive sub i
        (all i) hi he) (best _ (feasible u)))

theorem optimum (cs : List C) (cost : C → Nat) (all : ∀ i, i ∈ cs)
    (nd : cs.Nodup) (positive : ∀ i, 0 < cost i) :
    (∃ rows, exact cs cost rows ∧ rows.length = cs.length + 1) ∧
    ∀ rows, exact cs cost rows → cs.length + 1 ≤ rows.length := by
  let events := none :: cs.map some
  let table := events.map needed
  have size : table.length = cs.length + 1 := by simp [table,events]
  have inj : ∀ u v : Option C, needed u = needed v → u = v := by
    intro u v same
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some j => have h := congrFun same j; simp [needed] at h
    | some i =>
      have h := congrFun same i
      have e : v = some i := by simpa [needed] using h.symm
      exact e.symm
  constructor
  · refine ⟨table,?_,size⟩
    intro u hu
    refine ⟨needed u,List.mem_map.mpr ⟨u,hu,rfl⟩,feasible u,?_⟩
    intro y hy
    exact monotone cs cost _ _ (fun j hj => hy j (of_decide_eq_true hj))
  · intro rows ok
    have distinct : events.Nodup := by
      unfold events
      exact List.nodup_cons.mpr ⟨by simp, List.Pairwise.map some (fun _ _ h he => h (Option.some.inj he)) nd⟩
    rw [← size]
    have nt : table.Nodup := List.Pairwise.map needed (fun i j h he => h (inj i j he)) distinct
    apply DayTrim.nodupBound nt
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact forced cs cost all positive rows ok u hu
end RAMSupply
#print axioms RAMSupply.monotone
#print axioms RAMSupply.strict
#print axioms RAMSupply.feasible
#print axioms RAMSupply.forced
#print axioms RAMSupply.optimum


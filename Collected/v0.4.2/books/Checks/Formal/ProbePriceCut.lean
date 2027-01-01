import ProbePrice
import ScaleJoint

/-!
Theorem E.7. Actual price prefixes of a deployed table, independent of the
phase, period and station functions. The class lists are complete and
ordered by actual price. Their supplied order resolves ties.
-/
namespace RAMPrice

open RAMLedger RAMScale RAMProbe
variable {R Q K U A B I V E : Type}

/-- Exactly the occupied bitmaps, with each deployed row in its own
price-sorted bucket. No rows from the undeployed menu are inserted. -/
structure Sorted (old : List R) (bits : R → Q → Bool) (cost : R → Int)
    (classes : List (Q → Bool)) (bucket : (Q → Bool) → List R) : Prop where
  unique : classes.Nodup
  exactClasses : ∀ w, w ∈ classes ↔ ∃ x ∈ old, bits x = w
  coverage : ∀ w x, x ∈ bucket w ↔ x ∈ old ∧ bits x = w
  distinct : ∀ w, (bucket w).Nodup
  ordered : ∀ w, (bucket w).Pairwise (fun x y => cost x ≤ cost y)

def prefixes (classes : List (Q → Bool)) (bucket : (Q → Bool) → List R) (b : Nat) :=
  classes.flatMap fun w => (bucket w).take b

private theorem prefixLength (classes : List (Q → Bool))
    (bucket : (Q → Bool) → List R) (b : Nat) :
    (prefixes classes bucket b).length ≤ classes.length * b := by
  induction classes with
  | nil => simp [prefixes]
  | cons w ws ih =>
    change ((bucket w).take b ++ prefixes ws bucket b).length ≤ _
    rw [List.length_append, List.length_take, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (Nat.min_le_left _ _)

/-- Refilter the old list to keep its enumeration and row identities. -/
noncomputable def cut (old : List R) (classes : List (Q → Bool))
    (bucket : (Q → Bool) → List R) (b : Nat) : List R := by
  classical
  exact old.filter fun x => decide (x ∈ prefixes classes bucket b)

theorem cutBound (old : List R) (nd : old.Nodup) (classes : List (Q → Bool))
    (bucket : (Q → Bool) → List R) (b : Nat) :
    let kept := cut old classes bucket b
    kept.Sublist old ∧ kept.length ≤ classes.length * b := by
  classical
  have sub : (cut old classes bucket b).Sublist old := List.filter_sublist
  refine ⟨sub, Nat.le_trans (DayTrim.nodupBound (sub.nodup nd) ?_)
    (prefixLength classes bucket b)⟩
  intro x hx
  simpa [cut] using (List.mem_filter.mp hx).2

variable {menu old : List R} {bits : R → Q → Bool} {cost : R → Int}
    {classes : List (Q → Bool)} {bucket : (Q → Bool) → List R} {b : Nat}

private theorem member (sort : Sorted old bits cost classes bucket)
    {x : R} {w : Q → Bool} (hx : x ∈ (bucket w).take b) :
    x ∈ cut old classes bucket b := by
  classical
  obtain ⟨orig, eq⟩ := (sort.coverage w x).mp (List.mem_of_mem_take hx)
  have p : x ∈ prefixes classes bucket b :=
    List.mem_flatMap.mpr ⟨w, (sort.exactClasses w).mpr ⟨x,orig,eq⟩, hx⟩
  simp [cut,orig,p]

theorem cutCheapest (sort : Sorted old bits cost classes bucket) (positive : 0 < b) :
    KeepsMin old (cut old classes bucket b) bits cost := by
  intro x hx
  have inClass := (sort.coverage (bits x) x).mpr ⟨hx,rfl⟩
  cases eq : bucket (bits x) with
  | nil => simp [eq] at inClass
  | cons y ys =>
    have head : y ∈ bucket (bits x) := by simp [eq]
    have prefixHead : y ∈ (bucket (bits x)).take b := by
      cases b with
      | zero => omega
      | succ => simp [eq]
    refine ⟨y, member sort prefixHead, ((sort.coverage _ _).mp head).2, ?_⟩
    intro z hz ez
    have present := (sort.coverage (bits x) z).mpr ⟨hz,ez⟩
    have order := sort.ordered (bits x)
    rw [eq] at present order
    rcases List.mem_cons.mp present with rfl | rest
    · exact Int.le_refl _
    exact (List.pairwise_cons.mp order).1 z rest

theorem cutSupply (sort : Sorted old bits cost classes bucket) (sub : old ⊆ menu)
    (gone : List R) (deleted : ∀ x ∈ gone, x ∈ old ∧ x ∉ cut old classes bucket b) :
    Supply menu (cut old classes bucket b) gone bits cost b
      (fun x => (bucket (bits x)).take b) := by
  classical
  refine ⟨List.Subset.trans (show cut old classes bucket b ⊆ old from
    List.filter_sublist.subset) sub, fun x _ => (List.take_sublist _ _).nodup
      (sort.distinct (bits x)), ?_, ?_⟩
  · intro x hx
    obtain ⟨orig, erased⟩ := deleted x hx
    have hit := (sort.coverage (bits x) x).mpr ⟨orig,rfl⟩
    have lt : b < (bucket (bits x)).length := by
      apply Nat.lt_of_not_ge
      intro small
      apply erased
      apply member (w := bits x) sort
      rw [List.take_of_length_le small]
      exact hit
    rw [List.length_take]
    exact Nat.le_min.mpr ⟨Nat.le_refl _,Nat.le_of_lt lt⟩
  · intro x hx y hy
    obtain ⟨orig, erased⟩ := deleted x hx
    have same := (sort.coverage _ _).mp (List.mem_of_mem_take hy)
    refine ⟨member sort hy, same.2, ?_⟩
    have hit := (sort.coverage (bits x) x).mpr ⟨orig,rfl⟩
    have order := sort.ordered (bits x)
    rw [← List.take_append_drop b (bucket (bits x))] at hit order
    have tail := (List.mem_append.mp hit).resolve_left (fun h => erased (member sort h))
    exact (List.pairwise_append.mp order).2.2 y hy x tail

theorem positiveCut (old : List R) (ne : old ≠ []) (sort : Sorted old bits cost classes bucket)
    (f s : Nat) : 0 < cutoff classes.length f s := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil old ne
  have live : bits x ∈ classes := (sort.exactClasses _).mpr ⟨x,hx,rfl⟩
  have nd : classes.length ≠ 0 := fun z => List.ne_nil_of_mem live (List.length_eq_zero_iff.mp z)
  have h := quota classes.length f s
  by_cases z : cutoff classes.length f s = 0
  · rw [z, Nat.zero_mul] at h
    omega
  omega

variable {N : V → Type} {limit : Nat} {cap : V → Nat}
    {proj : (v : V) → R → N v} {pin : R → E → Prop} {M : E → Prop}

/-- Before any phase or key functions are supplied, one table and one
permanent rational weight assignment work for all static checks. -/
theorem priceAccounts [∀ v, DecidableEq (N v)]
    {test : I → (Q → Bool) → Bool} {base w : R → Mass} {c : R → Price}
    (sort : Sorted old bits (scaledCost menu c) classes bucket)
    (a : AccountsQ menu old base w c bits test)
    (fit : Within old limit cap proj pin M) (f s : Nat) :
    let b := cutoff classes.length f s
    let kept := cut old classes bucket b
    ∃ v : R → Mass, kept.Sublist old ∧ kept.length ≤ classes.length * b ∧
      Within kept limit cap proj pin M ∧ RAMShare.Uniform kept v bits ∧
      AccountsQ menu kept base v c bits test ∧
      ∀ t : (Q → Bool) → Bool, Same (measure v (t ∘ bits) kept) (measure w (t ∘ bits) old) := by
  classical
  have positive := positiveCut old a.nonempty sort f s
  obtain ⟨sub, bound⟩ := cutBound old a.nodup classes bucket (cutoff classes.length f s)
  obtain ⟨v, uniform, audit, same⟩ := RAMShare.equalize a sub (cutCheapest sort positive)
  exact ⟨v, sub, bound, within_subtable fit sub, uniform, audit, same⟩

/-- Instantiate the load and tree theorem for a phase of that exact cut.
The old roster is partitioned into deleted and retained IDs. A target
translation may depend on the public ban. The old tree is not executed
again on a key that has acquired a new representative. -/
theorem priceProgram [DecidableEq K] {key : R → K} {s f : Nat}
    {gone stay : List R}
    (sort : Sorted old bits cost classes bucket) (sub : old ⊆ menu)
    (archive : Frozen menu bits key s)
    (deleted : ∀ x ∈ gone, x ∈ old ∧ x ∉ cut old classes bucket (cutoff classes.length f s))
    (retained : stay ⊆ cut old classes bucket (cutoff classes.length f s))
    (unique : ((gone ++ stay).map bits).Nodup)
    (fast : K → U → Tree Q A) (goal : (Q → Bool) → U → A) (lift : U → A → B)
    (short : ∀ k u, depth (fast k u) ≤ f)
    (correct : ∀ r ∈ gone ++ stay, ∀ u, run bits r (fast (key r) u) = goal (bits r) u) :
    let kept := cut old classes bucket (cutoff classes.length f s)
    ∃ ps : List (R × R), ∃ code : K → U → Tree Q B,
      Packed kept stay gone bits key cost (capacity classes.length f s) ps ∧
      chosen ps ++ stay ⊆ kept ∧
      (chosen ps ++ stay).map bits = (gone ++ stay).map bits ∧
      (∀ k u, depth (code k u) ≤ f) ∧
      ∀ r ∈ chosen ps ++ stay, ∀ u,
        run bits r (code (key r) u) = lift u (goal (bits r) u) := by
  classical
  let b := cutoff classes.length f s
  have count : ((gone ++ stay).map bits).length ≤ classes.length := by
    apply DayTrim.nodupBound unique
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    apply (sort.exactClasses _).mpr
    refine ⟨r, ?_, rfl⟩
    rcases List.mem_append.mp hr with hg | hs
    · exact (deleted r hg).1
    have prev : cut old classes bucket b ⊆ old := List.filter_sublist.subset
    exact prev (retained hs)
  rw [List.length_map,List.length_append] at count
  exact compile archive (cutSupply sort sub gone deleted) retained unique count
    fast goal lift short (fun r hr => correct r (List.mem_append.mpr (.inr hr)))

end RAMPrice
#print axioms RAMPrice.cutBound
#print axioms RAMPrice.cutCheapest
#print axioms RAMPrice.cutSupply
#print axioms RAMPrice.positiveCut
#print axioms RAMPrice.priceAccounts
#print axioms RAMPrice.priceProgram

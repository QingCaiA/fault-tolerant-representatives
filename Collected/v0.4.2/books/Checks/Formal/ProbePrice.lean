import Observation

/-!
Theorem E.7. A single phase after normalization. A fast tree on actual occupancy
bits can implement an arbitrary prescribed reply on t different bitmaps
within t-1 queries. Count only deployed representatives when placing new
ones. Archive obligations continue to cover the entire menu.
-/
namespace RAMPrice

open RAMProbe
variable {R Q K U A B : Type}

private theorem splitSize (xs : List R) (p : R → Bool) :
    (xs.filter (fun x => !(p x))).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

/-- One proper split, using a real name on which two rows disagree. -/
private theorem splitRows (xs : List R) (bits : R → Q → Bool)
    (x y : R) (hx : x ∈ xs) (hy : y ∈ xs) (diff : bits x ≠ bits y) :
    ∃ q, let p := fun r => bits r q
          let left := xs.filter fun r => !(p r)
          let right := xs.filter p
          left ≠ [] ∧ right ≠ [] ∧ left.length < xs.length ∧ right.length < xs.length := by
  have some : ∃ q, bits x q ≠ bits y q := by
    apply Classical.byContradiction
    intro h
    exact diff (funext fun q => Classical.byContradiction (fun ne => h ⟨q, ne⟩))
  obtain ⟨q, ne⟩ := some
  let p := fun r => bits r q
  let left := xs.filter fun r => !(p r)
  let right := xs.filter p
  have hit : left ≠ [] ∧ right ≠ [] := by
    cases a : bits x q <;> cases b : bits y q
    · exact False.elim (ne (a.trans b.symm))
    · exact ⟨List.ne_nil_of_mem (show x ∈ left by simp [left,p,hx,a]),
        List.ne_nil_of_mem (show y ∈ right by simp [right,p,hy,b])⟩
    · exact ⟨List.ne_nil_of_mem (show y ∈ left by simp [left,p,hy,b]),
        List.ne_nil_of_mem (show x ∈ right by simp [right,p,hx,a])⟩
    · exact False.elim (ne (a.trans b.symm))
  have sum : left.length + right.length = xs.length := splitSize _ _
  have lp : left.length ≠ 0 := fun h => hit.1 (List.length_eq_zero_iff.mp h)
  have rp : right.length ≠ 0 := fun h => hit.2 (List.length_eq_zero_iff.mp h)
  exact ⟨q,hit.1,hit.2,by change left.length < _; omega,by change right.length < _; omega⟩

private theorem treeAux (bits : R → Q → Bool) (reply : R → A) (f : Nat)
    (xs : List R) (ne : xs ≠ []) (size : xs.length ≤ f+1) (nd : (xs.map bits).Nodup) :
    ∃ t : Tree Q A, depth t ≤ f ∧ ∀ r ∈ xs, run bits r t = reply r := by
  induction f generalizing xs with
  | zero =>
    match xs with
    | [] => exact False.elim (ne rfl)
    | [x] => exact ⟨.leaf (reply x), by simp [depth], by simp [run]⟩
    | _ :: _ :: _ => simp at size
  | succ f ih =>
    match xs with
    | [] => exact False.elim (ne rfl)
    | [x] => exact ⟨.leaf (reply x), by simp [depth], by simp [run]⟩
    | x :: y :: rest =>
      let rs := x :: y :: rest
      have diff : bits x ≠ bits y := by
        intro eq
        have no := (List.nodup_cons.mp (show (bits x :: (y :: rest).map bits).Nodup from nd)).1
        exact no (by simp [eq])
      obtain ⟨q, ln, rn, ll, rl⟩ := splitRows rs bits x y (by simp [rs]) (by simp [rs]) diff
      let p := fun r => bits r q
      let left := rs.filter fun r => !(p r)
      let right := rs.filter p
      have big : rs.length ≤ f+1+1 := size
      have ls : left.length < rs.length := ll
      have hs : right.length < rs.length := rl
      have sub (pred : R → Bool) : ((rs.filter pred).map bits).Nodup :=
        nd.sublist (List.filter_sublist.map bits)
      obtain ⟨no, da, ha⟩ := ih left ln (by omega) (sub _)
      obtain ⟨yes, db, hb⟩ := ih right rn (by omega) (sub _)
      refine ⟨.ask q no yes, Nat.succ_le_succ (Nat.max_le.mpr ⟨da, db⟩), ?_⟩
      intro r hr
      cases b : bits r q with
      | false => simpa [run,b] using ha r (List.mem_filter.mpr ⟨hr, by simp [p,b]⟩)
      | true => simpa [run,b] using hb r (List.mem_filter.mpr ⟨hr,b⟩)

/-- Any prescribed answers, with no second run of another tree. -/
theorem identify (bits : R → Q → Bool) (reply : R → A)
    (xs : List R) (ne : xs ≠ []) (nd : (xs.map bits).Nodup) :
    ∃ t : Tree Q A, Proper bits (fun r => r ∈ xs) t ∧
      depth t ≤ xs.length - 1 ∧ ∀ r ∈ xs, run bits r t = reply r := by
  obtain ⟨t, h, e⟩ := treeAux bits reply (xs.length-1) xs ne (by omega) nd
  obtain ⟨u, p, d, g⟩ := prune bits (fun r => r ∈ xs) t
  exact ⟨u, p, Nat.le_trans d h, fun r hr => (g r hr).trans (e r hr)⟩

/-- Change only leaves, preserving the complete question tree. -/
def relabel (g : A → B) : Tree Q A → Tree Q B
  | .leaf a => .leaf (g a)
  | .ask q l r => .ask q (relabel g l) (relabel g r)

theorem relabelCorrect (g : A → B) (bits : R → Q → Bool) (r : R) (t : Tree Q A) :
    depth (relabel g t) = depth t ∧ run bits r (relabel g t) = g (run bits r t) := by
  induction t with
  | leaf a => exact ⟨rfl,rfl⟩
  | ask q l h ih il => cases b : bits r q <;> simp [relabel, depth, run, ih, il, b]

variable [DecidableEq K]

def group (key : R → K) (rs : List R) (k : K) := rs.filter fun r => decide (key r = k)

/-- Pigeonhole with multiplicities in the current roster. -/
theorem room (key : R → K) (rs : List R) (ks : List K) (f : Nat) (nd : ks.Nodup)
    (space : rs.length < ks.length * (f+1)) :
    ∃ k ∈ ks, (group key rs k).length ≤ f := by
  induction ks generalizing rs with
  | nil => simp at space
  | cons k ks ih =>
    by_cases low : (group key rs k).length ≤ f
    · exact ⟨k, by simp, low⟩
    obtain ⟨hk, tail⟩ := List.nodup_cons.mp nd
    let p := fun r => decide (key r = k)
    let others := rs.filter (fun r => !(p r))
    have count : others.length + (group key rs k).length = rs.length := splitSize rs p
    rw [List.length_cons, Nat.succ_mul] at space
    obtain ⟨j, hj, small⟩ := ih others tail (by omega)
    have ne : j ≠ k := fun eq => hk (eq ▸ hj)
    have same : group key others j = group key rs j := by
      simp only [group, others, List.filter_filter]
      apply congrArg (fun p => rs.filter p)
      funext x
      by_cases eq : key x = j
      · simp [p,eq,ne]
      · simp [eq]
    exact ⟨j, List.mem_cons_of_mem _ hj, same ▸ small⟩

def chosen (pairs : List (R × R)) := pairs.map Prod.snd

def Frozen (menu : List R) (bits : R → Q → Bool) (key : R → K) (s : Nat) :=
  Archive (fun r => r ∈ menu) (fun r k => key r = k) bits id s

/-- The candidate lists are lists of retained original identifiers.
All new prices compare to the actual old representative of this phase. -/
structure Supply (menu kept gone : List R) (bits : R → Q → Bool) (cost : R → Int)
    (b : Nat) (options : R → List R) : Prop where
  inside : kept ⊆ menu
  distinct : ∀ x ∈ gone, (options x).Nodup
  enough : ∀ x ∈ gone, b ≤ (options x).length
  valid : ∀ x ∈ gone, ∀ y ∈ options x, y ∈ kept ∧ bits y = bits x ∧ cost y ≤ cost x

structure Packed (kept stay gone : List R) (bits : R → Q → Bool) (key : R → K)
    (cost : R → Int) (f : Nat) (pairs : List (R × R)) : Prop where
  input : pairs.map Prod.fst = gone
  output : chosen pairs ⊆ kept
  bitmap : (chosen pairs).map bits = gone.map bits
  cheaper : ∀ p ∈ pairs, bits p.2 = bits p.1 ∧ cost p.2 ≤ cost p.1
  changed : ∀ r ∈ chosen pairs,
    (group key (chosen pairs ++ stay) (key r)).length ≤ f + 1

omit [DecidableEq K] in
theorem injection {menu : List R} {bits : R → Q → Bool} {key : R → K} {s : Nat}
    (archive : Frozen menu bits key s)
    (rs : List R) (nd : rs.Nodup) (sub : rs ⊆ menu)
    (w : Q → Bool) (same : ∀ r ∈ rs, bits r = w) : (rs.map key).Nodup := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih nd' (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      (fun x hx => same x (by simp [hx]))⟩
    intro eq
    obtain ⟨y, hy, ky⟩ := List.mem_map.mp eq
    have ry : y = r := Archive.unique archive (k := key r)
      ⟨sub (by simp [hy]), ky⟩ ⟨sub (by simp), rfl⟩
      (fun q => congrFun ((same y (by simp [hy])).trans (same r (by simp)).symm) q)
    exact no (ry ▸ hy)

/-- Insert the pending rows tail first. The capacity test is applied to
the entire current list after each previous insertion. An old overloaded
key not receiving a new representative need not satisfy the new cap. -/
theorem place {menu kept stay gone : List R} {bits : R → Q → Bool} {key : R → K}
    {s b f : Nat} {cost : R → Int} {options : R → List R}
    (archive : Frozen menu bits key s) (stock : Supply menu kept gone bits cost b options)
    (quota : gone.length + stay.length ≤ b * (f+1)) :
    ∃ pairs, Packed kept stay gone bits key cost f pairs := by
  induction gone with
  | nil => exact ⟨[], rfl, by simp [chosen], rfl, by simp, by simp [chosen]⟩
  | cons x xs ih =>
    rw [List.length_cons] at quota
    have sub : Supply menu kept xs bits cost b options :=
      ⟨stock.inside, fun r hr => stock.distinct r (by simp [hr]),
        fun r hr => stock.enough r (by simp [hr]), fun r hr => stock.valid r (by simp [hr])⟩
    obtain ⟨ps, old⟩ := ih sub (by omega)
    let rs := chosen ps ++ stay
    have len : rs.length = xs.length + stay.length := by
      have t := congrArg List.length old.input
      simp only [List.length_map] at t
      simp [rs,chosen,t]
    have valid := stock.valid x (by simp)
    have uniq := injection archive (options x) (stock.distinct x (by simp))
      (fun {y} hy => stock.inside (valid y hy).1) (bits x) (fun y hy => (valid y hy).2.1)
    have n := Nat.mul_le_mul_right (f+1) (stock.enough x (by simp))
    have slack : rs.length < ((options x).map key).length * (f+1) := by
      rw [List.length_map]
      omega
    obtain ⟨k, hk, space⟩ := room key rs _ f uniq slack
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
    obtain ⟨store, eq, le⟩ := valid y hy
    refine ⟨(x,y) :: ps, ?_, ?_, ?_, ?_, ?_⟩
    · simp [old.input]
    · intro r hr
      rcases List.mem_cons.mp (show r ∈ y :: chosen ps from hr) with rfl | prev
      · exact store
      exact old.output prev
    · change (y :: chosen ps).map bits = _
      rw [List.map_cons, List.map_cons, eq, old.bitmap]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | prev
      · exact ⟨eq,le⟩
      exact old.cheaper p prev
    · intro r hr
      change (group key (y :: rs) (key r)).length ≤ _
      by_cases atKey : key y = key r
      · rw [← atKey]
        simpa [group] using Nat.succ_le_succ space
      have prev : r ∈ chosen ps := by
        rcases List.mem_cons.mp (show r ∈ y :: chosen ps from hr) with rfl | prev
        · exact False.elim (atKey rfl)
        exact prev
      simpa [group, atKey, rs] using old.changed r prev


/- The slow tree is compiled into a new fast program with its own
leaves and charged in full to its new budget. -/
omit [DecidableEq K] in
theorem borrow {menu : List R} {bits : R → Q → Bool} {key : R → K} {s : Nat}
    (archive : Frozen menu bits key s) (k : K) (x : R) (hx : x ∈ menu) (hit : key x = k)
    (reply : R → B) :
    ∃ t : Tree Q B, depth t ≤ s ∧ ∀ r ∈ menu, key r = k → run bits r t = reply r := by
  obtain ⟨code, good⟩ := archive
  let i : {j // Live (cell (fun r => r ∈ menu) (fun r k => key r = k) j)} :=
    ⟨k, x, hx, hit⟩
  obtain ⟨limit, correct⟩ := good i
  refine ⟨relabel reply (code i), ?_, ?_⟩
  · rw [(relabelCorrect reply bits x _).1]
    exact limit
  · intro r hr eq
    rw [(relabelCorrect reply bits r _).2]
    exact congrArg reply (correct r ⟨hr,eq⟩)

/-- The new reply is specified by the original representative of each
bitmap and today's ban. Unchanged keys need only a leaf substitution. -/
theorem rebuild {menu kept stay gone : List R} {bits : R → Q → Bool} {key : R → K}
    {s f h : Nat} {cost : R → Int} {ps : List (R × R)}
    (archive : Frozen menu bits key s) (inside : kept ⊆ menu)
    (retained : stay ⊆ kept)
    (unique : ((gone ++ stay).map bits).Nodup)
    (placed : Packed kept stay gone bits key cost h ps)
    (limit : h ≤ f ∨ s ≤ f)
    (old : K → U → Tree Q A) (goal : (Q → Bool) → U → A) (lift : U → A → B)
    (short : ∀ k u, depth (old k u) ≤ f)
    (correct : ∀ r ∈ stay, ∀ u, run bits r (old (key r) u) = goal (bits r) u) :
    ∃ code : K → U → Tree Q B, (∀ k u, depth (code k u) ≤ f) ∧
      ∀ r ∈ chosen ps ++ stay, ∀ u,
        run bits r (code (key r) u) = lift u (goal (bits r) u) := by
  let rs := chosen ps ++ stay
  have nd : (rs.map bits).Nodup := by
    simp only [rs,List.map_append,placed.bitmap]
    simpa only [List.map_append] using unique
  have supply (r : R) (hr : r ∈ rs) : r ∈ menu :=
    inside ((List.mem_append.mp hr).elim (fun hp => placed.output hp) (fun ht => retained ht))
  have localCode (k : K) (u : U) : ∃ t : Tree Q B, depth t ≤ f ∧
      ∀ r ∈ rs, key r = k → run bits r t = lift u (goal (bits r) u) := by
    by_cases changed : ∃ y ∈ chosen ps, key y = k
    · obtain ⟨y, hy, ky⟩ := changed
      let reply := fun r => lift u (goal (bits r) u)
      rcases limit with enough | cheap
      · have hm : y ∈ group key rs k :=
          List.mem_filter.mpr ⟨List.mem_append.mpr (.inl hy), decide_eq_true ky⟩
        have size := placed.changed y hy
        rw [ky] at size
        have count : (group key rs k).length ≤ f+1 := Nat.le_trans size (Nat.succ_le_succ enough)
        have distinct : ((group key rs k).map bits).Nodup :=
          nd.sublist (List.filter_sublist.map bits)
        obtain ⟨t, _, dt, correctT⟩ := identify bits reply _ (List.ne_nil_of_mem hm) distinct
        exact ⟨t, by omega, fun r hr eq =>
          correctT r (List.mem_filter.mpr ⟨hr, decide_eq_true eq⟩)⟩
      · obtain ⟨t, dt, ok⟩ := borrow archive k y (inside (placed.output hy)) ky reply
        exact ⟨t, Nat.le_trans dt cheap, fun r hr => ok r (supply r hr)⟩
    · by_cases live : ∃ r ∈ rs, key r = k
      · obtain ⟨x, _, _⟩ := live
        refine ⟨relabel (lift u) (old k u), ?_, ?_⟩
        · rw [(relabelCorrect (lift u) bits x _).1]
          exact short k u
        · intro r hr eq
          have prev : r ∈ stay := (List.mem_append.mp hr).resolve_left
            (fun hy => changed ⟨r,hy,eq⟩)
          rw [(relabelCorrect (lift u) bits r _).2, ← eq, correct r prev u]
      · have sameDepth (t : Tree Q A) : depth (relabel (lift u) t) = depth t := by
          induction t with
          | leaf => rfl
          | ask q l r il ir => simp [depth,relabel,il,ir]
        refine ⟨relabel (lift u) (old k u), by rw [sameDepth]; exact short k u, ?_⟩
        intro r hr eq
        exact False.elim (live ⟨r,hr,eq⟩)
  obtain ⟨code, good⟩ := Classical.axiomOfChoice
    (fun k => Classical.axiomOfChoice (localCode k))
  exact ⟨code, fun k u => (good k u).1, fun r hr u => (good (key r) u).2 r hr rfl⟩

/-- The exact cutoff. Its degenerate value for zero occupied classes
does not affect any nonempty deployed table. -/
def cutoff (d f s : Nat) : Nat := if s ≤ f then 1 else (d + f) / (f+1)

def capacity (d f s : Nat) : Nat := if s ≤ f then d else f

theorem quota (d f s : Nat) : d ≤ cutoff d f s * (capacity d f s + 1) := by
  unfold cutoff capacity
  by_cases h : s ≤ f
  · simp [h]
  · simp only [if_neg h]
    have eq := Nat.div_add_mod (d + f) (f+1)
    have lt : (d + f) % (f+1) < f+1 := Nat.mod_lt _ (Nat.succ_pos f)
    rw [Nat.mul_comm]
    omega

/-- Single-phase compilation with the advertised cutoff. A pair records
the deleted source ID and its own chosen cheaper replacement. The bound
on the roster uses the deployed class count, never the archive menu size. -/
theorem compile {menu kept stay gone : List R} {bits : R → Q → Bool} {key : R → K}
    {s f d : Nat} {cost : R → Int} {options : R → List R}
    (archive : Frozen menu bits key s)
    (stock : Supply menu kept gone bits cost (cutoff d f s) options)
    (retained : stay ⊆ kept) (unique : ((gone ++ stay).map bits).Nodup)
    (count : gone.length + stay.length ≤ d)
    (old : K → U → Tree Q A) (goal : (Q → Bool) → U → A) (lift : U → A → B)
    (short : ∀ k u, depth (old k u) ≤ f)
    (correct : ∀ r ∈ stay, ∀ u, run bits r (old (key r) u) = goal (bits r) u) :
    ∃ ps : List (R × R), ∃ code : K → U → Tree Q B,
      Packed kept stay gone bits key cost (capacity d f s) ps ∧
      chosen ps ++ stay ⊆ kept ∧
      (chosen ps ++ stay).map bits = (gone ++ stay).map bits ∧
      (∀ k u, depth (code k u) ≤ f) ∧
      ∀ r ∈ chosen ps ++ stay, ∀ u,
        run bits r (code (key r) u) = lift u (goal (bits r) u) := by
  obtain ⟨ps, p⟩ := place archive stock (Nat.le_trans count (quota d f s))
  have limit : capacity d f s ≤ f ∨ s ≤ f := by
    by_cases h : s ≤ f
    · exact .inr h
    exact .inl (by simp [capacity, h])
  obtain ⟨code, dt, works⟩ := rebuild archive stock.inside retained unique p limit
    old goal lift short correct
  refine ⟨ps, code, p, ?_, ?_, dt, works⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (fun hx => p.output hx) (fun hx => retained hx)
  · simp only [List.map_append, p.bitmap]

end RAMPrice
#print axioms RAMPrice.identify
#print axioms RAMPrice.relabelCorrect
#print axioms RAMPrice.room
#print axioms RAMPrice.injection
#print axioms RAMPrice.place
#print axioms RAMPrice.borrow
#print axioms RAMPrice.rebuild
#print axioms RAMPrice.quota
#print axioms RAMPrice.compile

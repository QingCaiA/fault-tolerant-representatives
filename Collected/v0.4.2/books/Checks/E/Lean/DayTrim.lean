import Std

/-!
The same retained subtable works for every edge of a deployment.
A source list contains at most one representative per occupied bitmap.
For this lemma only its length upper bound is needed. The station and
private writes are the arbitrary function key, and the slow decoder
uses that key and the true bitmap. The fast entry for one key may be
a whole family of bounded probe trees indexed by today's ban.
-/
namespace DayTrim

variable {R W K P : Type}

theorem nodupBound {xs ys : List K} (h : xs.Nodup)
    (sub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp h
    have hit := sub x (by simp)
    have sm : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have ne : a ≠ x := by
        intro he
        exact hx (he ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (sub a (by simp [ha]))
    have bound := ih hn sm
    rw [List.length_erase_of_mem hit] at bound
    have pos := List.length_pos_of_mem hit
    rw [List.length_cons]
    omega

theorem fresh (key : R → K) (pool used : List R)
    (h : (pool.map key).Nodup) (lt : used.length < pool.length) :
    ∃ y ∈ pool, key y ∉ used.map key := by
  apply Classical.byContradiction
  intro bad
  have sub : ∀ a ∈ pool.map key, a ∈ used.map key := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact Classical.byContradiction (fun miss => bad ⟨y, hy, miss⟩)
  have b := nodupBound h sub
  simp only [List.length_map] at b
  omega

theorem archiveDistinct (key : R → K) (read : K → R) (pool : List R)
    (hn : pool.Nodup) (ok : ∀ x ∈ pool, read (key x) = x) :
    (pool.map key).Nodup := by
  induction pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro bad
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp bad
      have yx : y = x := by
        calc
          y = read (key y) := (ok y (by simp [hy])).symm
          _ = read (key x) := congrArg read eq
          _ = x := ok x (by simp)
      exact hx (yx ▸ hy)
    · exact ih hxs (fun y hy => ok y (by simp [hy]))

def trim (classes : List W) (menu : W → List R) : List R :=
  classes.flatMap fun w => (menu w).take classes.length

theorem trimBound (classes : List W) (menu : W → List R) :
    (trim classes menu).length ≤ classes.length * classes.length := by
  have aux (ws : List W) (d : Nat) :
      (ws.flatMap fun w => (menu w).take d).length ≤ ws.length * d := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, List.length_take,
          List.length_cons, Nat.succ_mul]
      omega
  exact aux classes classes.length

def serves (bitmap : R → W) (key : R → K) (accept : P → W → Prop)
    (fast : K → P) (xs : List R) : Prop :=
  ∀ x ∈ xs, accept (fast (key x)) (bitmap x)

theorem preserveEdge (classes : List W) (menu : W → List R)
    (bitmap : R → W) (key : R → K) (slow : K → W → R)
    (accept : P → W → Prop) (fast : K → P) (sources : List R)
    (unique : ∀ w, (menu w).Nodup)
    (typed : ∀ w, ∀ x ∈ menu w, bitmap x = w)
    (archive : ∀ w, ∀ x ∈ menu w, slow (key x) w = x)
    (eligible : ∀ x ∈ sources, bitmap x ∈ classes ∧ x ∈ menu (bitmap x))
    (bound : sources.length ≤ classes.length)
    (works : serves bitmap key accept fast sources) :
    ∃ (out : List R) (updated : K → P),
      out.map bitmap = sources.map bitmap ∧
      (∀ y ∈ out, y ∈ trim classes menu) ∧
      serves bitmap key accept updated out := by
  classical
  have aux (todo prior : List R) (decoder : K → P)
      (inMenu : ∀ x ∈ todo, bitmap x ∈ classes ∧ x ∈ menu (bitmap x))
      (size : prior.length + todo.length ≤ classes.length)
      (safe : serves bitmap key accept decoder (prior ++ todo)) :
      ∃ (out : List R) (updated : K → P),
        out.map bitmap = todo.map bitmap ∧
        (∀ y ∈ out, y ∈ trim classes menu) ∧
        serves bitmap key accept updated (prior ++ out) := by
    induction todo generalizing prior decoder with
    | nil => exact ⟨[], decoder, rfl, by simp, safe⟩
    | cons x xs ih =>
      obtain ⟨hasClass, hasRow⟩ := inMenu x (by simp)
      let pool := (menu (bitmap x)).take classes.length
      have next :
          ∃ (y : R) (newCode : K → P), y ∈ pool ∧ bitmap y = bitmap x ∧
            serves bitmap key accept newCode ((y :: prior) ++ xs) := by
        by_cases kept : x ∈ pool
        · refine ⟨x, decoder, kept, rfl, ?_⟩
          intro r hr
          apply safe r
          simp only [List.mem_append, List.mem_cons] at hr ⊢
          exact hr.elim (fun z => z.elim (fun h => .inr (.inl h)) Or.inl)
            (fun h => .inr (.inr h))
        · have enough : classes.length ≤ (menu (bitmap x)).length := by
            apply Nat.le_of_not_ge
            intro tooSmall
            exact kept (by unfold pool; rw [List.take_of_length_le tooSmall]; exact hasRow)
          have plen : pool.length = classes.length := by
            unfold pool
            rw [List.length_take, Nat.min_eq_left enough]
          have noDup := archiveDistinct key (fun k => slow k (bitmap x))
            (menu (bitmap x)) (unique _) (archive _)
          have distinct : (pool.map key).Nodup := by
            unfold pool
            rw [List.map_take]
            exact List.Nodup.sublist (List.take_sublist _ _) noDup
          have room : (prior ++ xs).length < pool.length := by
            rw [List.length_append, plen]
            rw [List.length_cons] at size
            omega
          obtain ⟨y, hy, free⟩ := fresh key pool (prior ++ xs) distinct room
          have same := typed (bitmap x) y (List.mem_of_mem_take hy)
          let newCode := fun k => if k = key y then decoder (key x) else decoder k
          refine ⟨y, newCode, hy, same, ?_⟩
          intro r hr
          rw [List.cons_append, List.mem_cons] at hr
          rcases hr with rfl | hr
          · simpa [newCode, same] using safe x (by simp)
          · have neq : key r ≠ key y := by
              intro eq
              exact free (List.mem_map.mpr ⟨r, hr, eq⟩)
            have old : r ∈ prior ++ (x :: xs) := by
              simp only [List.mem_append, List.mem_cons] at hr ⊢
              exact hr.elim Or.inl (fun h => .inr (.inr h))
            simpa [newCode, neq] using safe r old
      obtain ⟨y, newCode, hy, same, safe'⟩ := next
      have size' : (y :: prior).length + xs.length ≤ classes.length := by
        rw [List.length_cons] at size ⊢
        omega
      obtain ⟨rest, updated, align, sub, serve⟩ :=
        ih (y :: prior) newCode (fun r h => inMenu r (by simp [h])) size' safe'
      refine ⟨y :: rest, updated, by simp [same, align], ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact List.mem_flatMap.mpr ⟨bitmap x, hasClass, hy⟩
        · exact sub r hr
      · intro r hr
        apply serve r
        simp only [List.mem_append, List.mem_cons] at hr ⊢
        exact hr.elim (fun h => .inl (.inr h))
          (fun z => z.elim (fun h => .inl (.inl h)) Or.inr)
  simpa using aux sources [] fast eligible (by simpa using bound) (by simpa using works)

/-! After clearing the common denominator of the input leaf prices,
local prices may be signed integers. The inequality to the parent
minimum uses an actual combination of minimum-price children. -/
theorem minimumBit (left right mLeft mRight mParent : Int)
    (hl : mLeft ≤ left) (hr : mRight ≤ right)
    (hp : mParent ≤ mLeft + mRight) :
    left + right = mParent ↔
      left = mLeft ∧ right = mRight ∧ mLeft + mRight = mParent := by
  omega

end DayTrim

#print axioms DayTrim.nodupBound
#print axioms DayTrim.fresh
#print axioms DayTrim.archiveDistinct
#print axioms DayTrim.trimBound
#print axioms DayTrim.preserveEdge
#print axioms DayTrim.minimumBit

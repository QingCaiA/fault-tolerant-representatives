import DayTrim

/-! E.4. The clock argument once the two moving markers and the common phase
    have been obtained. The offsets can be chosen independently. The proof
    uses the finite orbit of the triple, with no enumeration of input graphs. -/
namespace RAMRotation

private theorem combine {x y p : Nat} (h : Nat.gcd x y = 1)
    (a : x ∣ p) (b : y ∣ p) : x*y ∣ p := by
  have l := Nat.gcd_mul_lcm x y
  rw [h, Nat.one_mul] at l
  rw [← l]
  exact Nat.lcm_dvd a b

private theorem fourOdd {m : Nat} (odd : m % 2 = 1) : Nat.gcd 4 m = 1 := by
  rw [Nat.gcd_rec]
  have r : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases r with h|h <;> rw [h] <;> decide

theorem clockDivides {m n p : Nat} (om : m % 2 = 1) (on' : n % 2 = 1)
    (co : Nat.gcd m n = 1) (t : 4 ∣ p) (x : m ∣ p) (y : n ∣ p) :
    4*m*n ∣ p := by
  have l := combine (fourOdd om) t x
  have r := combine (fourOdd on') t y
  obtain ⟨q, rfl⟩ := t
  have a := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) l
  have b := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) r
  rw [Nat.mul_assoc]
  exact Nat.mul_dvd_mul (Nat.dvd_refl 4) (combine co a b)

private theorem diff {x y k : Nat} (eq : x % k = y % k) : k ∣ y - x := by
  have hx := Nat.mod_add_div x k
  have hy := Nat.mod_add_div y k
  have a : k ∣ k*(y/k) - k*(x/k) := Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have t : y-x = k*(y/k) - k*(x/k) := by omega
  rw [t]
  exact a

abbrev Triple := Nat × Nat × Nat

def clock (m n a b c t : Nat) : Triple :=
  ((a+t)%4, (b+t)%m, (c+t)%n)

theorem returnIff {m n : Nat} (om : m % 2 = 1) (on' : n % 2 = 1)
    (co : Nat.gcd m n = 1) (a b c i p : Nat) :
    clock m n a b c i = clock m n a b c (i+p) ↔ 4*m*n ∣ p := by
  simp only [clock, Prod.mk.injEq, ← Nat.add_assoc]
  constructor
  · rintro ⟨u,v,w⟩
    have t := diff u
    have x := diff v
    have y := diff w
    simp only [Nat.add_sub_cancel_left] at t x y
    exact clockDivides om on' co t x y
  · intro hp
    have l : 4*m ∣ p := Nat.dvd_trans (Nat.dvd_mul_right _ _) hp
    have r : n ∣ p := Nat.dvd_trans (Nat.dvd_mul_left _ _) hp
    have s : 4 ∣ p := Nat.dvd_trans (Nat.dvd_mul_right _ _) l
    have t : m ∣ p := Nat.dvd_trans (Nat.dvd_mul_left _ _) l
    have f : ∀ x k, k ∣ p → x % k = (x+p) % k := by
      rintro x k ⟨z,hz⟩
      rw [hz, Nat.add_mul_mod_self_left]
    exact ⟨f _ _ s, f _ _ t, f _ _ r⟩

private theorem boxMap {α β : Type} (f : α → β) (xs : List α)
    (nodup : xs.Nodup) (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,ns⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ns (fun y hy z hz => inj y (by simp [hy]) z (by simp [hz]))⟩
    intro mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    have yx := inj y (by simp [hy]) x (by simp) eq
    exact nx (yx ▸ hy)

private def box (m n : Nat) : List Triple :=
  (List.range 4).flatMap fun t =>
    (List.range m).flatMap fun i => (List.range n).map fun j => (t,i,j)

private theorem boxSize (m n : Nat) : (box m n).length = 4*m*n := by
  have aux : ∀ (l : List Nat) (f : Nat → List Triple) (k : Nat),
      (∀ x, (f x).length = k) → (l.flatMap f).length = l.length*k := by
    intro l f k h
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.flatMap_cons, List.length_append, h, ih,
                                  List.length_cons, Nat.succ_mul, Nat.add_comm k]
  unfold box
  rw [aux _ _ (m*n), List.length_range, Nat.mul_assoc]
  intro x
  rw [aux _ _ n, List.length_range]
  intro j
  simp

private theorem inBox (m n t i j : Nat) (ht : t<4) (hi : i<m) (hj : j<n) :
    (t,i,j) ∈ box m n := by
  exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩⟩

theorem everyTriple {m n : Nat} (om : m % 2 = 1) (on' : n % 2 = 1)
    (co : Nat.gcd m n = 1) (a b c t i j : Nat) (ht : t<4) (hi : i<m) (hj : j<n) :
    ∃ u < 4*m*n, clock m n a b c u = (t,i,j) := by
  let P := 4*m*n
  let f := clock m n a b c
  have strict : ∀ u v, u < v → v < P → f u ≠ f v := by
    intro u v huv hv eq
    have r := (returnIff om on' co a b c u (v-u)).mp
      (by rw [Nat.add_sub_of_le (Nat.le_of_lt huv)]; exact eq)
    have big : P ≤ v-u := Nat.le_of_dvd (by omega) r
    omega
  have uniq : ((List.range P).map f).Nodup := by
    apply boxMap f _ List.nodup_range
    intro x hx y hy hxy
    have xlt := List.mem_range.mp hx
    have ylt := List.mem_range.mp hy
    rcases Nat.lt_trichotomy x y with h|h|h
    · exact False.elim (strict x y h ylt hxy)
    · exact h
    · exact False.elim (strict y x h xlt hxy.symm)
  have present : (t,i,j) ∈ (List.range P).map f := by
    apply Classical.byContradiction
    intro absent
    have more := List.nodup_cons.mpr ⟨absent,uniq⟩
    have size := DayTrim.nodupBound (ys := box m n) more (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact inBox _ _ _ _ _ ht hi hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact inBox m n _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)))
    rw [List.length_cons, List.length_map, List.length_range, boxSize] at size
    exact (Nat.not_succ_le_self P) size
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp present
  exact ⟨k,List.mem_range.mp hk,eq⟩
/- For a fixed phase and outgoing mark, none means the private P_k,
   some j means the shared Q_j. From the synchronization proof in the
   text we take the following constraints: B_i rules out P_i, C blocks
   all Q except Q_j, different H roles cannot both use Q_j, and a
   representative with the chosen record exists for every incoming mark. -/
abbrev Stock := Nat → Nat → Nat → Nat → Option Nat → Prop

structure Day (s : Stock) (m t i j g : Nat) where
  pick : Nat → Option Nat
  blocked : pick i ≠ none
  available : ∀ k < m, ∀ l, pick k = some l → l = j
  distinct : ∀ k < m, ∀ h < m, pick k = some j → pick h = some j → k = h
  forced : ∀ k < m, ∀ x < 3, s t k x g (pick k)

theorem forcedRecord {s : Stock} {m t i j g : Nat}
    (d : Day s m t i j g) (hi : i < m) (k : Nat) (hk : k < m) :
    d.pick k = if k = i then some j else none := by
  have a : d.pick i = some j := by
    cases h : d.pick i with
    | none => exact False.elim (d.blocked h)
    | some l => rw [d.available i hi l h]
  split
  · next eq => exact eq.symm ▸ a
  · next ne =>
    cases h : d.pick k with
    | none => rfl
    | some l =>
      have e := d.available k hk l h
      subst l
      exact False.elim (ne (d.distinct k hk i hi h a))

/-- Every stored H role at each of the 36 combinations of phase and marks
    needs both its private row and a separate row for every shared record. -/
theorem allBackups {s : Stock} {m n : Nat} (hm : 2 ≤ m)
    (om : m % 2 = 1) (on' : n % 2 = 1) (co : Nat.gcd m n = 1)
    (a b c : Nat)
    (run : ∀ u < 4*m*n, ∀ g < 3,
      Nonempty (Day s m ((a+u)%4) ((b+u)%m) ((c+u)%n) g))
    (t k x g : Nat) (ht : t < 4) (hk : k < m) (hx : x < 3) (hg : g < 3) :
    s t k x g none ∧ ∀ j < n, s t k x g (some j) := by
  have each (i j : Nat) (hi : i < m) (hj : j < n) :
      s t k x g (if k = i then some j else none) := by
    obtain ⟨u,hu,eq⟩ := everyTriple om on' co a b c t i j ht hi hj
    simp only [clock, Prod.mk.injEq] at eq
    obtain ⟨et,ei,ej⟩ := eq
    have d := run u hu g hg
    rw [et,ei,ej] at d
    obtain ⟨d⟩ := d
    have mem := d.forced k hk x hx
    rwa [forcedRecord d hi k hk] at mem
  constructor
  · by_cases zero : k = 0
    · simpa [zero] using each 1 0 (by omega) (by omega)
    · simpa [zero] using each 0 0 (by omega) (by omega)
  · intro j hj
    simpa using each k j hk hj

/- A prefix count forced by the two coordinate transitions. -/
theorem oneMarker (m : Nat) (x c : Nat → Nat) (start : c 0 = 0)
    (step : ∀ i < m, c (i+1) = c i + x i) (stop : c m = 1) :
    ((List.range m).map x).sum = 1 := by
  have snoc (l : List Nat) (v : Nat) : (l ++ [v]).sum = l.sum + v := by
    induction l with
    | nil => simp
    | cons z l ih => simp [ih, Nat.add_assoc]
  have all (i : Nat) (h : i ≤ m) : ((List.range i).map x).sum = c i := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have old := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, snoc, old,
          step i (by omega)]
  exact (all m (Nat.le_refl _)).trans stop
end RAMRotation
#print axioms RAMRotation.clockDivides
#print axioms RAMRotation.returnIff
#print axioms RAMRotation.everyTriple
#print axioms RAMRotation.forcedRecord
#print axioms RAMRotation.allBackups
#print axioms RAMRotation.oneMarker

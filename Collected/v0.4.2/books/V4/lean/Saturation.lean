import Std

/- Section 5: the compiler's one-step property is an explicit hypothesis. -/
namespace VolumeIV
variable {H Q W : Type}

def jump (ext : H → W → H) (test : H → W → Prop)
    (run : Q → W → Q → Prop) (h : H) (q : Q) (h' : H) (r : Q) : Prop :=
  ∃ w, test h w ∧ run q w r ∧ h' = ext h w

def pre (step : H → Q → H → Q → Prop) (acc : H → Q → Prop) (h : H) (q : Q) :=
  ∃ h' r, step h q h' r ∧ acc h' r

theorem same_boundary (ext : H → W → H) (test : H → W → Prop)
    (run : Q → W → Q → Prop) (tail : H → Q → Prop) (h : H) (q : Q) :
    pre (jump ext test run) tail h q ↔
    ∃ w r, test h w ∧ run q w r ∧ tail (ext h w) r := by
  constructor
  · rintro ⟨h', r, ⟨w, t, v, eq⟩, a⟩
    exact ⟨w, r, t, v, eq ▸ a⟩
  · rintro ⟨w, r, t, v, a⟩
    exact ⟨ext h w, r, ⟨w, t, v, rfl⟩, a⟩

inductive Finish (step : H → Q → H → Q → Prop) (tail : H → Q → Prop) :
    Nat → H → Q → Prop where
  | stop {h q} : tail h q → Finish step tail 0 h q
  | keep {j h q} : Finish step tail j h q → Finish step tail (j+1) h q
  | take {j h q h' r} : step h q h' r → Finish step tail j h' r →
      Finish step tail (j+1) h q

def hits (fs : List (H → Int)) (h : H) : Prop := ∃ f ∈ fs, f h ≠ 0

theorem reduce_one (fs : List (H → Int)) (g f m : H → Int) (hg : g ∈ fs)
    (h : H) :
    hits ((fun u => f u - m u * g u) :: fs) h ↔ hits (f :: fs) h := by
  by_cases z : g h = 0
  · simp [hits, z]
  · constructor <;> intro _ <;> exact ⟨g, List.mem_cons_of_mem _ hg, z⟩

theorem same_witness (f g : H → Int) :
    (∃ h, f h * g h ≠ 0) ↔ ∃ h, f h ≠ 0 ∧ g h ≠ 0 := by
  simp [Int.mul_eq_zero]

theorem rounds_exact (step : H → Q → H → Q → Prop)
    (tail : H → Q → Prop) (tables : Nat → Q → List (H → Int))
    (init : ∀ h q, hits (tables 0 q) h ↔ tail h q)
    (localStep : ∀ j h q, hits (tables (j+1) q) h ↔
      hits (tables j q) h ∨ pre step (fun u r => hits (tables j r) u) h q)
    (j : Nat) (h : H) (q : Q) :
    hits (tables j q) h ↔ Finish step tail j h q := by
  induction j generalizing h q with
  | zero =>
    rw [init]
    constructor
    · exact .stop
    · intro ok; cases ok with | stop t => exact t
  | succ j ih =>
    rw [localStep]
    constructor
    · rintro (stay | ⟨u,r,mv,a⟩)
      · exact .keep ((ih h q).mp stay)
      · exact .take mv ((ih u r).mp a)
    · intro ok
      cases ok with
      | keep t => exact .inl ((ih h q).mpr t)
      | take mv t => exact .inr ⟨_,_,mv,(ih _ _).mpr t⟩

theorem closed_contains_runs (step : H → Q → H → Q → Prop)
    (tail C : H → Q → Prop)
    (base : ∀ u r, tail u r → C u r)
    (closed : ∀ u r, pre step C u r → C u r)
    {j : Nat} {h : H} {q : Q} (ok : Finish step tail j h q) : C h q := by
  induction ok with
  | stop t => exact base _ _ t
  | keep _ ih => exact ih
  | take mv _ ih => exact closed _ _ ⟨_,_,mv,ih⟩

theorem spurious :
    (∃ r : Bool, r = true) ∧ (∃ r : Bool, r = false) ∧
       ¬ (∃ r : Bool, r = true ∧ r = false) := by decide

theorem window (a i P R J j c : Nat) (hW : a + (R + J*P + 1) ≤ i)
    (hc : 1 ≤ c) (hR : c ≤ R) (j1 : 1 ≤ j) (jJ : j ≤ J) :
    a + P + 1 ≤ i + P - j*P - c ∧ R < i + P - j*P ∧
    i + P - j*P ≤ i ∧ i - c < i := by
  have low := Nat.mul_le_mul_right P j1
  have high := Nat.mul_le_mul_right P jJ
  simp only [Nat.one_mul] at low
  omega

theorem append_bound (p a b h M : Nat) (hab : a+b ≤ M) (hh : h ≤ p+a) :
    p + a + b + h ≤ 2*p + 2*M := by omega

#print axioms same_boundary
#print axioms reduce_one
#print axioms same_witness
#print axioms rounds_exact
#print axioms closed_contains_runs
#print axioms spurious
#print axioms window
#print axioms append_bound
end VolumeIV

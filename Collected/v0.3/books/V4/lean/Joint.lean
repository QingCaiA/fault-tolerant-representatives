import Growth
import Fibre
import Anchor

namespace U24.Joint
open U24.Layer U24.Controlled

/-- The concrete upper bound for every finite prefix of the consumption process. -/
theorem prefix_cap (r n x : Nat) (hx : 64 ≤ x)
    (p : Nat → Nat → Nat)
    (size : ∀ i j, p i j ≤ times growth i x)
    (drop : ∀ i, i < n → Drop p (r + 1) i) :
    n ≤ F (2*r+5) x ∧ times growth n x ≤ F (2*r+5) x := by
  exact round_bound (by decide) growth_asc growth_large growth_cap (fun i => times growth i x)
    hx (fun _ => Nat.le_refl _) (fun _ => growth_strict _) p size r n drop

theorem uniform (r b x : Nat) (hx : 256 ≤ x) (hb : b ≤ x) :
    times (fun y => tower64 (height growth (r + 1) y)) (b + 1) x ≤
      diagonal (x+2*r+8) := by
  exact Nat.le_trans (concrete_phases r b x hx hb) (diagonal_bound _ _ _ (by omega) (by omega))

end U24.Joint


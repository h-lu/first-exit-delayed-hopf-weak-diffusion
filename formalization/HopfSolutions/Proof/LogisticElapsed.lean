module

public import HopfSolutions.Proof.LogisticThreshold

/-! Conversion between physical elapsed time and the coordinate of the observed profile. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

def height (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (t : ℝ) :=
  (fromVertex a b η χ X t - sc a η χ)/η^3

lemma from_height (he : 0 < η) (a b χ X t) :
    sc a η χ + η^3*height a b η χ X t = fromVertex a b η χ X t := by
  rw [height,mul_div_cancel₀ _ (pow_pos he 3).ne',add_sub_cancel]

lemma elapsed_height (he : 0 < η) (a b χ X t) :
    Transfer.elapsed a b η χ (height a b η χ X t) X = t := by
  rw [Transfer.elapsed,from_height he,fromVertex,add_sub_cancel_left,mul_div_cancel_left₀ _
    (eps_pos he).ne']

lemma at_elapsed (he : 0 < η) (a b χ X h) :
    fromVertex a b η χ X (Transfer.elapsed a b η χ h X) = sc a η χ + η^3*h := by
  rw [fromVertex,Transfer.elapsed,mul_div_cancel₀ _ (eps_pos he).ne',add_sub_cancel]

lemma height_elapsed (he : 0 < η) (a b χ X h) :
    height a b η χ X (Transfer.elapsed a b η χ h X) = h := by
  rw [height,at_elapsed he,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_pos he 3).ne']

def offset (a : Data) (b : Setup) (η : ℝ) :=
  η*(8*L η/(3*a.p) + b.Kstar/a.p)

lemma offset_zero (a b) : Tendsto (offset a b) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh : Tendsto (fun η => 8*(η*L η)/(3*a.p) + η*(b.Kstar/a.p)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_eta_L.const_mul 8).div_const (3*a.p)).add (hi.mul_const (b.Kstar/a.p)))
  exact hh.congr (fun _ => by unfold offset; ring)

lemma height_eq (ha : a.Valid) (he : 0 < η) (b χ X t) :
    height a b η χ X t = gap a η X + η*t - offset a b η := by
  have h := (Transfer.elapsed_eq ha he b χ (height a b η χ X t) X).symm.trans
    (elapsed_height he a b χ X t)
  unfold offset
  have h' := congrArg (fun z => η*z) h
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at h'
  linarith only [h']

lemma along (ha : a.Valid) (he : 0 < η) (hx : X ∈ sublevel a η b.g₀) (χ u t) :
    profile a b η χ u .mixed (height a b η χ X t) X =
      curve (plateau a η) (seed a b η χ u X * Real.exp (a.p*t)) := by
  rw [profile_eq (ha.plateau_pos he) hx,raw_elapsed ha he,elapsed_height he]

lemma beyond (ha : a.Valid) (he : 0 < η) (hx : X ∈ sublevel a η b.g₀)
    (ht : Timing a.p η (seed a b η χ u X) v t B) (s) :
    profile a b η χ u .mixed (height a b η χ X s) X =
      curve (plateau a η) (v * Real.exp (a.p*(s-t))) := by
  rw [along ha he hx,ht.translated]

end Logistic
end DelayedHopf

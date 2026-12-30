module

public import HopfSolutions.Proof.PicardInverse

/-! The original forcing and the slow drift analytically lifted to the same disks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}

def drift (a : Data) : Family := fun d t _ => ((era d.η d.s t-(plateau a d.η):ℝ):ℂ)
def supply (a : Data) : Family := fun d _ z => Modulated.supply a d.X z .direct 0
def feed (a : Data) := power 16*supply a

lemma drift_regular (a l r) : Regular l r (drift a) := by
  refine Eventually.of_forall fun d => ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => ?_⟩
  unfold drift era
  fun_prop

lemma drift_size (q : Regime a l) (r) : Size l r 16 (drift a) := by
  obtain ⟨_,K,_,hK,h⟩ := q.data
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with d hd t ht z _
  rw [drift,Complex.norm_real,Real.norm_eq_abs,scale_sixteen]
  exact hd.drift _ ht

lemma supply_radius (q : Regime a l) :
    ∀ᶠ d in l, ∀ z ∈ patch d 1, ‖z‖ < a.σ/4 := by
  have h := q.valid.σ_pos
  filter_upwards [q.vanishes.eventually shrink,q.vanishes.eventually
    (eta_tendsto.eventually_lt_const (by positivity : 0 < a.σ/4))] with d hs hd z hz
  exact ((in_width hs hz).trans (width_le d.small)).trans_lt hd

lemma supply_regular (q : Regime a l) : Regular l 1 (supply a) := by
  filter_upwards [supply_radius q] with d hd
  exact ⟨fun _ _ _ hz => Modulated.supply_an q.valid (hd _ hz) _ _ _,fun _ _ => continuousOn_const⟩

lemma supply_size (q : Regime a l) : Size l 1 0 (supply a) := by
  let B := a.μ*Initial.mass a.σ
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [supply_radius q] with d hd t _ z hz
  have hh := Modulated.supply_bound q.valid (hd z hz).le d.X .direct 0
  rw [pow_zero,mul_one] at hh
  rw [scale_zero,mul_one]
  exact hh.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))

lemma feed_real (a d t) (x : ℝ) :
    feed a d t x = (d.η:ℂ)^2 * forcing a (d.X+(x:Space)) := by
  simp only [feed,power,supply,Pi.mul_apply,scale_sixteen,Complex.ofReal_pow,
    Modulated.supply_real,source_zero,Channel.coeff,id_eq]

end Picard
end DelayedHopf

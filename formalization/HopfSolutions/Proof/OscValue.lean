module

public import HopfSolutions.Proof.OscDepth
public import HopfSolutions.Proof.SweepRead

/-! Transfer of the polynomial estimate to the fixed variation functional. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

def Agrees (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (V : Variations) :=
  ∀ X ∈ sublevel a η (3*b.g₀/2), ∀ F U, Transport a b η χ X u F U →
    ∀ Y, Mixed a b η χ X (Fast.projection a b η χ X U) b.ball Y →
      V η χ u X = DelayedHopf.variation η (Fast.projection a b η χ X U) Y

lemma agreement {V₀ : Variations} (hv : VariationLaw a b χ₀ V₀) :
    Uniform a χ₀ fun η χ u => Agrees a b η χ u V₀ :=
  hv b.ball le_rfl

open Sweep
variable {A₀ : Waves} {W₀ : Space → Factors} {v : Quad} {u₀ : Trajectory}
variable {h₀ g₀ : ℝ} {d₀ : Settings a χ₀ h₀ g₀}
variable (e : Family d₀ b η χ B X u₀ A₀ W₀ v)
local notation "F₀" => (frame a b η χ X)
local notation "T₀" => (triangle a (Frame.left F₀) (Frame.right F₀))
local notation "S₀" => (ball (0:ℂ) d₀.s)
local notation "m₀" => (bigDegree b η)
local notation "r₀" => (b.Rstar*η)
variable {V₀ : Variations}
include e

local notation "D₀" => (smallDegree η)
local notation "z₀" => ((Fast.tip a b η χ X:ℝ):ℂ)
local notation "U₀" => (fun w => e.U w z₀)
local notation "P₀" => (fun w => Fast.projection a b η χ X (e.U w))
local notation "c₀" => (deriv (delta a η X) ξ)
local notation "s₀" => (Initial.sectionTime a η (z₀+delta a η X ξ))

open Fast
local notation "Φ₀" => (fun w => fastSolution a b η χ X w (e.U w))
local notation "A₁" => (b.ball/2*Real.sqrt η)
local notation "C₁" => (Fast.rateCost a D*Real.sqrt η)
local notation "M₁" => (Fast.cubicCost χ₀)
local notation "H₁" => (η^2*Fast.forcingCost a)
local notation "r₁" => (Fast.width η)
local notation "T₁" => (Fast.terminal η)
local notation "G₁" => (model a η χ X z₀ ξ)
local notation "J₁" => (jump P₀ Φ₀)
local notation "K₁" => (4/d₀.s)

local notation "Q₁" => (scaled η P₀ Φ₀)
local notation "E₁" => (remainderCost a b B M₁ K₁ η)
local notation "L₁" => (5*lip a M₁)
local notation "Z₁" => (Sweep.projectCost d₀ b + Sweep.mixCost d₀ b D)

lemma value (q : Shift.Range d₀ b D B η) (hv : Agrees a b η χ u₀ V₀)
    (hx : |x| < d₀.s) (hx' : X+(x:Space) ∈ sublevel a η (3*b.g₀/2)) :
    V₀ η χ u₀ (X+(x:Space)) =
      tailNorm D₀ r₁ (Q₁ x .direct 0) + tailNorm D₀ r₁ (Q₁ x .reflected 0) := by
  have hs := e.small q.scale (show ‖(x:ℂ)‖ < d₀.s by simpa)
  rw [e.fast_real hx] at hs
  have hu := hv _ hx' _ _ (e.transport hx)
  rw [e.projected_real hx] at hu
  have hh := hu _ (mixed_of_small q.scale.env.small.1 hs)
  rw [hh,variation_eq,scaled_zero,scaled_zero]
  simp only [fastSolution,e.fast_real hx]
  rfl

lemma remainder_nn (q : Shift.Range d₀ b D B η) : 0 ≤ E₁ := by
  have he := q.scale.env.small.1
  have hp := d₀.positive
  have hm := (cubic_pos q.scale.env.phase).le
  have hh := last_nn q.scale.env.valid hm (show 0 ≤ K₁ by positivity) he
  have hl := discarded_nn q.scale.env.valid hm he
  have h₀ := (first_bound e q (ξ := 0) (by simpa using (half_pos hp).le)).nn
  unfold remainderCost totalError
  exact mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (add_nonneg h₀ hl) hh))

omit e in
lemma radius (hh : |x|+R ≤ d₀.s/2) (hz : ξ ∈ closedBall (x:ℂ) R) :
    ‖ξ‖ ≤ d₀.s/2 := by
  have hv := norm_le_norm_sub_add ξ (x:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hv
  rw [mem_closedBall,dist_eq_norm] at hz
  linarith

lemma disk (q : Shift.Range d₀ b D B η) (hc : 0 < χ₀)
    (hh : |x|+R ≤ d₀.s/2) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ ξ ∈ closedBall (x:ℂ) R, ‖e.mixedValue ξ‖ ≤ M)
    (hg : ∀ ξ ∈ closedBall (x:ℂ) R, ‖deriv (delta a η X) ξ‖ ≤ K) :
    Disk S₀ Q₁ D₀ r₁ x R (L₁*(K/η)) M Z₁ E₁ := by
  have hp := d₀.positive
  have he := q.scale.env.small.1
  have hm := lip_pos a (cubic_pos hc.le).le
  have hr := width_pos he
  have hv (w) (hw : w ∈ closedBall (x:ℂ) R) := radius hh hw
  have hs : closedBall (x:ℂ) R ⊆ S₀ := fun _ hw =>
    mem_ball_zero_iff.mpr ((hv _ hw).trans_lt (half_lt_self hp))
  have h₁ := Sweep.project_pos d₀ b
  have h₂ := Sweep.total_pos d₀ hc q.scale.env.bound b
  refine ⟨isOpen_ball,scaled_hol e q,hs,hr.le,by positivity,hM,by positivity,remainder_nn e q,
    fun _ hw => scaled_short e q (hs hw),fun _ hw => scaled_pair e q hc (hs hw),?_,?_⟩
  · intro w hw i
    cases i
    · rw [scaled_value]
      exact hf w hw
    rw [other_value e q (hs hw),Complex.norm_conj]
    exact hf _ (by
      rw [mem_closedBall,dist_eq_norm,← Complex.conj_ofReal x,← map_sub,Complex.norm_conj]
      rwa [← dist_eq_norm,← mem_closedBall])
  intro w hw
  apply (relative e q (hv w hw)).le
  have h₃ := Shift.pair_nn hr.le D₀ (Q₁ w)
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hg _ hw) he.le) (by positivity)) h₃) le_rfl


theorem control (q : Shift.Range d₀ b D B η) (hc : 0 < χ₀) (hv : Agrees a b η χ u₀ V₀)
    (hx : X+(x:Space) ∈ sublevel a η (3*b.g₀/2))
    (hh : |x|+R ≤ d₀.s/2) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ ξ ∈ closedBall (x:ℂ) R, ‖e.mixedValue ξ‖ ≤ M*A)
    (hg : ∀ ξ ∈ closedBall (x:ℂ) R, ‖deriv (delta a η X) ξ‖ ≤ K)
    (h₀ : Room η k C Z₁ E₁ d) (ha : k*η^d ≤ A) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hs : 0 < h) (hw : ((depth d:ℝ)+1)*h ≤ R) (ht : τ ∈ Icc η (η^(1/4:ℝ)))
    (hθ : r₁*(1/h+L₁*(K/η)) ≤ C*τ) :
    V₀ η χ u₀ (X+(x:Space)) ≤ 2*factor C M*τ*A := by
  have hp := ((disk e q hc hh (mul_nonneg hM hA) hK hf hg).control
    h₀ ha hA hC hM hs hw ht (width_eta q.scale.env.small) hθ)
  have hR : 0 ≤ R := (mul_nonneg (by positivity) hs.le).trans hw
  rw [value e q hv (by linarith only [hh,hR,d₀.positive] : |x| < d₀.s) hx]
  exact (add_le_add (hp .direct) (hp .reflected)).trans_eq (by ring)

end Oscillation
end DelayedHopf

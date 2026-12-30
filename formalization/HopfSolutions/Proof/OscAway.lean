module

public import HopfSolutions.Proof.OscCover

/-! The small-scale estimate away from the omitted intervals, also at neighboring points. -/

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

variable {Λ : Cover}

def stepCost (d : ℕ) (L K : ℝ) := 2*((depth d:ℝ)+1) + L*K
lemma stepCost_pos (d : ℕ) (hL : 0 ≤ L) (hk : 0 ≤ K) : 0 < stepCost d L K := by
  unfold stepCost
  positivity

lemma away_step (he : 0 < η) (d : ℕ) (L K : ℝ) :
    Fast.width η*(1/(η/2/((depth d:ℝ)+1))+L*(K/η)) =
      stepCost d L K*η^(1/4:ℝ) := by
  rw [Fast.width_eq he,stepCost]
  field_simp

lemma shift_disk (hy : |y| ≤ η/2) (hz : ξ ∈ closedBall (y:ℂ) (η/2)) : ‖ξ‖ ≤ η := by
  have hh := norm_le_norm_sub_add ξ (y:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  rw [mem_closedBall,dist_eq_norm] at hz
  linarith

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

local notation "C₂" => (stepCost d L₁ K₁)
local notation "W₂" => (2*factor C₂ (cost d K))

lemma away (q : Shift.Range d₀ b D B η) (hn : Named a b η χ u₀)
    (hc : 0 < χ₀) (hv : Agrees a b η χ u₀ V₀)
    (ht : Atlas a b η χ u₀ d r K Λ) (hr : η ≤ r) (hs : η ≤ d₀.s/2)
    (hh : Room η K⁻¹ C₂ Z₁ E₁ d)
    (hx : X ∉ omitted η Λ) (hy : |y| ≤ η/2) (hz : X+(y:Space) ∈ sublevel a η (3*b.g₀/2)) :
    let f := fun z => ‖(signal a b η χ u₀ z).1‖
    K⁻¹*η^d ≤ f (X+(y:Space)) ∧
    V₀ η χ u₀ (X+(y:Space)) ≤ W₂*η^(1/4:ℝ)*f (X+(y:Space)) ∧
    f X ≤ cost d K*f (X+(y:Space)) ∧ f (X+(y:Space)) ≤ cost d K*f X := by
  dsimp only
  have hp := d₀.positive
  have he := q.scale.env.small
  have hη := he.1
  have hg := (product_on e q hn ht hr hη (hs.trans_lt (half_lt_self hp)))
  obtain ⟨x,j,hj,hm⟩ := hg
  have hd (i) : 2*η ≤ |x-((Λ.disk j).Z i).re| :=
    le_of_not_gt (fun h => hx ⟨j,i,x,hj,h⟩)
  have hu : ‖(y:ℂ)‖ ≤ η := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  have h₀ : ‖((0:ℝ):ℂ)‖ ≤ η := by simpa using hη.le
  have hg₀ := hm.away he hd h₀
  have hg₁ := hm.away he hd hu
  have he₀ : e.mixedValue ↑(0:ℝ) = (signal a b η χ u₀ X).1 := by
    simpa using real_value e q hn (x := 0) (by simpa) (by
      simpa using Clock.sublevel_mono a η (by linarith [e.board.shape.margins.pos] :
        b.g₀ ≤ 3*b.g₀/2) e.near)
  have he₁ := real_value e q hn (by linarith : |y| < d₀.s) hz
  rw [← he₁,← he₀]
  refine ⟨hg₁.1,?_,hg₁.2 _ h₀,hg₀.2 _ hu⟩
  have hl := lip_pos a (cubic_pos hc.le).le
  have hk := stepCost_pos d (show 0 ≤ L₁ by positivity) (show 0 ≤ K₁ by positivity)
  have hw : η ≤ η^(1/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num : (1/4:ℝ) ≤ 1)
  apply control e q hc hv hz (R := η/2) (by linarith only [hs,hy]) (cost_pos d ht.pos).le
    (show 0 ≤ K₁ by positivity) (fun _ h => hg₁.2 _ (shift_disk hy h))
    (fun _ h => slope_cost e ((shift_disk hy h).trans hs))
    hh hg₁.1 (norm_nonneg _) hk.le (h := η/2/((depth d:ℝ)+1)) (by positivity)
    (mul_div_cancel₀ _ (by positivity)).le ⟨hw,le_rfl⟩ (away_step hη ..).le


lemma away_real (q : Shift.Range d₀ b D B η) (hn : Named a b η χ u₀)
    (hc : 0 < χ₀) (hv : Agrees a b η χ u₀ V₀)
    (ht : Atlas a b η χ u₀ d r K Λ) (hr : η ≤ r) (hs : η ≤ d₀.s/2)
    (hh : Room η K⁻¹ C₂ Z₁ E₁ d)
    (hx' : (x:Space) = X) (hx : X ∉ omitted η Λ) (hy : |y-x| ≤ η/2)
    (hz : (y:Space) ∈ sublevel a η (3*b.g₀/2)) :
    let f := fun z => ‖(signal a b η χ u₀ z).1‖
    min K⁻¹ (cost d K)⁻¹ * η^d ≤ f y ∧
    V₀ η χ u₀ y ≤ max W₂ (cost d K)*η^(1/4:ℝ)*f y ∧
    min K⁻¹ (cost d K)⁻¹ * f x ≤ f y ∧ f y ≤ max W₂ (cost d K)*f x := by
  have ha : X + ((y-x:ℝ):Space) = (y:Space) := by rw [← hx',AddCircle.coe_sub,add_sub_cancel]
  have h := away e q hn hc hv ht hr hs hh hx hy (by rwa [ha])
  dsimp only at h ⊢
  rw [ha,← hx'] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have he := q.scale.env.small.1
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans h₁,
    h₂.trans ?_,?_,h₄.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (by positivity)) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg _)).trans
    ((inv_mul_le_iff₀ (cost_pos d ht.pos)).mpr h₃)

end Oscillation
end DelayedHopf

module

public import HopfSolutions.Proof.FastProjectError

/-! Uniform polynomial estimates on each fixed multiple of the smaller radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

open Completion Emission
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {u₀ : Trajectory}

lemma width_room (a : Data) (ha : a.Valid) (hR : 0 < R) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), R*width η ∈ Ioc 0 (a.σ/4) ∧
      R*width η ≤ η ∧ Mesh η (R*width η) := by
  have hs := ha.σ_pos
  have hw := width_zero.const_mul R
  have hq := quarter_zero.const_mul R
  rw [mul_zero] at hw hq
  filter_upwards [eta_small,hw.eventually (ge_mem_nhds (by positivity : 0 < a.σ/4)),
    hq.eventually (ge_mem_nhds zero_lt_one),mesh_eventually hR] with η he h₁ h₂ hm
  refine ⟨⟨mul_pos hR (width_pos he.1),h₁⟩,?_,hm⟩
  rw [width_eq he.1,mul_left_comm]
  exact mul_le_of_le_one_right he.1.le h₂

def totalCost (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) (D : ℝ) :=
  residualCost a χ₀ D (b.ball/2) (evenCost a d₀.K (forcingCost a)) (forcingCost a)

structure Estimates (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) (D η χ r : ℝ)
    (u : Trajectory) (X : Space) : Prop where
  small : η ∈ Ioc 0 1
  radius : 0 < r
  init : Budget (smallDegree η) r (physicalCost d₀.ρ d₀.K * √η) (selected a b η χ u X)
  path : Path (Icc 0 (terminal η)) (smallDegree η) r (b.ball/2*√η) (solution a b η χ u X)
  even : ∀ t ∈ Icc 0 (terminal η), Budget (smallDegree η) r
    (η^2*evenCost a d₀.K (forcingCost a)) (evenPart (solution a b η χ u X t))
  projected : ∀ i, pnorm (smallDegree η) r (residual a η (source a X)
    (selected a b η χ u X) i) ≤ projectCost d₀ b * η^(8/3:ℝ)
  mixed : ∀ i, pnorm (smallDegree η) r (residual a η (source a X)
    (solution a b η χ u X 0) i) ≤ totalCost d₀ b D * η^3
  value : signal a b η χ u X = pair a η X (selected a b η χ u X) (solution a b η χ u X)

lemma total_pos (d₀ : UniformData a χ₀ h₀ g₀) (hc : 0 < χ₀) (hd : 0 < D) (b) :
    0 < totalCost d₀ b D := by
  have ha := d₀.margins.valid
  have hp := ha.p_pos
  have hk := d₀.levels.Kpos
  have hf := forcing_pos ha
  have hu := norm_pos_iff.mpr (Data.Valid.Λ_ne (a := a))
  have he : 0 ≤ evenCost a d₀.K (forcingCost a) := by unfold evenCost; positivity
  exact add_pos_of_pos_of_nonneg (div_pos hf hu)
    (div_nonneg (extra_nonneg ha hc.le hd.le he _) hp.le)


theorem estimates (fit : d₀.Fits B b) (hb : 0 < B) (hc : 0 < χ₀)
    (hp : 0 < b.ball) (hA : 8*physicalCost d₀.ρ d₀.K ≤ b.ball) :
    ∃ D > (0:ℝ), ∀ R > (0:ℝ), Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
      Estimates d₀ b D η χ (R*width η) u X := by
  have ha := d₀.margins.valid
  have h₁ := d₀.frames b fit.h fit.g fit.room
  have h₂ := degree_eventually ((degree_gt ..).le.trans fit.degree)
  obtain ⟨D,hD,hd⟩ := environment ha hc.le (d₀.D+(2+a.Y/a.p))
  refine ⟨D,hD,fun R hR => ?_⟩
  filter_upwards [hd,uniform_analysis fit hb,h₁,h₂,width_room a ha hR,terminal_small ha,
    force_eventually (heatCost a) (forcingCost a) (half_pos hp),
    shrink_eventually (heatCost a) (rateCost a D) (cubicCost χ₀) (b.ball/2),
    canonical fit hb hc hp hA le_rfl] with η he h hf hm hw ht hg hs hv χ hχ u hu X hx
  obtain ⟨e⟩ := h χ hχ u hu X
  have hy := (hf χ hχ X).real_bound (contains e hx)
  have hh := he.actual hy hχ hw.1 hw.2.2
  have hr : R*width η ∈ Icc 0 η := ⟨hw.1.1.le,hw.2.1⟩
  have hi := projected e hx hm hr
  have hu' : Small (actual a b η χ X) (smallDegree η) (R*width η) (terminal η)
      (heatCost a) (rateCost a D*√η) (cubicCost χ₀) (η^2*forcingCost a)
      (b.ball/2*√η) (projection a b η χ X e.U) :=
    ⟨hh,fun i => (hi.bound i).le (by
      linarith only [mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg η)]),hg,hs⟩
  have ho (i) := source_pnorm ha ⟨hw.1.1.le,hw.1.2⟩ X i (smallDegree η)
  have hev {t : ℝ} (ht : t ∈ Icc 0 (terminal η)) := even_bound ha he.normal hu' ho (projected_even e hx hm hr) ht
  refine ⟨he.small,hw.1.1,?_,?_,?_,?_,?_,(hv χ hχ u hu X hx).2.1⟩
  · rw [selected_eq e hx]; exact hi
  · rw [solution,selected_eq e hx]; exact hu'.path
  · rw [solution,selected_eq e hx]; exact fun _ h' => hev h'
  · rw [selected_eq e hx]; exact project_error e hx hm hr
  intro i
  rw [solution,selected_eq e hx]
  exact residual_bound he (z := ↑(tip a b η χ X))
    (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hy) hw.1.1 hw.2.2 hχ ht
    (forcing_pos ha).le ho hu'.path (fun _ h' => hev h') hu'.solves i

end Fast
end DelayedHopf

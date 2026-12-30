module

public import HopfSolutions.Proof.AmpTouch

/-! Uniform vertex data for every allowed mild solution, in the original narrow setup. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

open Emission Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {V₀ : Variations}
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "F₀" => (actual a b η χ X)
local notation "P₁" => (Fast.selected a b η χ u X)
local notation "S₁" => (Fast.solution a b η χ u X)
local notation "s₁" => (fromVertex a b η χ X)
local notation "s₂" => (Fast.tip a b η χ X)
local notation "P₀" => (plateau a η)
local notation "a₁" => (η^(8/3:ℝ))
local notation "ζ₁" => (((η^(8/3:ℝ):ℝ):ℂ) * Prod.fst (signal a b η χ u X))
local notation "V₂" => (V₀ η χ u X)
local notation "X₀" => (X ∈ sublevel a η b.g₀)
local notation "C₀" => (growthCost K)
local notation "x₀" => (a₁ * A)
local notation "A₁" => (K*Real.sqrt η)
local notation "s₀'" => (s₁ 0)

def scope (d₀ : UniformData a χ₀ h₀ g₀) := d₀.D+(2+a.Y/a.p)

structure Prices (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) (D K : ℝ) : Prop where
  size : 1 ≤ K
  phase : χ₀ ≤ K
  physical : physicalCost d₀.ρ d₀.K ≤ K
  ball : b.ball/2 ≤ K
  cubic : cubicCost χ₀ ≤ K
  force : forcingCost a ≤ K
  rate : rateCost a D ≤ K
  clock : price a (scope d₀ + 2) ≤ K

lemma prices (d₀ : UniformData a χ₀ h₀ g₀) (b D) : ∃ K, Prices d₀ b D K := by
  refine (show ∀ᶠ K : ℝ in atTop, Prices d₀ b D K from ?_).exists
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop χ₀,
    eventually_ge_atTop (physicalCost d₀.ρ d₀.K),eventually_ge_atTop (b.ball/2),
    eventually_ge_atTop (cubicCost χ₀),eventually_ge_atTop (forcingCost a),
    eventually_ge_atTop (rateCost a D),eventually_ge_atTop (price a (scope d₀+2))]
    with K h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

lemma absorb (a : Data) (K : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), heatCost a*(K*√η) ≤ 1 := by
  have ht := (Fast.sqrt_zero.const_mul K).const_mul (heatCost a)
  simp only [mul_zero] at ht
  exact ht.eventually_le_const zero_lt_one

theorem inputs (p : Transfer.Basis a b χ₀ B) (hc : δ ≤ χ₀)
    (hv : VariationLaw a b δ V₀) :
    ∃ K ≥ (1:ℝ), Uniform a δ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
      Input a b η χ u X V₀ K (Fast.selected a b η χ u X) (Fast.solution a b η χ u X) := by
  let d₀ := p.q.inner
  have ha := p.valid
  have hpos := p.q.pos
  have fit := p.q.cfg.fit
  have hb := p.q.cfg.pos
  have h₁ := d₀.frames b fit.h fit.g fit.room
  have h₂ := degree_eventually p.setup.2.2.2.2.1.le
  obtain ⟨D,_,hd⟩ := environment ha p.q.phase.le (scope d₀)
  obtain ⟨K,hK⟩ := prices d₀ b D
  refine ⟨K,hK.size,?_⟩
  filter_upwards [hd,uniform_analysis fit hb,h₁,h₂,width_room a ha zero_lt_one,
    force_eventually (heatCost a) (forcingCost a) (half_pos hpos),
    shrink_eventually (heatCost a) (rateCost a D) (cubicCost χ₀) (b.ball/2),
    canonical fit hb p.q.phase hpos p.q.ball le_rfl,forward ha (scope d₀) 2,
    p.accuracy b d₀,DelayedHopf.Oscillation.agreement hv,absorb a K]
    with η he h hf hm hw hg hs hC hW hA hV hH χ hχ u hu X hx
  have hχ' := hχ.trans hc
  obtain ⟨e⟩ := h _ hχ' _ hu X
  have hy := (hf _ hχ' X).real_bound (contains e hx)
  rw [one_mul] at hw
  have hh := he.actual hy hχ' hw.1 hw.2.2
  have hi := projected e hx hm ⟨hw.1.1.le,hw.2.1⟩
  rw [← selected_eq e hx] at hi
  have hu' : Small (actual a b η χ X) (smallDegree η) (width η) (terminal η)
      (heatCost a) (rateCost a D*√η) (cubicCost χ₀) (η^2*forcingCost a)
      (b.ball/2*√η) (Fast.selected a b η χ u X) :=
    ⟨hh,fun i => (hi.bound i).le (by
      linarith only [mul_le_mul_of_nonneg_right p.q.ball (Real.sqrt_nonneg η)]),hg,hs⟩
  obtain ⟨hmix,hsig,_⟩ := hC _ hχ' _ hu X hx
  have hr := reflected e hx
  have hss := Shift.solution hu'
  obtain ⟨_,hgain⟩ := angular e hx
  have hmoment := hss.smooth hgain (by intro i n hn; funext d; simp [Fast.actual,coefficients,hn])
  refine ⟨ha,he.small,hK.size,hχ'.trans hK.phase,?_,hH,hr,
    stable_rev hr hu' (left_mem_Icc.mpr (terminal_nn η)),?_,hmoment,?_,
    read he.small.1 hsig,variation_read e hx hmix.1 (hV _ hχ _ hu) p.q.lattice.1,
    touch e hx hK.physical (hA _ hχ' _ hu X e)⟩
  · intro t ht
    obtain ⟨ht₁,ht₂⟩ := hW b χ X hy t ht
    exact ⟨ht₁,ht₂.trans (mul_le_mul_of_nonneg_right hK.clock (sq_nonneg _))⟩
  · exact hi.le (mul_le_mul_of_nonneg_right hK.physical (Real.sqrt_nonneg _))
  · exact enlarge hss (mul_le_mul_of_nonneg_right hK.rate (Real.sqrt_nonneg _))
      hK.cubic (mul_le_mul_of_nonneg_left hK.force (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hK.ball (Real.sqrt_nonneg _))

end Amplify
end DelayedHopf

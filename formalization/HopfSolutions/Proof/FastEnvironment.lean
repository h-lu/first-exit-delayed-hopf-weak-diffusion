module

public import HopfSolutions.Proof.FastCost

/-! One uniform choice of coefficients and constants for bounded complex vertex times. -/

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

def cubicCost (χ₀ : ℝ) := 2*(1+χ₀)

lemma cubic_pos (hc : 0 ≤ χ₀) : 0 < cubicCost χ₀ := by unfold cubicCost; positivity

structure Environment (a : Data) (χ₀ K D η : ℝ) : Prop where
  valid : a.Valid
  small : η ∈ Ioc 0 1
  pos : 0 < N a η
  normal : Late.normal a η
  phase : 0 ≤ χ₀
  bound : 0 < D
  tune : ∀ z : ℂ, ‖z‖ ≤ K → ∀ t ∈ Icc 0 (terminal η), Scaled.Detuning a η D (z+(η:ℂ)*t)

lemma environment (ha : a.Valid) (hc : 0 ≤ χ₀) (K : ℝ) :
    ∃ D > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), Environment a χ₀ K D η := by
  obtain ⟨D,hD,hd⟩ := Scaled.detuning ha (K+1)
  refine ⟨D,hD,?_⟩
  filter_upwards [eta_small,hd,Band.N_bound ha,Late.normal_range ha,
    eta_time.eventually (ge_mem_nhds zero_lt_one)] with η he ht hn hh hs
  refine ⟨ha,⟨he.1,he.2.1⟩,hn.2.1,hh,hc,hD,fun z hz t ht' => ht _ ?_⟩
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg he.1.le,
    Real.norm_of_nonneg ht'.1]
  exact add_le_add hz ((mul_le_mul_of_nonneg_left
    (ht'.2.trans (le_add_of_nonneg_right zero_le_one)) he.1.le).trans hs)

variable {f : Channel → ℕ → ℂ}

def Admissible (a : Data) (χ₀ D H η r : ℝ) (F : System) :=
  Conditions F (smallDegree η) r (terminal η) (heatCost a) (rateCost a D*√η)
    (cubicCost χ₀) (η^2*H)

lemma Environment.admissible (h : Environment a χ₀ K D η) (hz : ‖z‖ ≤ K)
    (hc : |χ| ≤ χ₀) (hr : 0 < r) (hm : Mesh η r) (hp : 0 ≤ H)
    (hf : ∀ i, pnorm (smallDegree η) r (f i) ≤ H) :
    Admissible a χ₀ D H η r (coefficients a η χ z f) := by
  refine ⟨terminal_nn _,hr,heat_symbol h.valid h.normal,?_,
    mul_nonneg (rate_pos h.valid h.bound.le).le (Real.sqrt_nonneg _),
    fun t ht i n => spatial_total h.valid h.small h.pos h.normal hr hm
      (h.tune z hz t ht) χ f i n,(cubic_pos h.phase).le,?_,feed_control hf hp a η χ z⟩
  · intro i n
    simp only [coefficients,Emission.drift₀,Initial.sectionTime]
    fun_prop
  intro i
  simpa only [coefficients,norm_neg,Scaled.coeff_abs,cubicCost] using Iteration.beta_range hc

lemma Environment.actual (h : Environment a χ₀ K D η) (hy : |tip a b η χ X| ≤ K)
    (hc : |χ| ≤ χ₀) (hr : r ∈ Ioc 0 (a.σ/4)) (hm : Mesh η r) :
    Admissible a χ₀ D (forcingCost a) η r (actual a b η χ X) :=
  h.admissible (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hy) hc hr.1 hm
    (forcing_pos h.valid).le (fun i => source_pnorm h.valid ⟨hr.1.le,hr.2⟩ X i _)

end Fast
end DelayedHopf

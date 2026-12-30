module

public import HopfSolutions.Proof.PersistSheet

/-! Common initial data and the whole forward time rectangle for the persistence argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

def life (η : ℝ) := Icc 0 (1/η)

lemma interior (ha : a.Valid) (K : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t-(plateau a η)| ≤ K*η^2 → t ∈ Ioo (-a.T) (a.p+1) := by
  have h : Tendsto (fun η : ℝ => K*η^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.pow 2).const_mul K
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    (plateau_tendsto a).eventually_lt_const (by linarith : a.p < a.p+1/2),eta_small]
    with η h₁ h₂ he t ht
  exact ⟨by linarith only [(abs_le.mp ht).1,h₁,ha.one_lt_T,ha.plateau_pos he.1],
    by linarith only [(abs_le.mp ht).2,h₂,h₁]⟩

structure Ground (a : Data) (η χ : ℝ) (u : Trajectory) (x s A K D H : ℝ) : Prop where
  valid : a.Valid
  small : η ∈ Ioc 0 1
  phase : |χ| ≤ Spin.angle a
  cost : 0 < A
  size : 1 ≤ K
  sol : LocalPDE.Solution a η χ D H u
  time : ∀ t ∈ life η, era η s t ∈ Ioo (-a.T) (a.p+1)
  drift : ∀ t ∈ life η, |era η s t-(plateau a η)| ≤ K*η^2
  sheets : ∀ y : ℝ, |y-x| ≤ η/4 → ∃ f, Sheet a η u y s A f

theorem ground (q : Exit.Base a b χ₀ v d J V) :
    ∃ C₅ A K D H : ℝ, 0 < C₅ ∧ 0 < A ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
      ∀ x : ℝ, (x:Space) ∈ sublevel a η (b.g₀/2) → (x:Space) ∉ omitted η (J η χ u) →
        Ground a η χ u x (start a b η χ u x v C₅) A K D H := by
  obtain ⟨K,D,H,hw⟩ := q.supply
  obtain ⟨C₅,M,hc,_,h⟩ := together q hw
  have hA := price_pos a K M v
  refine ⟨C₅,price a K M v,K,D,H,hc,hA,hw.kp,?_⟩
  filter_upwards [eta_small,interior q.valid K,h,hw.uniform] with η he hi h₁ h₂ χ hχ u hu x hx hn
  have hh := h₁ _ hχ _ hu x hx hn
  have hx₀ := hh x (by simpa using (half_pos he.1).le)
  have he' : η ∈ Ioc 0 1 := ⟨he.1,he.2.1⟩
  exact ⟨q.valid,he',hχ.trans hw.phase,hA,hw.large,(h₂ _ hχ _ hu).1,
    fun _ ht => hi _ (hx₀.drift ht),fun _ ht => hx₀.drift ht,
    fun _ hy => sheet he' hA (fun _ hz => (hh _ hz).seed he.2.2.1) hy⟩

end Persist
end DelayedHopf

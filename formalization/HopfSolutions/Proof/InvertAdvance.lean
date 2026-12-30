module

public import HopfSolutions.Proof.InvertAsymptotic
public import HopfSolutions.Proof.LinearLaw
public import HopfSolutions.Proof.Rescale

/-! Uniform signed comparison between the nonlinear and linear first hits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Invert

open Peak Spatial
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {d : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : ℝ → ℝ} {S : Set ℝ}

variable {j₀ : Observer}
def Early (a : Data) (χ₀ : ℝ) (j : Observer) (ρ : ℝ) :=
  ∃ K > (0:ℝ), Uniform a χ₀ fun η _ u =>
    ∃ s, First a j u ρ s ∧ |s-sa a η| ≤ η^3*K

lemma peak_early (hp : PeakLaw a χ₀ ρ) : Early a χ₀ .peak ρ := by
  obtain ⟨K,_,hh⟩ := hp
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hh 1 zero_lt_one,log_scale K zero_lt_one] with η ht hg χ hc u hu
  obtain ⟨s,hs,hd,_⟩ := ht _ hc _ hu
  exact ⟨s,hs,hd.trans hg⟩

lemma rms_early (hb : BulkLaw a χ₀ h₁ ρ) (hp : PeakLaw a χ₀ ρ) :
    Early a χ₀ .rms ρ := by
  obtain ⟨k,K,hk,hK,hh⟩ := hb.2
  obtain ⟨M,hM,ht⟩ := peak_early hp
  refine ⟨M+K,add_pos hM hK,?_⟩
  filter_upwards [hh 1 zero_lt_one,ht,eta_small] with η hh' ht' he χ hc u hu
  obtain ⟨s,t,hs,ht₁,_,_,h₀,h₂⟩ := hh' _ hc _ hu
  obtain ⟨s',hs',h₃⟩ := ht' _ hc _ hu
  rw [← First.unique hs hs'] at h₃
  have h₄ : |t-s| ≤ K*η^3 := by
    rwa [abs_of_nonneg ((mul_pos hk (pow_pos he.1 3)).le.trans h₀)]
  exact ⟨t,ht₁,(abs_sub_le ..).trans ((add_le_add h₄ h₃).trans_eq (by ring))⟩

lemma advance (ha : a.Valid) (hl : ClockExists a) (hr : 0 < ρ) (hg : Early a χ₀ j₀ ρ) :
    Advance a χ₀ j₀ ρ := by
  obtain ⟨R,_,h⟩ := Band.linearLaw ha j₀ hr
  obtain ⟨_,K,_,hK,h₀⟩ := h R le_rfl
  obtain ⟨M,hM,hh⟩ := hg
  obtain ⟨B,hB,h₁'⟩ := hl
  have hp := ha.p_pos
  have hy := ha.Y_pos
  let A := K+M+B+a.Y/a.p
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [eta_small,h₀,hh,h₁',(linCenter_large ha).eventually (eventually_gt_atTop A)]
    with η he hf hg' hm ht χ hc u hu
  obtain ⟨s,hs,h₃⟩ := hg' _ hc _ hu
  obtain ⟨_,_,hw,t,_,_,_,hv⟩ := hf
  refine ⟨hw,fun v hv' => ?_⟩
  obtain ⟨r,hr',_,h₄⟩ := hv v hv'
  have h₅ := hm.2.2.1
  have h₆ := (pow_pos he.1 3)
  have h₇ : |(r-s)-η^3*linCenter a η| ≤ A*η^3 := by
    rw [sa,slow] at h₃
    rw [slow] at h₄
    unfold A
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₄).1,
      (abs_le.mp h₄).2,mul_le_mul_of_nonneg_left (abs_le.mp h₅).1 h₆.le,
      mul_le_mul_of_nonneg_left (abs_le.mp h₅).2 h₆.le,mul_pos h₆ (div_pos hy hp)]
  refine ⟨s,r,hs,hr',by linarith only [mul_lt_mul_of_pos_left ht h₆,(abs_le.mp h₇).1],?_⟩
  rwa [mul_div_assoc]


lemma advances (ha : a.Valid) (hg : LeadingLaws a χ₀ h₁ ρ₀) :
    (∀ ρ ∈ Ioc 0 (√a.p), Advance a χ₀ .peak ρ) ∧
    (∀ ρ ∈ Ioc 0 ρ₀, Advance a χ₀ .rms ρ) := by
  obtain ⟨hr,hl,_,hp,_,_,hb⟩ := hg
  exact ⟨fun ρ hρ => advance ha hl hρ.1 (peak_early (hp ρ hρ)),
    fun ρ hρ => advance ha hl hρ.1 (rms_early (hb ρ hρ)
      (hp ρ ⟨hρ.1,hρ.2.trans hr.2.2.2.1.le⟩))⟩

end Invert
end DelayedHopf

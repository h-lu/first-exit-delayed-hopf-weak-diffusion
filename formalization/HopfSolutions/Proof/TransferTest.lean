module

public import HopfSolutions.Proof.TransferPhase

/-! Equivalence of vanishing on arbitrary sample sequences via subsequence extraction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Transfer

open Emission Completion

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s u L₀ M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample}

def fieldTest (a : Data) (o : Sample) := interference a o.η o.χ o.X

lemma test_limit (h : Family a b seq atTop) (hy : Converges a b seq Y) :
    Tendsto (fun j => fieldTest a (seq j)) atTop (𝓝 (test a Y.r)) :=
  ((test_cont a).continuousAt.tendsto.comp hy.2.1).congr'
    (h.ok.mono fun _ ho => (test_eq ho.2.2.2.2).symm)

lemma sent_test (h : Family a b seq atTop) (hy : Converges a b seq Y)
    (hs : SentSignal a b seq Y) :
    Tendsto (fun j => (seq j).Q a b) atTop (𝓝 0) ↔
      Tendsto (fun j => fieldTest a (seq j)) atTop (𝓝 0) := by
  have he := test_limit h hy
  obtain ⟨hn,_,S,c,_,_,_,hq,hℒ,_⟩ := hs
  have hv : -Complex.I * Complex.Gamma (1/3) / (2*π) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) gamma_ne)
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rw [blend_input (h.settles hy).units.1,mul_assoc (Y.input a .direct),← mul_add] at hℒ
  change Complex.exp c * (Y.input a .direct*test a Y.r) = _ at hℒ
  rw [hq]
  constructor
  · intro hz
    rw [hz,mul_zero] at hℒ
    have ht := (mul_eq_zero.mp ((mul_eq_zero.mp hℒ).resolve_left
      (Complex.exp_ne_zero _))).resolve_left hn
    rwa [ht] at he
  intro hl
  rw [tendsto_nhds_unique he hl,mul_zero,mul_zero] at hℒ
  exact (mul_eq_zero.mp hℒ.symm).resolve_left hv

theorem sample_test [l.IsCountablyGenerated] (h : Family a b ω l) (law : RadiationLaw a b χ₀) :
    Tendsto (fun j => (ω j).Q a b) l (𝓝 0) ↔
      Tendsto (fun j => fieldTest a (ω j)) l (𝓝 0) := by
  constructor <;> intro ht <;> apply tendsto_of_subseq_tendsto <;> intro ns hn
  · have hf := h.comp hn
    obtain ⟨⟨ms,Y,hm,hy⟩,_⟩ := law.2.2 _ hf.eta hf.phase hf.ok
    have hg := hf.comp hm.tendsto_atTop
    have hs := (law.2.2 _ hg.eta hg.phase hg.ok).2 Y hy
    exact ⟨ms,(sent_test hg hy hs.2.2).mp (ht.comp (hn.comp hm.tendsto_atTop))⟩
  have hf := h.comp hn
  obtain ⟨⟨ms,Y,hm,hy⟩,_⟩ := law.2.2 _ hf.eta hf.phase hf.ok
  have hg := hf.comp hm.tendsto_atTop
  have hs := (law.2.2 _ hg.eta hg.phase hg.ok).2 Y hy
  exact ⟨ms,(sent_test hg hy hs.2.2).mpr (ht.comp (hn.comp hm.tendsto_atTop))⟩

end Transfer
end DelayedHopf

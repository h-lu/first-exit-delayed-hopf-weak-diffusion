module

public import HopfSolutions.Proof.SendFactors

/-! Recovery of the common translation from a single fundamental at positive frequency. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

lemma near_exp (t : ℂ) :
    ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), Complex.log (Complex.exp (t*x)) = t*x := by
  have ht : Tendsto (fun x : ℝ => (t*x).im) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun x : ℝ => (t*x).im) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos)
    Real.pi_pos)] with x hx
  exact Complex.log_exp hx.1 hx.2.le

lemma near_unit {A C : Spectrum} (h : OddSystem t A C) :
    ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), A x 1 ≠ 0 := by
  have ht : Tendsto (fun x => A x 1) (𝓝[>] (0:ℝ)) (𝓝 (A 0 1)) := by
    apply (Arc.atMode 1).continuous.continuousAt.tendsto.comp
    exact (h.1 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT zero_lt_one)
  have he : A 0 1 ≠ 0 := by simp [h.2.2.1.1]
  exact ht.eventually (eventually_ne_nhds he)

theorem translation_unique (ha : a.Valid) (law : ArcLaw)
    (ht : Translation a b Y t) (hc : Translation a b Y c) : t = c := by
  obtain ⟨A,C,hA,hU⟩ := ht
  obtain ⟨A',C',hA',hU'⟩ := hc
  have hx := ((law.1 a.p (Ioo_subset_Icc_self ha.p_mem)).1.1 A C A' C' hA hA').1
  obtain ⟨γ,hγ⟩ := exists_gt b.Kstar
  obtain ⟨x,hx₁,hx₂,hx₃,hx₄⟩ := ((near_unit hA).and ((near_exp t).and ((near_exp c).and
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one)))).exists
  have he := ((hU γ hγ).1 1 x hx₄).2.trans ((hU' γ hγ).1 1 x hx₄).2.symm
  rw [← hx (Ioc_subset_Icc_self hx₄)] at he
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx₄.1.ne')
  rw [← hx₂,← hx₃,mul_right_cancel₀ hx₁ he]

end Emission
end DelayedHopf

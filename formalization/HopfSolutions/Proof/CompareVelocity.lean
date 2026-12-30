module

public import HopfSolutions.Proof.CompareLevel

/-! A bound on the time derivative at each fixed scale, uniform up to both traces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

open Heat Wiener

lemma velocity {ha : a.Valid} (he : 0 < η) (hk : 0 < K)
    (hu : Sol a η (cut ha η (-beta χ) K) u₀) :
    ∃ A, ∀ s ∈ Ioo (-a.T) (a.p+1), ‖deriv u₀ s‖ ≤ A := by
  let F := cut ha η (-beta χ) K ∘ u₀
  let f := mode a η F
  let g := dt a η F
  have hc : Continuous F := hu.data_cont hk
  have hf : Regular a F 1 := regular_cut ha η _ hk (hu.regular he hk 1)
  have hm : Major a f (1+2) := gain ha he hf
  have hd : Major a g 1 := dt_major ha he hf
  obtain ⟨m,hms,hb⟩ := hd.mono (Nat.zero_le _)
  refine ⟨∑' j, m j,fun s hs => ?_⟩
  have hv := synth_dt (hm.mono (show 1 ≤ 1+2 by decide)) hd
    (fun j t => deriv_mode hc a η t j) hs
  have ht : HasDerivAt u₀ (synth (g s)) s :=
    hv.congr_of_eventuallyEq (hu.2.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))
  rw [ht.deriv]
  have hi : s ∈ a.window := mem_Icc_of_Ioo hs
  have hj : ∀ j, ‖g s j • (fourier j : Profile)‖ ≤ m j := by
    intro j
    simpa only [pow_zero,one_mul,norm_smul,fourier_norm,mul_one] using hb j s hi
  have hjs := hms.of_nonneg_of_le (fun _ => norm_nonneg _) hj
  exact (norm_tsum_le_tsum_norm hjs).trans (hjs.tsum_le_tsum hj hms)

end LocalPDE
end DelayedHopf

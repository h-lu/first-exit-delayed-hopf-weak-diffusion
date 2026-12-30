module

public import HopfSolutions.Proof.SendProduct

/-! The limiting complex velocity before dividing out the two phases. -/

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

def target (a : Data) (Y : Inner) (i : Channel) (n : ℤ) (z : ℂ) :=
  -(i.coeff a.Λ * symbol n * actual Y a z (kind n) i n -
    interaction (actual Y a z) (kind n) i n + if n = 0 then forcing a Y.X else 0)/a.Λ

lemma actual_sum (a : Data) (Y : Inner) (z : ℂ) (ht : ‖Y.t‖ = 1) : summed (actual Y a z) := by
  intro q i
  apply Summable.of_norm
  have hh := (Arc.summed (field Y q i z)).norm
  simpa only [actual,rotate,norm_mul,norm_zpow,ht,one_zpow,mul_one] using
      hh.mul_right ‖factor a Y.r q i‖


namespace Settles
variable [l.NeBot] (h : Settles a b ω l Y)
include h

lemma packed_limit (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (ht : Tendsto ζ l (𝓝[half b] z)) :
    Tendsto (fun j => packed (physical a (ω j) (ζ j))) l (𝓝 (packed (actual Y a z))) := by
  apply tendsto_pi_nhds.mpr
  intro q
  apply tendsto_pi_nhds.mpr
  intro i
  exact converge ((h.toFamily.arrival fit hb ht).mono fun _ hj => hj.phys q i)
    (h.move_phys fit hb hz ht q i)

lemma nonlin_limit (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (ht : Tendsto ζ l (𝓝[half b] z)) (q i n) :
    Tendsto (fun j => nonlinear (ω j).η q ((ω j).U ((ω j).time a (ζ j))) i n 0) l
      (𝓝 (interaction (actual Y a z) q i n)) := by
  have hv : ∀ᶠ j in l, summed (physical a (ω j) (ζ j)) :=
    (h.toFamily.arrival fit hb ht).mono fun _ hj q i => (hj.phys q i).summed zero_lt_one
  have hu := h.packed_limit fit hb hz ht
  have hf := actual_sum a Y z h.units.2
  have hr : Tendsto (fun j => packed (reverse (physical a (ω j) (ζ j)))) l
      (𝓝 (packed (reverse (actual Y a z)))) :=
    tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mp hu (!p)
  have h₁ := interaction_limit hu hf hv q i n
  have h₂ := interaction_limit hr (fun p => hf (!p))
    (hv.mono (fun _ hj p => hj (!p))) (!q) i n
  have he : Tendsto (fun j => ((ω j).η:ℂ)^4) l (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h.limit).pow 4
  simp_rw [interaction_eq]
  simpa only [zero_mul,add_zero] using h₁.add (he.mul h₂)

lemma leading_limit (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (ht : Tendsto ζ l (𝓝[half b] z)) (i n) :
    Tendsto (fun j => leading a (ω j) i n (ζ j)) l (𝓝 (target a Y i n z)) := by
  have hc : Continuous (fun χ => Channel.coeff i (beta χ)) := by
    cases i <;> simp only [Channel.coeff,beta] <;> fun_prop
  have hc' : Tendsto (fun j => i.coeff (beta (ω j).χ)) l (𝓝 1) := by
    have he : i.coeff (beta 0) = 1 := by cases i <;> simp [Channel.coeff,beta]
    rw [← he]
    exact hc.continuousAt.tendsto.comp h.phase
  have hs : Tendsto (fun j => if n = 0 then forcing a (ω j).X else 0) l
      (𝓝 (if n = 0 then forcing a Y.X else 0)) := by
    split
    · exact (forcing_cont d₀.margins.valid).continuousAt.tendsto.comp h.X
    exact tendsto_const_nhds
  have hv := (h.move_phys fit hb hz ht (kind n) i n).const_mul (i.coeff a.Λ * symbol n)
  simpa only [leading,main,target,one_mul] using
    ((hv.sub (hc'.mul (h.nonlin_limit fit hb hz ht (kind n) i n))).add hs).neg.div_const a.Λ
end Settles

end Emission
end DelayedHopf

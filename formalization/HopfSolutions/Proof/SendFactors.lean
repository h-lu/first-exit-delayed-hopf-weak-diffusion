module

public import HopfSolutions.Proof.SendOutgoing
public import HopfSolutions.Proof.Source

/-! Nonzero normalized input and the diffusion ratio of the reflected source. -/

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

lemma force_ne (ha : a.Valid) (X : Space) : forcing a X ≠ 0 := by
  have he := source_positive ha X
  intro hn
  simp [hn] at he

lemma input_ne (ha : a.Valid) (hr : ‖Y.r‖ = 1) (i : Channel) :
    Y.input a i ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (force_ne ha _))
    (mul_ne_zero (coeff_ne i a) (normal_ne (unit_ne hr) a i))

lemma input_ratio (ha : a.Valid) (hr : ‖Y.r‖ = 1) :
    ‖Y.input a .reflected / Y.input a .direct‖ = Real.exp (π*a.p) := by
  have hf := norm_ne_zero_iff.mpr (force_ne ha Y.X)
  have hv := norm_ne_zero_iff.mpr (Data.Valid.Λ_ne (a := a))
  simp only [Inner.input,normalizer,Channel.coeff,id_eq,norm_div,norm_neg,norm_mul,
    Complex.norm_conj,Complex.norm_I,hr,one_mul,mul_one,div_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show -a.p*π/2 = -(a.p*π/2) by ring,Real.exp_neg,
    show π*a.p = a.p*π/2+a.p*π/2 by ring,Real.exp_add]
  field_simp

end Emission
end DelayedHopf

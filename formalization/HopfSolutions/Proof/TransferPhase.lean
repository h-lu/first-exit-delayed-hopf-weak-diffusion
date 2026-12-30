module

public import HopfSolutions.Proof.TransferClock

/-! The combined phase is fixed by the product of both phase matches. -/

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

def blend (a : Data) (z : ℂ) := arc a.p * Real.exp (π*a.p) * z^2
def test (a : Data) (z : ℂ) := ell₁ a.p + blend a z * ell₂ a.p

lemma phase_sq (ht : MatchPhase a η χ X z t) :
    z^2 = Complex.exp (-Complex.I*χ*Real.log η)*polar a η χ X .plus*polar a η χ X .minus := by
  have u := ht.2.2 .plus
  have v := ht.2.2 .minus
  rw [Side.sign,zpow_one] at u
  rw [Side.sign,zpow_neg_one] at v
  have h : t ≠ 0 := unit_ne ht.2.1
  have e : z^2 = (z*t)*(z*t⁻¹) := by field_simp
  rw [e,u,v]
  rw [show -Complex.I*(χ:ℂ)*Real.log η =
      -Complex.I*χ*Real.log η/2 + -Complex.I*χ*Real.log η/2 by ring,Complex.exp_add]
  ring_nf

lemma test_eq (ht : MatchPhase a η χ X z t) : interference a η χ X = test a z := by
  rw [interference,test,blend,phase_sq ht]
  ring

lemma blend_input (hr : ‖Y.r‖ = 1) :
    Y.input a .reflected = Y.input a .direct * blend a Y.r := by
  have hv : a.Λ ≠ 0 := Data.Valid.Λ_ne
  have hw : conj a.Λ ≠ 0 := by simpa
  have he : arc a.p = a.Λ / conj a.Λ := by
    simp [arc,Data.Λ,sub_neg_eq_add]
  have hn := unit_ne hr
  simp only [Inner.input,normalizer,Channel.coeff,id_eq,blend,he]
  rw [show -a.p*π/2 = -(a.p*π/2) by ring,Real.exp_neg,
    show π*a.p = a.p*π/2+a.p*π/2 by ring,Real.exp_add]
  push_cast
  have hd := Complex.ofReal_ne_zero.mpr (Real.exp_pos (a.p*π/2)).ne'
  field_simp

lemma test_cont (a : Data) : Continuous (test a) := by unfold test blend; fun_prop

lemma gamma_ne : Complex.Gamma (1/3) ≠ 0 := by
  rw [show (1/3:ℂ)=((1/3:ℝ):ℂ) by norm_num,Complex.Gamma_ofReal]
  exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'

end Transfer
end DelayedHopf

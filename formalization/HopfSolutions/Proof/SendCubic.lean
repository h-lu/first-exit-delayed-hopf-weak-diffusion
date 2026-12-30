module

public import HopfSolutions.Proof.SendPoint

/-! After rescaling, the cubic and its first variation survive on opposite parities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

def nonlinear (η : ℝ) (q : Bool) (J : Jet) :=
  let O := raw η true J
  let E := raw η false J
  if q then cubic O + (η:ℂ)^4 • Tracks.tangent E O
  else Tracks.tangent O E + (η:ℂ)^4 • cubic E

lemma nonlinear_exact (he : 0 < η) (h : Lines J) (hn : accepts q n) (i : Channel) (d : ℕ) :
    cubic J i n d / weight η q = nonlinear η q J i n d := by
  have ho := part_lines h η true
  have hv := part_lines h η false
  have hh : (Real.sqrt η:ℂ)^2 = η := by exact_mod_cast Real.sq_sqrt he.le
  have hη := Complex.ofReal_ne_zero.mpr he.ne'
  rw [scaled_cubic he h hn,nonlinear,raw_true he,raw_false,Scaled.cubic_smul ho,
    Tracks.tangent_smul hv ho]
  have ht := Scaled.tangent_smul ho hv (Real.sqrt η:ℂ) 1
  rw [one_smul,hh,mul_one] at ht
  cases q <;> simp only [weight,scale,reaction,Bool.false_eq_true,ite_false,ite_true,ht,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,pow_succ (Real.sqrt η:ℂ) 2,hh] <;>
    field_simp

lemma nonlinear_mass (h : Budget η r m w K J) (q : Bool) :
    Mass m w (nonlinear η q J) (4*K^3) := by
  have ho := raw_mass h true
  have hv := raw_mass h false
  have hp := h.Kpos
  have he := pow_le_one₀ h.range.ep.le h.range.eta (n := 4)
  cases q
  · apply ((ho.tangent hv h.radius).add ((hv.cubic h.radius).smul _) h.radius.le).mono
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg h.range.ep.le]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ K^3 by positivity)]
  apply ((ho.cubic h.radius).add ((hv.tangent ho h.radius).smul _) h.radius.le).mono
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg h.range.ep.le]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ K^3 by positivity)]

def tri (f g h : ℤ → ℂ) : ℤ → ℂ := conv (conv f g) h

lemma triple_const (J J₁ J₂ : Jet) (i : Channel) (n : ℤ) :
    Tracks.triple J J₁ J₂ i n 0 =
      tri (line J i 0) (line J₁ i 0) (line J₂ i.other 0) n := by simp [Tracks.triple,tri]

lemma tangent_const (J J₁ : Jet) (i : Channel) (n : ℤ) :
    Tracks.tangent J J₁ i n 0 =
    2*tri (line J i 0) (line J₁ i 0) (line J i.other 0) n +
      tri (line J i 0) (line J i 0) (line J₁ i.other 0) n := by
  simp only [Tracks.tangent,Pi.add_apply,triple_const,tri,two_mul]
  rw [show conv (line J₁ i 0) (line J i 0) = conv (line J i 0) (line J₁ i 0) from
    DiscreteConvolution.addRingConvolution_comm ..]

end Emission
end DelayedHopf

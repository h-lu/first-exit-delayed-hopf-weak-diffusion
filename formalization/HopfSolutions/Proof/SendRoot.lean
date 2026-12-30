module

public import HopfSolutions.Proof.SendRead

/-! Principal logarithms in the right half-plane and the normalization of both root factors. -/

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

lemma red (ha : a.Valid) : 0 < a.Λ.re := by simpa [Data.Λ] using ha.p_pos

lemma right_ne (hz : 0 < z.re) : z ≠ 0 := by
  intro he
  simp [he] at hz

lemma right_log (hz : 0 < z.re) (ht : 0 < t.re) :
    Complex.log (z/t) = Complex.log z - Complex.log t := by
  have hu := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hv := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ht))
  have h : Complex.exp (Complex.log z - Complex.log t) = z/t := by
    rw [Complex.exp_sub,Complex.exp_log (right_ne hz),Complex.exp_log (right_ne ht)]
  rw [← h,Complex.log_exp] <;> rw [Complex.sub_im,Complex.log_im,Complex.log_im] <;> linarith

lemma pow_zero (ha : a.Valid) (hz : 0 < z.re) (i : Channel) :
    Branch.powFactor 0 i (z/a.Λ) = root a / (6*z)^(1/2:ℂ) := by
  have hn := right_ne hz
  have hl := right_ne (red ha)
  rw [Branch.pow_expand (div_ne_zero hn hl),right_log hz (red ha),root,
    Complex.cpow_def_of_ne_zero hl,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hn),
    show (6:ℂ) = ((6:ℝ):ℂ) by norm_num,Complex.log_ofReal_mul (by norm_num) hn,
    ← Complex.exp_sub]
  have hc : i.coeff (beta 0) = 1 := by cases i <;> simp [Channel.coeff,beta]
  rw [hc]
  congr 1
  ring

lemma sqrt_log (he : 0 < η) : (Real.sqrt η:ℂ) = Complex.exp (Real.log η / (2:ℂ)) := by
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_div,← Complex.ofReal_exp,
    ← Real.log_sqrt he.le,Real.exp_log (Real.sqrt_pos.mpr he)]

lemma pow_eta (he : 0 < η) (hz : z ≠ 0) (χ : ℝ) (i : Channel) :
    (Real.sqrt η:ℂ)*Branch.powFactor χ i (η*z) =
      i.coeff (Complex.exp (-Complex.I*χ*Real.log η/2))*Branch.powFactor χ i z := by
  have he' := Complex.ofReal_ne_zero.mpr he.ne'
  rw [sqrt_log he,Branch.pow_expand (mul_ne_zero he' hz),Branch.pow_expand hz,
    Complex.log_ofReal_mul he hz,← Complex.exp_add]
  cases i <;> simp only [Channel.coeff,beta,id_eq,← Complex.exp_conj,map_div₀,
    map_mul,map_neg,map_ofNat,map_add,map_one,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
    <;> congr 1 <;> ring

end Emission
end DelayedHopf

module
public import HopfStatements.Signal
public import HopfSolutions.Proof.SendRoot

/-! The phase matching removes the possibly unbounded product of phase and logarithm before taking limits. -/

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

lemma conj_unit {c : ℂ} (h : ‖c‖ = 1) : conj c = c⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

lemma phase_eq (h : o.Valid a b) (i : Channel) (j : Side) :
    Complex.I * Real.exp (match i with
      | .direct => a.p * π / 2
      | .reflected => -(a.p * π / 2)) *
      i.coeff (polar a o.η o.χ o.X j) *
      i.coeff (Complex.exp (-Complex.I * o.χ * Real.log o.η / 2)) =
    normalizer a o.r i * o.t ^ lane i j := by
  have hm := h.2.2.2.2
  have he : ∀ x y : ℂ, i.coeff x * i.coeff y = i.coeff (x*y) := by
    cases i <;> simp [Channel.coeff]
  rw [mul_assoc,he,← hm.2.2 j]
  cases i
  · exact (mul_assoc ..).symm
  simp only [normalizer,Channel.coeff,lane,map_mul,map_zpow₀,
    conj_unit hm.1,conj_unit hm.2.1,zpow_neg,inv_zpow,div_eq_mul_inv,neg_mul]
  ring

def nominal (a : Data) (χ : ℝ) (z : ℂ) (i : Channel) (n : ℤ) :=
  if |n| = 1 then Branch.powFactor χ i (z/a.Λ)/root a else 0

lemma nominal_at (h : o.Valid a b) (hz : 0 < z.re) (i : Channel) (j : Side) :
    nominal a o.χ z i (lane i j) =
      Real.sqrt o.η * diagonal a o.η o.χ o.X (o.η*(z/a.Λ)) i j /
        rotate a o.r o.t true i (lane i j) := by
  have hp := h.2.2.2.2
  have hn := rotate_ne (unit_ne hp.1) (unit_ne hp.2.1) a true i (lane i j)
  have hs := root_ne a
  have hw := div_ne_zero (right_ne hz) (Data.Valid.Λ_ne (a := a))
  rw [nominal,ite_eq_left (lane_abs i j),eq_div_iff hn,rotate,factor,ite_eq_left rfl]
  simp only [diagonal]
  rw [mul_left_comm (Real.sqrt o.η:ℂ),show (6 * ((o.η:ℂ)*(z/a.Λ)))^(-i.coeff (beta o.χ)/2) =
    Branch.powFactor o.χ i (o.η*(z/a.Λ)) by rfl,pow_eta h.1 hw,
    ← mul_assoc _ (i.coeff _)]
  have he := phase_eq h i j
  cases i <;> rw [he] <;> field_simp <;> ring

lemma Family.nominal_limit (h : Family a b ω l) (ha : a.Valid) (hz : 0 < z.re)
    (i n) : Tendsto (fun j => nominal a (ω j).χ z i n) l (𝓝 (firstOdd z n)) := by
  have he : Continuous (fun χ => nominal a χ z i n) := by
    unfold nominal
    split
    · simp_rw [Branch.pow_expand (div_ne_zero (right_ne hz) (right_ne (red ha)))]
      cases i <;> simp only [Channel.coeff,beta] <;> fun_prop
    exact continuous_const
  have hv : nominal a 0 z i n = firstOdd z n := by
    rw [nominal,pow_zero ha hz,firstOdd,fundamentals]
    split
    · have := root_ne a
      field_simp
    simp
  rw [← hv]
  exact he.continuousAt.tendsto.comp h.phase

end Emission
end DelayedHopf

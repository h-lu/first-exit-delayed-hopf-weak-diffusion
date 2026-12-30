module

public import HopfSolutions.Proof.PacketPhase

/-! An entire finite Fourier sum with the original plus intensity and its reflected minus intensity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Packet

open Complex (I)

variable {a : Data} {η : ℝ}

def osc (m : ℤ) (z : ℂ) := Complex.exp (m * z * I)

def series (a : Data) (η : ℝ) (z : ℂ) :=
  ∑ m ∈ offsets a η, site a η m * osc m z

lemma smooth (a : Data) (η : ℝ) : Differentiable ℂ (series a η) := by
  unfold series osc
  fun_prop

lemma plus (ha : a.Valid) (hη : 0 < η) (x : ℝ) :
    Cwave a η .plus x = Complex.exp (ph a η (N a η) * I) * series a η x := by
  simp only [Cwave,incident,Side.sign,one_mul,slow,mul_zero,add_zero,series,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  change input a η (N a η + m) * _ = _
  rw [input_eq ha hη,Band.wave_real,osc,Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc]

lemma reflected (a : Data) (η x : ℝ) : Cwave a η .minus x = Cwave a η .plus (-x : ℝ) := by
  simp only [Cwave,incident,Side.sign,one_mul,neg_one_mul,slow,mul_zero,add_zero]
  apply Finset.sum_equiv (Equiv.neg ℤ)
  · intro i
    simp only [Equiv.neg_apply,Band.mem_offsets,abs_neg]
  intro i _
  have he := Band.F_even a η 0 (N a η + -i)
  rw [Band.F_zero,Band.F_zero,show -(N a η + -i) = -N a η + i by omega] at he
  rw [he,Band.wave_real,Band.wave_real,Equiv.neg_apply,Int.cast_neg,neg_mul_neg]

lemma norm_plus (ha : a.Valid) (hη : 0 < η) (x : ℝ) : ‖Cwave a η .plus x‖ = ‖series a η x‖ := by
  rw [plus ha hη x,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

lemma norm_minus (ha : a.Valid) (hη : 0 < η) (x : ℝ) : ‖Cwave a η .minus x‖ = ‖series a η (-x)‖ := by
  rw [reflected,norm_plus ha hη,Complex.ofReal_neg]

def active (a : Data) (η : ℝ) (m : ℤ) :=
  if m ∈ offsets a η then site a η m else 0

lemma sum_active (a : Data) (η : ℝ) (z : ℂ) :
    HasSum (fun m => active a η m * osc m z) (series a η z) := by
  have h : ∀ m ∉ offsets a η, active a η m * osc m z = 0 := fun m hm => by simp [active,hm]
  convert (hasSum_sum_of_ne_finset_zero h : HasSum _ _) using 1
  exact Finset.sum_congr rfl fun m hm => by simp [active,hm]

lemma damped (ha : a.Valid) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ m, ‖active a η m‖ ≤ K * Band.G k m := by
  obtain ⟨k,K,hk,hK,h⟩ := Band.gaussianBands ha
  refine ⟨k,K,hk,hK,?_⟩
  filter_upwards [h] with η hh m
  by_cases hm : m ∈ offsets a η
  · rw [active,ite_eq_left hm,norm_site]
    simpa only [Side.sign,one_mul,input,Band.G] using (hh.2 m hm).1 .plus
  rw [active,ite_eq_right hm,norm_zero]
  exact (mul_pos hK (Band.G_pos _ _)).le

end Packet
end DelayedHopf

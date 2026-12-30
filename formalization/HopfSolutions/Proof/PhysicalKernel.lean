module

public import HopfSolutions.Proof.EvenBalance

/-! Identification of the unhatted ℓ¹ kernels with the double integrals of the statement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


def physicalK (w : ℂ) (i j : Side) : Spectrum := fun x => Arc.phase w x • K w i j x
def common (w : ℂ) := physicalK w .plus .minus
def cross (w : ℂ) (i : Side) : Spectrum := fun x => (1/2:ℂ) • physicalK w i i x

variable {w : ℂ} {x : ℝ} {A B A' B' : Spectrum}

lemma physicalK_cont (hw : w ∈ zone) (i j : Side) : ContinuousOn (physicalK w i j) Span :=
  (phase_cont w).continuousOn.smul (K_cont hw i j)

lemma cross_cont (hw : w ∈ zone) (i : Side) : ContinuousOn (cross w i) Span :=
  (continuousOn_const (c := (1/2:ℂ))).smul (physicalK_cont hw i i)

lemma physicalK_norm (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) :
    ‖physicalK w i j x‖ ≤ 2 := by
  rw [physicalK,norm_smul]
  exact (mul_le_mul (phase_est hw hx).1 (kernel_bound hw i j (disk_unit hx)) (norm_nonneg _)
    (by norm_num)).trans (by norm_num)
lemma cross_norm (hw : w ∈ zone) (i : Side) (hx : x ∈ Span) : ‖cross w i x‖ ≤ 1 := by
  rw [cross,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [physicalK_norm hw i i hx]

lemma pair_phase (w : ℂ) (i j : Side) (x t : ℝ) :
    pair (odd w i) (odd w j) x t = Arc.phase w x • pairTerm w i j x t := by
  simp only [pair,odd,map_smul,_root_.smul_apply,Complex.ofReal_mul,pairTerm,prodHat]
  rw [smul_smul,mul_comm (Arc.phase w ((1-t)*x)),phase2,smul_smul]

lemma physicalK_eq (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) (n : ℤ) :
    physicalK w i j x n = volKernel (odd w i) (odd w j) 3 x n := by
  rw [volKernel,← double_eq (odd_cont hw i) (odd_cont hw j) hx]
  simp only [average2,pair_phase,integral_smul,physicalK,K,kernelHat,Arc.smul_apply]
  ring

lemma double_congr (ha : EqOn A A' Span) (hb : EqOn B B' Span) (hx : x ∈ Span) :
    double A B x = double A' B' x := by
  funext n
  unfold double
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  dsimp only
  rw [ha (in_time hx ht),hb (in_time hx (reflect_time ht))]

lemma volKernel_eq (hw : w ∈ zone) {i j : Side}
    (ha : EqOn A (odd w i) Span) (hb : EqOn B (odd w j) Span) (hx : x ∈ Span) :
    volKernel A B 3 x = (physicalK w i j x : ℤ → ℂ) := by
  funext n
  rw [physicalK_eq hw i j hx,volKernel,volKernel,double_congr ha hb hx]

lemma cross_eq (hw : w ∈ zone) {i : Side} (ha : EqOn A (odd w i) Span) (hx : x ∈ Span) :
    volKernel A A 6 x = (cross w i x : ℤ → ℂ) := by
  funext n
  rw [cross,Arc.smul_apply,physicalK_eq hw i i hx,volKernel,volKernel,double_congr ha ha hx]
  ring

structure Kernels (w : ℂ) (A C : Spectrum) : Prop where
  D : ∀ x ∈ Span, volKernel A C 3 x = (common w x : ℤ → ℂ)
  B : ∀ x ∈ Span, volKernel A A 6 x = (cross w .plus x : ℤ → ℂ)
  F : ∀ x ∈ Span, volKernel C C 6 x = (cross w .minus x : ℤ → ℂ)

lemma kernels (hw : w ∈ zone) (hn : ‖w‖ = 1) (hs : OddSystem w A B) : Kernels w A B := by
  obtain ⟨ha,hb⟩ := odd_unique hn hs (odd_system hw hn)
  exact ⟨fun _ => volKernel_eq hw ha hb,fun _ => cross_eq hw ha,fun _ => cross_eq hw hb⟩

end EvenFlow
end DelayedHopf

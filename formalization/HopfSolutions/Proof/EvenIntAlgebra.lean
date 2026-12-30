module

public import HopfSolutions.Proof.LapEven

/-! Exact equation for the transformed even primitive after subtracting the constant input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenIntegral

open Emission Bromwich EvenFlow

variable {a : Data} {b : Setup} {Y : Inner} {K x t v r B C L : ℝ} {z c w h k : ℂ} {n : ℤ}
variable {P Q R S D E U V : Spectrum} {A G H J : ℂ → Modes}

def source (h k : ℂ) (D E U V : Spectrum) (x : ℝ) :=
  prim U x + h • prim D x + k • prim E x + convTime D U x + convTime E V x

def force (h k : ℂ) (A G H J : ℂ → Modes) (z : ℂ) :=
  z⁻¹ • H z + h • (z⁻¹ • A z) + k • (z⁻¹ • G z) +
    Arc.mul (A z) (H z) + Arc.mul (G z) (J z)

lemma identity_mode (h : ℂ) (n : ℤ) :
    symbol n*pureMode h n = h*(if n = 0 then 1 else 0) := by
  rw [pureMode_apply]
  split
  · subst n; simp [symbol]
  simp

lemma divided_mul (A H : ℂ → Modes) (h z : ℂ) :
    Arc.mul (A z) (divided H h z) = z⁻¹ • Arc.mul (A z) (H z) - h • (z⁻¹ • A z) := by
  have he : Arc.mul (A z) (Arc.atom 0) = A z := by
    rw [Arc.mul_comm']
    exact Arc.ext fun j => by rw [Arc.atom_shift,sub_zero]
  rw [divided,map_smul,map_sub,pureMode,map_smul,he,smul_sub,smul_comm z⁻¹ h]

lemma divided_deriv (hH : DifferentiableAt ℂ H z) (hz : z ≠ 0) (h : ℂ) (n : ℤ) :
    deriv (fun s => divided H h s n) z =
      z⁻¹*deriv (fun s => H s n) z - z⁻¹*divided H h z n := by
  have hd : DifferentiableAt ℂ (fun s => H s n) z :=
    (Arc.atMode n).differentiableAt.comp z hH
  have ht := ((hasDerivAt_id' z).inv hz).mul (hd.hasDerivAt.sub_const (pureMode h n))
  change deriv (fun s => s⁻¹ * (H s n - pureMode h n)) z = _
  refine ht.deriv.trans ?_
  rw [Pi.inv_apply,divided,Arc.smul_apply,Arc.sub_apply]
  ring

lemma force_eq (hH : DifferentiableAt ℂ H z) (hz : z ≠ 0)
    (he : -w * deriv (fun s => H s n) z =
      symbol n*H z n + w*(Arc.mul (A z) (H z) n + Arc.mul (G z) (J z) n) -
      h*(if n = 0 then 1 else 0)) (k : ℂ) :
    w * -deriv (fun s => divided H h s n) z - symbol n * divided H h z n =
      w * force h k A G (divided H h) (divided J k) z n := by
  rw [divided_deriv hH hz,force,divided_mul,divided_mul]
  simp only [Arc.add_apply,Arc.smul_apply,Arc.sub_apply]
  rw [divided,Arc.smul_apply,Arc.sub_apply]
  rw [← identity_mode] at he
  linear_combination z⁻¹*he

end EvenIntegral
end DelayedHopf

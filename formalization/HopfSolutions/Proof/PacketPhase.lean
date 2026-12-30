module

public import HopfSolutions.Proof.PairBounds

/-! Exact phase of an incident mode relative to the central coefficient. Only a common unit scalar is removed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Packet

open Complex (I)

variable {a : Data} {η : ℝ}

def ph (a : Data) (η : ℝ) (j : ℤ) := (phase a η j (s₀ a η)).im
def input (a : Data) (η : ℝ) (j : ℤ) := incidentCoeff a η (s₀ a η) j
def slope (a : Data) (η : ℝ) := a.D * (s₀ a η - a.p + 2*a.p*omega a η (N a η))
def turn (a : Data) (η : ℝ) := (2 * N a η * slope a η) / (2*π)
def angle (a : Data) (η : ℝ) := 2 * π * Int.fract (turn a η)
def modPhase (a : Data) (η : ℝ) (m : ℤ) :=
  angle a η * m + slope a η * (m:ℝ)^2 -
    a.p * a.D^2 * (2*(η^2*N a η)*m + η^2*(m:ℝ)^2)^2

def site (a : Data) (η : ℝ) (m : ℤ) :=
  (‖input a η (N a η + m)‖:ℂ) * Complex.exp (modPhase a η m * I)

lemma phase_im (a : Data) (η : ℝ) (j : ℤ) :
    ph a η j = -(s₀ a η - a.p + a.p * omega a η j) * omega a η j / eps η := by
  unfold ph phase
  rw [show (2 : ℂ) * eps η = ((2 * eps η : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
  simp [pow_two,zeta]
  ring

lemma turn_decompose (a : Data) (η : ℝ) :
    2 * (N a η:ℝ) * slope a η =
      2*π*⌊turn a η⌋ + angle a η := by
  rw [angle,← mul_add,Int.floor_add_fract,turn,mul_div_cancel₀ _
    (show 2*π ≠ 0 by positivity)]

lemma phase_change (hη : 0 < η) (m : ℤ) :
    ph a η (N a η + m) = ph a η (N a η) + modPhase a η m +
      ((⌊turn a η⌋ * m : ℤ):ℝ) * (2*π) := by
  have e : angle a η = 2*(N a η:ℝ) * slope a η - 2*π*⌊turn a η⌋ :=
    by linarith [turn_decompose a η]
  rw [phase_im,phase_im,modPhase,e]
  unfold slope omega eps
  push_cast
  field_simp
  ring

lemma input_polar (ha : a.Valid) (hη : 0 < η) (j : ℤ) :
    input a η j = (‖input a η j‖:ℂ) * Complex.exp (ph a η j * I) := by
  let r := Real.sqrt (2 * π / η) * fhat a j
  have hr := mul_pos (show 0 < Real.sqrt (2*π/η) by positivity) (ha.fhat_pos j)
  change (r:ℂ) * Complex.exp (phase a η j (s₀ a η)) =
    (‖(r:ℂ) * Complex.exp (phase a η j (s₀ a η))‖:ℂ) * _
  rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul _ (Real.exp _),Complex.ofReal_exp,ph,mul_assoc,← Complex.exp_add,Complex.re_add_im]

lemma input_eq (ha : a.Valid) (hη : 0 < η) (m : ℤ) :
    input a η (N a η+m) = Complex.exp (ph a η (N a η) * I) * site a η m := by
  have ht : Complex.exp ((((⌊turn a η⌋ * m : ℤ):ℝ) * (2*π):ℝ) * I) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨⌊turn a η⌋ * m,by push_cast; ring⟩
  rw [input_polar ha hη,phase_change hη,Complex.ofReal_add,add_mul,Complex.exp_add,ht,mul_one,
    Complex.ofReal_add,add_mul,Complex.exp_add,site,mul_left_comm]

lemma norm_site (a : Data) (η : ℝ) (m : ℤ) :
    ‖site a η m‖ = ‖input a η (N a η + m)‖ := by simp [site]

end Packet
end DelayedHopf

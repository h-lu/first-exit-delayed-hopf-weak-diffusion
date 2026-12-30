module

public import HopfSolutions.Proof.PacketScale

/-! Limiting modulus from the full Gaussian band estimate, retaining both phase parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Packet

open Complex (I)

variable {a : Data} {ι : Type*} {l : Filter ι} {e : ι → ℝ} {ξ α : ℝ}

def A (a : Data) := 2 * π * a.μ^2 * a.D^4
def B (a : Data) := a.H^4*(1+a.p^2)/(16*a.c)
def q (a : Data) := 4 * a.D * a.c
def W (a : Data) (ξ : ℝ) := Real.sqrt (A a) * Real.exp ((B a - q a * ξ^2)/2)
def exponent (a : Data) (ξ : ℝ) (m : ℤ) := q a * ξ * m - q a / 2 * (m:ℝ)^2
def amp (a : Data) (ξ : ℝ) (m : ℤ) := W a ξ * Real.exp (exponent a ξ m)
def mode (a : Data) (ξ α : ℝ) (m : ℤ) :=
  (amp a ξ m:ℂ) * Complex.exp (((α*m - 4*a.p*a.D*(m:ℝ)^2:ℝ):ℂ) * I)

lemma A_pos (ha : a.Valid) : 0 < A a := by
  have hu := ha.μ_pos
  have hd := ha.D_pos
  unfold A
  positivity

lemma q_pos (ha : a.Valid) : 0 < q a := mul_pos (mul_pos (by norm_num) ha.D_pos) ha.c_pos

lemma W_pos (ha : a.Valid) (ξ : ℝ) : 0 < W a ξ :=
  mul_pos (Real.sqrt_pos.mpr (A_pos ha)) (Real.exp_pos _)

lemma amp_sq (ha : a.Valid) (ξ : ℝ) (m : ℤ) :
    amp a ξ m ^ 2 = A a * Real.exp (B a - q a * ((m:ℝ)-ξ)^2) := by
  rw [amp,W,mul_pow,mul_pow,Real.sq_sqrt (A_pos ha).le,mul_assoc,
    sq (Real.exp _),sq (Real.exp _),← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 2
  unfold exponent
  ring

lemma gaussian_shift (a : Data) (η : ℝ) (m : ℤ) :
    gaussian a η (N a η + m) = A a * Real.exp (B a - q a * ((m:ℝ)-shift a η)^2) := by
  unfold gaussian A B q shift
  push_cast
  ring_nf

lemma modulus_limit (ha : a.Valid) (he : Tendsto e l (𝓝[>] 0))
    (hx : Tendsto (fun k => shift a (e k)) l (𝓝 ξ)) (m : ℤ) :
    Tendsto (fun k => ‖input a (e k) (N a (e k) + m)‖) l (𝓝 (amp a ξ m)) := by
  obtain ⟨u,U,_,_,h⟩ := Band.gaussianBands ha
  have hg : Tendsto (fun k => gaussian a (e k) (N a (e k) + m)) l (𝓝 (amp a ξ m ^ 2)) := by
    simp only [gaussian_shift,amp_sq ha]
    exact ((((hx.const_sub (m:ℝ)).pow 2).const_mul (q a)).const_sub (B a)).rexp.const_mul (A a)
  have hb := (((tendsto_eta_L.comp he).const_mul U).mul_const (Band.G u m))
  rw [mul_zero,zero_mul] at hb
  have ht : Tendsto (fun k => ‖input a (e k) (N a (e k) + m)‖^2 -
      gaussian a (e k) (N a (e k) + m)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
    filter_upwards [he.eventually h,he.eventually (off_mem ha m)] with k h1 h2
    rw [Real.norm_eq_abs]
    simpa only [Function.comp_apply,mul_assoc,input,Band.G] using (h1.2 m h2).2
  have hp : 0 ≤ amp a ξ m := (mul_pos (W_pos ha ξ) (Real.exp_pos _)).le
  simpa only [sub_add_cancel,zero_add,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq hp] using
    (ht.add hg).sqrt

lemma active_limit (ha : a.Valid) (he : Tendsto e l (𝓝[>] 0))
    (hx : Tendsto (fun k => shift a (e k)) l (𝓝 ξ))
    (hα : Tendsto (fun k => angle a (e k)) l (𝓝 α)) (m : ℤ) :
    Tendsto (fun k => active a (e k) m) l (𝓝 (mode a ξ α m)) := by
  have h := (modulus_limit ha he hx m).ofReal.mul ((phase_limit ha he hα m).ofReal.mul_const I).cexp
  apply h.congr'
  filter_upwards [he.eventually (off_mem ha m)] with k hk
  rw [active,ite_eq_left hk]
  rfl

end Packet
end DelayedHopf

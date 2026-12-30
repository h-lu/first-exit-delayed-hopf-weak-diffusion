module

public import HopfSolutions.Proof.SendDrive

/-! The transported complex derivative, including the defect for either tilted velocity. -/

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

def mult (z : ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ z).restrictScalars ℝ
lemma mult_apply (z c : ℂ) : mult z c = c*z := rfl

lemma mult_norm (z : ℂ) : ‖mult z‖ ≤ ‖z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => by
    rw [mult_apply,norm_mul,mul_comm]

lemma mult_sub (z c : ℂ) : ‖mult z - mult c‖ ≤ ‖z-c‖ := by
  have hv : mult z - mult c = mult (z-c) := by
    ext w
    all_goals simp [mult_apply,mul_sub]
  rw [hv]
  exact mult_norm _

lemma linear_error {D₀ : ℂ →L[ℝ] ℂ} {g : ℂ} (h₁ : ‖D₀ 1-g‖ ≤ δ)
    (h₂ : ‖D₀ Complex.I-Complex.I*D₀ 1‖ ≤ δ) (w : ℂ) :
    ‖D₀ w - w*g‖ ≤ 2*‖w‖*δ := by
  have hd := (norm_nonneg _).trans h₁
  have hw : w = w.re • (1:ℂ) + w.im • Complex.I := by
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  have hh : D₀ w = (w.re:ℂ)*D₀ 1 + w.im*D₀ Complex.I := by
    conv_lhs => rw [hw,map_add,map_smul,map_smul]
    simp only [Complex.real_smul]
  rw [hh,show (w.re:ℂ) = w - (w.im:ℂ)*Complex.I from
    eq_sub_of_add_eq (Complex.re_add_im w),
    show (w - (w.im:ℂ)*Complex.I)*D₀ 1 + w.im*D₀ Complex.I - w*g =
      w*(D₀ 1-g) + (w.im:ℂ)*(D₀ Complex.I-Complex.I*D₀ 1) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    (mul_le_mul (Complex.abs_im_le_norm _) h₂ (norm_nonneg _) (norm_nonneg _))

lemma jet_zero (hw : 0 < w) (h : JetBound m w K J) (i n) : ‖J i n 0‖ ≤ K := by
  have hv : Mass m w J K := ⟨Rebuild.jet_lines h hw,control hw.le h⟩
  exact (const_le hw.le _).trans (hv.single hw.le i n)

lemma slice_grad (h : Slice a b η χ χ₀ B X F G U V F.right)
    (ht : t ∈ triangle a F.left F.right) (i n) (w : ℂ) :
    ‖Tracks.grad a (Growth.coeff a b η χ X) U V t i n 0 w -
      w * (fastRhs a η χ X (Initial.sectionTime a η t) (U t) i n 0 / η)‖ ≤
      2*‖w‖*Real.exp (-B/η) := by
  have hh := h.defect_bound (show t ∈ slab a F.left F.right F.right from ⟨ht,ht.2.1⟩)
  have hw := h.room.radius_pos _ ht.2.1
  apply linear_error _ (jet_zero hw hh i n)
  rw [Growth.coeff,Rebuild.direction_eq h.room.valid h.room.ep (Nat.zero_le _)
    (show (1:ℂ).re = 1 by rfl),one_div,inv_mul_eq_div,add_sub_cancel_left]
  exact jet_zero hw (Rebuild.alongError_bound h.room.valid hw.le hh) i n

end Emission
end DelayedHopf

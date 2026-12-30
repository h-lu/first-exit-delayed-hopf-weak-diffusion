module

public import HopfSolutions.Proof.SendOdd

/-! Passage of both zero-mode subtractions and the nonzero even moment to the inner scale. -/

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

def witness (a : Data) (X : Space) (r : ℂ) (i : Channel) :=
  -forcing a X / (i.coeff a.Λ*normalizer a r i)

def offset (a : Data) (o : Sample) (z : ℂ) (i : Channel) :=
  piece a o z false i 0 - witness a o.X o.r i

lemma source_real (a : Data) (X : Space) (i : Channel) :
    i.coeff (sourceTaylor a X 0/a.Λ) = forcing a X / i.coeff a.Λ := by
  rw [← source_coeff a X i]
  cases i <;> simp [Channel.coeff]

lemma piece_zero (a : Data) (o : Sample) (z : ℂ) (i : Channel) :
    piece a o z false i 0 = o.U (o.time a z) i 0 0 / (o.η:ℂ)^2 / normalizer a o.r i := by
  simp [piece_eq,physical,raw,accepts,weight,rotate,factor]

lemma offset_le (h : o.Valid a b) (hw : 0 < space₀ a b o z) (i : Channel) :
    ‖offset a o z i‖ ≤
    forcedError a o.η o.X (bigDegree b o.η) (space₀ a b o z) (o.U (o.time a z)) i /
      unit a false i := by
  have hm := h.2.2.2.2
  have hn : ‖normalizer a o.r i‖ = unit a false i := by
    simpa [rotate,factor] using (rotate_abs hm.1 hm.2.1 a false i 0)
  rw [offset,piece_zero,witness,div_mul_eq_div_div,← sub_div,neg_div,sub_neg_eq_add,
    norm_div,hn,forced_eq]
  apply div_le_div_of_nonneg_right _ (unit_pos ..).le
  have hh := const_le (P := bottom o.η (o.U (o.time a z)) i - forced a o.X i) hw.le (bigDegree b o.η)
  rwa [Pi.sub_apply,forced,source_real,sub_neg_eq_add,bottom] at hh

lemma Reading.even_est (h : Reading a b o z K C) (i : Channel) :
    Estimate 1 (fun n => if n = 0 then 0 else piece a o z false i n)
      (K/depth a z / unit a false i) := by
  have hu := normalized h.ok (estimate_jet h.radius h.even i) false i
  rw [dist₀,mul_comm K o.η,mul_div_mul_left _ _ h.ok.1.ne'] at hu
  apply hu.mono
  intro n
  rw [piece_eq,physical,raw,highEven]
  by_cases hn : n = 0
  · simp [hn]
  simp [hn,accepts,weight]

lemma Reading.zeros (h : Reading a b o z K C) :
    ‖offset a o z .direct‖ ≤ K/((depth a z)^(2/3:ℝ))/unit a false .direct ∧
    ‖offset a o z .reflected‖ ≤ K/depth a z/unit a false .reflected ∧
    (z.im ≤ 0 → ‖offset a o z .direct‖ ≤ K*(1+Real.log (depth a z))/depth a z/unit a false .direct) := by
  obtain ⟨ha,hb,hc⟩ := h.zero
  have he := h.ok.1
  have hr : 0 < depth a z := pos_of_mul_pos_right (he.trans_le h.scale) he.le
  have hp (i : Channel) : 0 ≤ forcedError a o.η o.X (bigDegree b o.η) (space₀ a b o z)
      (o.U (o.time a z)) i := by rw [forced_eq]; exact pnorm_nn h.radius.le _ _
  rw [dist₀,mul_comm K o.η,mul_div_mul_left _ _ he.ne'] at hb
  rw [dist₀,mul_div_cancel_left₀ _ he.ne'] at hc
  refine ⟨(offset_le h.ok h.radius _).trans (div_le_div_of_nonneg_right ?_ (unit_pos ..).le),
    (offset_le h.ok h.radius _).trans (div_le_div_of_nonneg_right hb (unit_pos ..).le),
    fun hi => (offset_le h.ok h.radius _).trans (div_le_div_of_nonneg_right ?_ (unit_pos ..).le)⟩
  · apply ((le_add_of_nonneg_right (hp .reflected)).trans ha).trans_eq
    rw [dist₀,show o.η/(o.η*depth a z) = (depth a z)⁻¹ by field_simp,div_eq_mul_inv]
    exact congrArg (K*·) (Real.inv_rpow hr.le _)
  apply (hc hi).trans_eq
  field_simp

end Emission
end DelayedHopf

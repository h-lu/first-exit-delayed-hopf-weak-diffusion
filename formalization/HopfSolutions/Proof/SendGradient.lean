module

public import HopfSolutions.Proof.SendDefect

/-! Derivatives on the full closed caps after the moving change of variables. -/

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

def Close (f : ℂ → ℂ) (S : Set ℂ) (z c : ℂ) (δ : ℝ) :=
  ∃ D : ℂ →L[ℝ] ℂ, HasFDerivWithinAt f D S z ∧ ‖D-mult c‖ ≤ δ

lemma Close.weaken {f : ℂ → ℂ} (h : Close f S z c δ) (ht : ‖c-t‖ + δ ≤ ε) :
    Close f S z t ε := by
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨D,hD,(norm_sub_le_norm_sub_add_norm_sub _ (mult c) _).trans
    ((add_le_add hd (mult_sub ..)).trans (by rwa [add_comm]))⟩

lemma Close.bound {f : ℂ → ℂ} (h : Close f S z c δ) (ht : ‖c‖ + δ ≤ ε) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivWithinAt f D S z ∧ ‖D‖ ≤ ε := by
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨D,hD,(norm_le_norm_sub_add D (mult c)).trans
    ((add_le_add hd (mult_norm ..)).trans (by rwa [add_comm]))⟩

lemma time_D (a : Data) (o : Sample) (z : ℂ) :
    HasFDerivAt (o.time a) (mult (-(o.η:ℂ) / a.Λ)) z := by
  apply HasFDerivAt.restrictScalars ℝ
  apply HasDerivAt.hasFDerivAt
  simpa only [Sample.time,mul_one,neg_div] using!
    (((hasDerivAt_id' z).const_mul (o.η:ℂ)).div_const a.Λ).const_sub
      ((center a o:ℂ) + Complex.I * a.Y)

lemma transport_error {v : ℂ →L[ℝ] ℂ} (he : 0 < η) (hh : η ≤ 1)
    (h : ∀ w, ‖v w - w*(t/η)‖ ≤ 2*‖w‖*η^3) (a : Data) (q : Bool) :
    ‖(weight η q)⁻¹ • (v.comp (mult (-(η:ℂ)/a.Λ))) -
      mult (-(t / weight η q)/a.Λ)‖ ≤ 2*η^2/‖a.Λ‖ := by
  have hk := weight_ne he q
  have hp : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have ha : a.Λ ≠ 0 := Data.Valid.Λ_ne
  have hl := norm_pos_iff.mpr ha
  have hw : η^2 ≤ ‖weight η q‖ := by
    cases q
    · simp [weight,abs_of_pos he]
    simpa [weight] using pow_le_one₀ he.le hh (n := 2)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  simp only [sub_apply,smul_apply,
    ContinuousLinearMap.comp_apply,mult_apply,smul_eq_mul]
  rw [show (weight η q)⁻¹ * v (w*(-(η:ℂ)/a.Λ)) - w*(-(t / weight η q)/a.Λ) =
      (v (w*(-(η:ℂ)/a.Λ)) - (w*(-(η:ℂ)/a.Λ))*(t/η))/weight η q by field_simp,
    norm_div,div_le_iff₀ (norm_pos_iff.mpr hk)]
  apply (h _).trans
  rw [norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg he.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
  exact le_of_eq (by ring)


def wave (a : Data) (o : Sample) (i : Channel) (n : ℤ) (z : ℂ) :=
  physical a o z (kind n) i n

lemma Point.derivative (h : Point d₀ b B o z) (hs : ∀ x ∈ S, contains a b o x)
    (hz : z ∈ S) (i n) :
    Close (wave a o i n) S z (-(drive a o z i n)/a.Λ) (2*o.η^2/‖a.Λ‖) := by
  obtain ⟨e⟩ := h.run
  have he := h.valid.1
  have ha := e.agrees h.valid.2.1 h.valid.2.2.2.1
  have hu := e.run.slice e.run.extended
  have ht := h.inside
  have hv := hu.solved.2.1
  rw [slab_full] at hv
  have hd := ((hv.deriv _ ht i n 0).comp z (time_D a o z).hasFDerivWithinAt
    (show MapsTo (o.time a) S _ from fun _ h₁ => hs _ h₁)).const_smul
      (weight o.η (kind n))⁻¹
  have hw : EqOn (wave a o i n) ((weight o.η (kind n))⁻¹ •
      ((fun t => e.U t i n 0) ∘ o.time a)) S := by
    intro t h₁
    simp only [wave,physical,raw_at,Pi.smul_apply,smul_eq_mul,Function.comp_apply,ha (hs t h₁),
      inv_mul_eq_div]
  refine ⟨_,hd.congr hw (hw hz),?_⟩
  rw [drive,h.eq e]
  exact transport_error he h.budget.range.eta (fun w => (slice_grad hu ht i n w).trans
    (mul_le_mul_of_nonneg_left e.run.defect (by positivity))) a (kind n)

end Emission
end DelayedHopf

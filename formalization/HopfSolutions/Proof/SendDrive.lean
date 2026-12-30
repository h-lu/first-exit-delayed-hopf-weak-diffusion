module

public import HopfSolutions.Proof.SendSymbol

/-! The leading fast equation and a uniform vanishing error for every fixed mode. -/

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

def drive (a : Data) (o : Sample) (z : ℂ) (i : Channel) (n : ℤ) :=
  fastRhs a o.η o.χ o.X (Initial.sectionTime a o.η (o.time a z))
    (o.U (o.time a z)) i n 0 / weight o.η (kind n)

def main (a : Data) (o : Sample) (z : ℂ) (i : Channel) (n : ℤ) :=
  i.coeff a.Λ * symbol n * physical a o z (kind n) i n -
    i.coeff (beta o.χ) * nonlinear o.η (kind n) (o.U (o.time a z)) i n 0 +
    if n = 0 then forcing a o.X else 0

def loss₀ (a : Data) (η L K : ℝ) (n : ℤ) :=
  (η*L+‖a.Λ‖*|omega a η (N a η)| * ‖(n:ℂ)^2‖) * K + diffCost a η n * K

lemma source_coeff (a : Data) (X : Space) (i : Channel) :
    i.coeff (sourceTaylor a X 0) = forcing a X := by
  rw [source_zero]
  cases i
  · rfl
  exact Complex.conj_eq_iff_im.mpr (forcing_real ..)

lemma source_div (he : 0 < η) (a : Data) (X : Space) (i : Channel) (n : ℤ) :
    (if n = 0 then (η:ℂ)^2 * i.coeff (sourceTaylor a X 0) else 0) / weight η (kind n) =
      if n = 0 then forcing a X else 0 := by
  split
  · subst n
    rw [source_coeff,show kind 0 = false by decide,weight,ite_eq_right (by decide),
      mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr he.ne'))]
  exact zero_div _

lemma Point.split (h : Point d₀ b B o z) (i : Channel) (n : ℤ) :
    drive a o z i n - main a o z i n =
      (drift₀ a o.η (o.time a z) i n - i.coeff a.Λ * symbol n) *
        physical a o z (kind n) i n +
        spatial₀ a o.η (o.U (o.time a z)) (kind n) i n := by
  rw [drive,main,fastRhs]
  rw [add_div,source_div h.valid.1,sub_div,add_div,mul_div_assoc (i.coeff (beta o.χ)),
    nonlinear_exact h.valid.1 h.lines (accepts_kind n)]
  simp only [spatial₀,physical,drift₀,raw_at,Nat.cast_zero,zero_add,one_mul,
    one_add_one_eq_two]
  ring

lemma Point.drive_error (h : Point d₀ b B o z) (i : Channel) (n : ℤ) :
    ‖drive a o z i n - main a o z i n‖ ≤ loss₀ a o.η d₀.L d₀.K n := by
  obtain ⟨e⟩ := h.run
  rw [h.split,drift₀_eq a h.valid.1]
  apply (norm_add_le ..).trans
  apply add_le_add _ (spatial_est h.valid.1 (h.bound _ i n) _)
  rw [norm_mul]
  have he := h.valid.1
  have hl := (norm_nonneg _).trans (e.run.tune _ h.inside).size
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_mul,coeff_abs,Complex.norm_real,Real.norm_of_nonneg h.valid.1.le,
      Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (e.run.tune _ h.inside).size h.valid.1.le) le_rfl
  · simpa [physical] using h.bound (kind n) i n 0

lemma loss_zero (ha : a.Valid) (L K : ℝ) (n : ℤ) :
    Tendsto (fun η => loss₀ a η L K n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [loss₀,abs_zero,mul_zero,zero_mul,add_zero] using (((eta_tendsto.mul_const L).add
    (((Packet.omega_zero ha).abs.const_mul ‖a.Λ‖).mul_const ‖(n:ℂ)^2‖)).mul_const K).add
    ((diffCost_zero ha n).mul_const K)

end Emission
end DelayedHopf

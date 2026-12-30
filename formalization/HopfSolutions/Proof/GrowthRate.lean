module

public import HopfSolutions.Proof.GrowthAbsorption

/-! Upper rates after spatial losses. In particular all harmonics of order at least two retain quadratic damping. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}

def principal (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (z : ℂ) (i : Channel) (n : ℤ) :=
  (params a η χ X m).diag z i n - (params a η χ X m).heat i n

def rate (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (z : ℂ) (i : Channel) (n : ℤ) :=
  (principal a η χ X m z i n).re + a.p/8*(n:ℝ)^2/η

lemma diagonal_eq (he : 0 < η) (a : Data) (χ : ℝ) (X : Space) (m : ℕ)
    (z : ℂ) (i : Channel) (n : ℤ) :
    (params a η χ X m).diag z i n =
      1 + velocity a i n / η * (Initial.sectionTime a η z - i.coeff Complex.I) := by
  simp only [Coeff.diag,params,Initial.sectionTime]
  have hv : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  ring

lemma rate_bound (h : Room a b η) (ht : ‖Initial.sectionTime a η z‖ ≤ 2)
    (χ : ℝ) (X : Space) (m : ℕ) (i n) : rate a η χ X m z i n ≤ 6/η := by
  have he := h.ep
  have hp := h.valid.p_pos
  have hu := h.heat χ X m i n
  have hv : ‖i.coeff Complex.I‖ = 1 := by cases i <;> simp [Channel.coeff]
  have hw := (norm_sub_le (Initial.sectionTime a η z) (i.coeff Complex.I)).trans
    (by linarith only [ht,hv] : ‖Initial.sectionTime a η z‖ + ‖i.coeff Complex.I‖ ≤ 3)
  have hq := Complex.re_le_norm (velocity a i n/η*(Initial.sectionTime a η z-i.coeff Complex.I))
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg he.le] at hq
  have hh := hq.trans (mul_le_mul (div_le_div_of_nonneg_right
    ((velocity_slope h.valid i n).bound h.valid) he.le) hw (norm_nonneg _) (by positivity))
  rw [rate,principal,diagonal_eq he,Complex.sub_re,Complex.add_re,Complex.one_re]
  have hpos : 0 ≤ a.p*(n:ℝ)^2/η := by positivity
  simp only [div_eq_mul_inv] at hu hh hpos ⊢
  linarith only [hu,hh,hpos]

lemma high_rate (h : Room a b η) (ht : (Initial.sectionTime a η z).re ≤ 5*a.p/4)
    (χ : ℝ) (X : Space) (m : ℕ) (i : Channel) (hn : 2 ≤ |n|) :
    rate a η χ X m z i n ≤ -(a.p/4)*(n:ℝ)^2/η := by
  have he := h.ep
  have hp := h.valid.p_pos
  have hu := h.heat χ X m i n
  have hz : n ≠ 0 := by rintro rfl; norm_num at hn
  have hi : (i.coeff Complex.I).re = 0 := by cases i <;> simp [Channel.coeff]
  have hn' : (2:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast hn
  have hb : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith [sq_abs (n:ℝ)]
  have hh : (Initial.sectionTime a η z).re/η ≤ 5*a.p/4/η := div_le_div_of_nonneg_right ht he.le
  have hv := mul_le_mul_of_nonneg_left hb (show 0 ≤ a.p/η by positivity)
  rw [rate,principal,diagonal_eq he,velocity,ite_eq_right hz,Complex.sub_re,Complex.add_re,
    Complex.one_re,one_div,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.sub_re,hi]
  rw [sub_zero,mul_comm (η⁻¹),← div_eq_mul_inv]
  have hpos : 0 ≤ a.p/η := by positivity
  simp only [div_eq_mul_inv] at hu hh hv hpos ⊢
  linarith only [hu,hh,hv,hpos]

lemma time_small (ha : a.Valid) (C : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ C →
      ‖Initial.sectionTime a η z‖ ≤ 2 ∧ (Initial.sectionTime a η z).re ≤ 5*a.p/4 := by
  have ht : Tendsto (fun η : ℝ => |s₀ a η| + η^3*C) (𝓝[>] 0) (𝓝 a.p) := by
    simpa [abs_of_pos ha.p_pos] using (tendsto_s₀ a).abs.add ((eta_tendsto.pow 3).mul_const C)
  filter_upwards [eta_small,ht.eventually (ge_mem_nhds (show a.p < 5*a.p/4 by linarith [ha.p_pos]))]
    with η he h z hz
  have hs : ‖Initial.sectionTime a η z‖ ≤ 5*a.p/4 := by
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos he.1]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (pow_pos he.1 _).le)).trans h
  exact ⟨hs.trans (by linarith [ha.p_lt_one]),(Complex.re_le_norm _).trans hs⟩

end Growth
end DelayedHopf

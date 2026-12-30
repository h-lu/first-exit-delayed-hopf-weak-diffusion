module

public import HopfSolutions.Proof.ScaledParity
public import HopfSolutions.Proof.EdgeStart

/-! Detuning in the true low modes and the bounded remainder at both third harmonics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


def shift (a : Data) (η : ℝ) (z : ℂ) :=
  (Initial.sectionTime a η z - (a.p:ℂ))/(η:ℂ)

def base (a : Data) (η : ℝ) (z : ℂ) (i : Channel) :=
  i.coeff a.Λ / (η:ℂ) + shift a η z

lemma zero_principal (he : 0 < η) (a : Data) (χ : ℝ) (X : Space) (m : ℕ) (z : ℂ) (i : Channel) :
    principal a η χ X m z i 0 = velocity a i 0 * base a η z i := by
  rw [Growth.principal,diagonal_eq he]
  cases i <;> simp [base,shift,params,Data.Λ,Channel.coeff] <;> ring

lemma main_principal (ha : a.Valid) (he : 0 < η) (χ : ℝ) (X : Space) (m : ℕ) (z : ℂ)
    (i : Channel) (hn : |n| = 1) :
    principal a η χ X m z i n =
      i.coeff (Late.generator a η (N a η) (i.coeff z)) := by
  have hv : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have hn' : (n:ℂ)^2 = 1 := by
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hn with rfl|rfl <;> norm_num
  have hz : n ≠ 0 := by rintro rfl; norm_num at hn
  rw [Growth.principal,diagonal_eq he,velocity,ite_eq_right hz,Late.generator,ha.zeta_eq,
    ← diff_coeff ha]
  simp only [params,diffusion,mul_pow,hn',one_mul]
  cases i <;> simp [Channel.coeff,Initial.sectionTime,eps] <;> field_simp <;> ring

lemma triple_principal (he : 0 < η) (a : Data) (χ : ℝ) (X : Space) (m : ℕ) (z : ℂ)
    (i : Channel) (hn : |n| = 3) :
    principal a η χ X m z i n + 8*i.coeff a.Λ / (η:ℂ) =
      9*principal a η χ X m z i 1 - 8*shift a η z := by
  have hn' : (n:ℂ)^2 = 9 := by
    rcases (abs_eq (by decide : (0:ℤ) ≤ 3)).mp hn with rfl|rfl <;> norm_num
  have hz : n ≠ 0 := by rintro rfl; norm_num at hn
  rw [Growth.principal,Growth.principal,diagonal_eq he,diagonal_eq he]
  simp only [velocity,ite_eq_right hz,ite_eq_right one_ne_zero,params,
    mul_pow,hn',Int.cast_one,shift]
  cases i <;> simp [Channel.coeff,Data.Λ] <;> ring

lemma coeff_abs (i : Channel) (z : ℂ) : ‖i.coeff z‖ = ‖z‖ := by
  cases i <;> simp [Channel.coeff]

lemma coeff_dist (i : Channel) (z t : ℂ) : ‖i.coeff z-i.coeff t‖ = ‖z-t‖ := by
  cases i <;> simp [Channel.coeff,← map_sub]


structure Detuning (a : Data) (η K : ℝ) (z : ℂ) : Prop where
  size : ‖shift a η z‖ ≤ K
  one : ∀ χ X m i n, |n| = 1 →
    ‖Growth.principal a η χ X m z i n - i.coeff a.lam‖ ≤ K*η
  three : ∀ χ X m i n, |n| = 3 →
    ‖Growth.principal a η χ X m z i n + 8*i.coeff a.Λ/(η:ℂ)‖ ≤ K

lemma detuning (ha : a.Valid) (B : ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ B → Detuning a η K z := by
  obtain ⟨C,hC,h⟩ := Late.carrier_slope ha
  have hp := ha.B_pos
  let K := 9*(C+‖a.lam‖)+16*a.B
  refine ⟨K,by unfold K; positivity,?_⟩
  have hb : Tendsto (fun η => η*B) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.mul_const B
  filter_upwards [eta_small,Band.N_bound ha,h,Initial.near_section ha B,
    hb.eventually (ge_mem_nhds zero_lt_one)] with η he hn hs ht hb z hz
  have hz' := (ht z (hz.trans (le_mul_of_one_le_right
    ((norm_nonneg z).trans hz) he.2.2.1))).2.2.1
  have h₀ : ‖shift a η z‖ ≤ 2*a.B := by
    rw [shift,norm_div,Complex.norm_real,Real.norm_of_nonneg he.1.le,div_le_iff₀ he.1]
    exact hz'
  have h₁ (χ X m i n) (h' : |n| = 1) :
      ‖Growth.principal a η χ X m z i n - i.coeff a.lam‖ ≤ C*η := by
    have hN := Band.zero_offset hn.2.1
    rw [main_principal ha he.1 χ X m z i h',coeff_dist]
    have hj : |Cells.index a η (1*N a η+0)| = 1 := by rw [Cells.index_at hN]; decide
    have hv := hs _ hj (i.coeff z) (by rw [coeff_abs]; exact
      (mul_le_mul_of_nonneg_left hz he.1.le).trans hb)
    rw [Cells.depth_at hN] at hv
    simpa using hv
  refine ⟨h₀.trans (by unfold K; linarith [norm_nonneg a.lam]),fun χ X m i n h' =>
    (h₁ χ X m i n h').trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith [norm_nonneg a.lam]) he.1.le),?_⟩
  intro χ X m i n h'
  rw [triple_principal he.1 a χ X m z i h']
  have hu := norm_le_norm_sub_add (Growth.principal a η χ X m z i 1) (i.coeff a.lam)
  rw [coeff_abs] at hu
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,show ‖(9:ℂ)‖ = 9 by norm_num,show ‖(8:ℂ)‖ = 8 by norm_num]
  unfold K
  linarith only [hu,h₀,h₁ χ X m i 1 (by decide),mul_le_of_le_one_right hC.le he.2.1]
end Scaled
end DelayedHopf

module

public import HopfSolutions.Proof.ShiftRealize

/-! Reserves for the discarded coefficient and the remote terminal value. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}

def lip (a : Data) (M : ℝ) := ‖a.Λ‖+1+M*3
def last (a : Data) (M K η : ℝ) :=
  K*(1+M+Fast.forcingCost a)*Real.exp (-(2*margin a)*terminal η) / η
def discarded (a : Data) (M η : ℝ) :=
  ((M+Fast.forcingCost a)/margin a)*(1/2:ℝ)^(smallDegree η)/η^2
def totalError (a : Data) (b : Setup) (B M K η : ℝ) :=
  error a b η B K + discarded a M η + last a M K η

lemma lip_pos (a : Data) (hm : 0 ≤ M) : 0 < lip a M := by unfold lip; positivity
lemma last_nn (ha : a.Valid) (hm : 0 ≤ M) (hk : 0 ≤ K) (he : 0 < η) :
    0 ≤ last a M K η := by
  have := Fast.forcing_pos ha
  unfold last
  positivity
lemma discarded_nn (ha : a.Valid) (hm : 0 ≤ M) (he : 0 < η) : 0 ≤ discarded a M η := by
  have := Fast.forcing_pos ha
  have := margin_pos ha
  unfold discarded
  positivity

lemma rapid_total (ha : a.Valid) (hb : 1 < b.Cstar) (hB : 0 < B) (hm : 0 ≤ M) (hk : 0 ≤ K) :
    Rapid (totalError a b B M K) := by
  have hf := Fast.forcing_pos ha
  have hp := margin_pos ha
  have h₀ := Rapid.projection ha hb hk hB
  have h₁ := (Rapid.cut.mul (show 0 ≤ (M+Fast.forcingCost a)/margin a by positivity)).div 2
  have h₂ := ((Rapid.terminal (show 0 < 2*margin a by positivity)).mul
    (show 0 ≤ K*(1+M+Fast.forcingCost a) by positivity)).div 1
  simpa only [pow_one] using! (h₀.add h₁).add h₂

lemma mesh_loss (he : η ∈ Ioc 0 1) (hm : Mesh η (width η)) :
    ((smallDegree η:ℝ)+1)/(2*width η) ≤ 1/η^2 := by
  have hp := width_pos he.1
  have h₁ := hm.trans (mul_le_of_le_one_right hp.le (Real.sqrt_le_one.mpr he.2))
  have h₂ : η^2 ≤ width η := by
    rw [width,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos he.1)]
  linarith only [h₁,h₂]

lemma edge_le (ha : a.Valid) (he : η ∈ Ioc 0 1) (hm : Mesh η (width η))
    (hM : 0 ≤ M) (hA : A ∈ Icc 0 1) :
    edgeCost a (smallDegree η) (2*width η) η M A ≤ margin a*discarded a M η := by
  have hf := Fast.forcing_pos ha
  have hh := mesh_loss he hm
  have hη := he.1
  have hb := hA.1
  have hp := margin_pos ha
  have h₁ := pow_le_one₀ hA.1 hA.2 (n := 3)
  have h₂ := pow_le_one₀ he.1.le he.2 (n := 2)
  unfold edgeCost discarded
  calc
    _ ≤ (1/2:ℝ)^(smallDegree η)*(1/η^2*(M*1+1*Fast.forcingCost a)) := by gcongr
    _ = _ := by field_simp

lemma last_le (ha : a.Valid) (he : η ∈ Ioc 0 1) (hc : ‖c‖ ≤ K)
    (hM : 0 ≤ M) (hA : A ∈ Icc 0 1) (hC : C ≤ 1) :
    ‖c/η‖*(C*A+M*A^3+η^2*Fast.forcingCost a) ≤ last a M K η * weight (margin a) (terminal η) := by
  have hf := Fast.forcing_pos ha
  have hη := he.1
  have hk := (norm_nonneg _).trans hc
  have h₁ := pow_le_one₀ hA.1 hA.2 (n := 3)
  have h₂ := pow_le_one₀ he.1.le he.2 (n := 2)
  have h₃ := (mul_le_of_le_one_left hA.1 hC).trans hA.2
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hη.le,last,weight,neg_mul,Real.exp_neg]
  calc
    _ ≤ ‖c‖/η*(1+M*1+1*Fast.forcingCost a) := by gcongr
    _ ≤ K/η*(1+M*1+1*Fast.forcingCost a) := by gcongr
    _ = _ := by field_simp

end Shift
end DelayedHopf

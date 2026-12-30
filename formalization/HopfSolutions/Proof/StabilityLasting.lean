module

public import HopfSolutions.Proof.StabilityContact

/-! Long-time persistence of the plateau at the center of the initial neighborhood. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def horizon (c : ℝ) := min (1/2) ((1/4)/c)

lemma horizon_pos (hc : 0 < c) : 0 < horizon c := lt_min (by norm_num) (by positivity)

lemma horizon_le (c) : horizon c ≤ 1 := (min_le_left ..).trans (by norm_num)

lemma terminal (hc : 0 < c) (he : 0 < η) (ht : T ∈ Icc (0:ℝ) (horizon c/η)) :
    T ∈ Ico (0:ℝ) (1/η) ∧ 0 ≤ region η c T := by
  have h₀ : horizon c < 1 := (min_le_left ..).trans_lt (by norm_num)
  have hv := (le_div_iff₀ he).mp ht.2
  have hh := (le_div_iff₀ hc).mp (hv.trans (min_le_right ..))
  exact ⟨⟨ht.1,ht.2.trans_lt (div_lt_div_of_pos_right h₀ he)⟩,
    by unfold region; linarith only [mul_le_mul_of_nonneg_left hh he.le]⟩

theorem lasting (ha : a.Valid) : Lasting a := by
  intro A K D H hA hK
  obtain ⟨B,hB,hp⟩ := Picard.neighborhood ha hA hK
  obtain ⟨M,hm⟩ := constants ha hB K D
  have hc := transport_pos ha M
  have hb := hm.bp
  refine ⟨horizon (transportCost a M),|D|+2*B,horizon_pos hc,horizon_le _,by positivity,?_⟩
  filter_upwards [hp,scales ha H B M] with η h₁ h₂ χ u x s h t ht
  have p : (Context a η χ u x s A K D H B M) := ⟨h,hm,h₂,h₁ _ _ _ _ _ _ h⟩
  obtain ⟨hv,hr⟩ := terminal hc h.small.1 ht
  have hx : |x-x| ≤ (region η (transportCost a M)) t := by simpa using hr
  exact (p.intensity (p.guard hv) hv hx).trans
    (mul_le_mul_of_nonneg_right (add_le_add (le_abs_self D) le_rfl)
      (Real.rpow_nonneg h.small.1.le _))

theorem persistence {b₀ : Setup} {χ₀ : ℝ} {d : ℕ} {J : Covers} {V₀ : Variations}
    (p : Exit.Base a b₀ χ₀ v d J V₀) :
    ∃ H > (0:ℝ), Persistence a b₀ χ₀ H v J :=
  Persist.persistence p (lasting p.valid)

end Stability
end DelayedHopf

module

public import HopfSolutions.Proof.PersistGround

/-! Passage from a uniform estimate on the common rectangle to the frozen persistence statement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

def Lasting (a : Data) :=
  ∀ A K D H : ℝ, 0 < A → 0 < K → ∃ h B : ℝ, 0 < h ∧ h ≤ 1 ∧ 0 < B ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ u x s, Ground a η χ u x s A K D H →
      ∀ t ∈ Icc (0:ℝ) (h/η), |‖u (era η s t) (x:Space)‖^2-(plateau a η)| ≤ B*(η^(3/2:ℝ))

theorem persistence (q : Exit.Base a b χ₀ v d J V) (hp : Lasting a) :
    ∃ h > (0:ℝ), Persistence a b χ₀ h v J := by
  obtain ⟨C₅,A,K,D,H,hc,hA,hK,hg⟩ := ground q
  obtain ⟨h,B,hh,hm,hB,hf⟩ := hp A K D H hA hK
  refine ⟨h/4,by positivity,h,C₅,B,by linarith,hc,hB,?_⟩
  filter_upwards [eta_small,hg,hf] with η he h₁ h₂ χ hχ u hu X hx hn l hl
  obtain ⟨x,rfl⟩ := Spatial.representative X
  have h₀ := h₁ _ hχ _ hu x hx hn
  let t := l-C₅*L η
  have hL : 0 ≤ L η := zero_le_one.trans he.2.2.1
  have ht : t ∈ Icc (0:ℝ) (h/η) :=
    ⟨sub_nonneg.mpr hl.1,(sub_le_self _ (mul_nonneg hc.le hL)).trans hl.2⟩
  have ht' : t ∈ life η := ⟨ht.1,ht.2.trans (div_le_div_of_nonneg_right hm he.1.le)⟩
  have heq : fromVertex a b η χ x (thresholdTime a b η χ u x v+l) =
      era η (start a b η χ u x v C₅) t := by
    unfold era start fromVertex t
    ring
  dsimp only
  rw [heq]
  exact ⟨mem_Icc_of_Ioo (h₀.time t ht'),(h₂ _ _ _ _ h₀ t ht).trans
    (le_mul_of_one_le_right (mul_nonneg hB.le (Real.rpow_nonneg he.1.le _)) (by linarith))⟩

end Persist
end DelayedHopf

module

public import HopfSolutions.Proof.InvertSensitivity

/-! Stability of the mass and the one-sided slope estimate under either allowed extraction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Invert

open Peak Spatial
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {d : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : ℝ → ℝ} {S : Set ℝ}

def Related (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (F : Waves)
    (e : Extraction) (h ε : ℝ) :=
  |(mass a b η χ u e F) h-(mass a b η χ u Extraction.mixed F) h| ≤ ε*(average a b η χ u) h ∧ ∀ v, HasDerivAt (mass a b η χ u Extraction.mixed F) v h →
    ∃ w, HasDerivAt (mass a b η χ u e F) w h ∧ |v-w| ≤ ε*(average a b η χ u) h/η

lemma relate (ha : a.Valid) (ha' : (Allow a b χ₀ h₁ e)) (hr : Uniform a χ₀ (Readable a b))
    (hε : 0 < ε) :
    Uniform a χ₀ fun η χ u => ∀ F, CarrierPair a η χ F → ∀ h ∈ Icc 0 h₁,
      Related a b η χ u F e h ε := by
  cases e with
  | mixed =>
    filter_upwards [eta_small] with η he χ _ u _ F _ h _
    have hh := mul_nonneg hε.le (average_nn (ha.plateau_pos he.1) b χ u h)
    exact ⟨by rwa [sub_self,abs_zero],fun v hv => ⟨v,hv,by
      rw [sub_self,abs_zero]
      exact div_nonneg hh he.1.le⟩⟩
  | forced =>
    obtain ⟨_,_,hh⟩ := show Replacement a b χ₀ h₁ from ha'
    filter_upwards [eta_small,hh ε hε,hr,thin ha] with η he h₀ h₂ ht χ hc u hu F hf h hy
    obtain ⟨hg,hv⟩ := (h₀ _ hc _ hu).2.2 _ hy
    obtain ⟨v,w,hv,hw,hd⟩ := hv _ hf
    have hb := Carrier.boundedPair ha η χ
    refine ⟨mass_distance ha he.1 ht hb hf (h₂ _ hc _ hu) hg,fun t hq => ⟨w,hw,?_⟩⟩
    rw [hq.unique hv]
    exact hd

def loss (a : Data) (K η : ℝ) := if a.p ∈ exceptional then K*η else 0

lemma loss_range (hk : 0 < K) (he : 0 < η) (a) : loss a K η ∈ Icc 0 (K*η) := by
  unfold loss
  split <;> simp [mul_nonneg hk.le he.le]

structure Control (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (F : Waves) (e : Extraction) (K ε h : ℝ) : Prop where
  mem : (stamp a η χ) h ∈ a.window
  int : Integrable ((corrected a b η χ u e F) h) dx
  response : Integrable ((sensitivity a b η χ u) h) dx
  err : |energy u ((stamp a η χ) h)-(mass a b η χ u e F) h| ≤ ε*((average a b η χ u) h+η)+loss a K η
  dist : |(mass a b η χ u e F) h-a.p*cdf a η h| ≤ ε
  slope : ∃ w, HasDerivAt (mass a b η χ u e F) w h ∧ (a.p/2)*(average a b η χ u) h/η-K*η ≤ w

lemma lower (he : 0 < η) (hd : 0 ≤ D) (hε : ε ≤ a.p/2)
    (hx : a.p*D/η ≤ z) (hy : |v-z| ≤ K*η) (hz : |v-w| ≤ ε*D/η) :
    (a.p/2)*D/η-K*η ≤ w := by
  have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε hd) he.le
  rw [show a.p*D/η = 2*((a.p/2)*D/η) by ring] at hx
  linarith only [hb,hx,(abs_le.mp hy).1,(abs_le.mp hz).2]

end Invert
end DelayedHopf

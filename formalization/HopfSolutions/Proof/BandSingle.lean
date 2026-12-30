module

public import HopfSolutions.Proof.BandCross
public import HopfSolutions.Proof.ModalVariation

/-! The spatially constant scalar oscillation as an exact two-channel jet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Taylor
variable {z₀ z₁ : ℂ}

def single (z₀ : ℂ) : Jet := Scaled.spike (fun _ => 0) (fun i => flat (i.coeff z₀))

lemma single_zero (z₀ i) : single z₀ i 0 = flat (i.coeff z₀) := by simp [single,Scaled.spike]

lemma single_const (z₀ i) : single z₀ i 0 0 = i.coeff z₀ := by rw [single_zero]; simp [flat]

lemma single_vanish (z₀ i) (hn : n ≠ 0) : single z₀ i n = 0 := by simp [single,Scaled.spike,hn]

lemma single_above (z₀ i n d) (hd : 0 < d) : single z₀ i n d = 0 := by
  by_cases hn : n = 0
  · simp [hn,single_zero,flat,hd.ne']
  rw [single_vanish _ _ hn]; rfl

lemma low_single (z₀) : low (single z₀) = single z₀ := by
  funext i n
  by_cases hn : n = 0
  · simp [low,hn]
  simp [low,hn,single_vanish _ _ hn]

lemma single_sub (z₀ z₁) : single z₀ - single z₁ = single (z₀-z₁) := by
  funext i n
  by_cases hn : n = 0
  · cases i <;> simp [hn,single_zero,Channel.coeff,Modal.flat_sub]
  simp [single_vanish _ _ hn]

lemma single_kept (hz : 0 ∈ S) (m z₀) : Kept S m (single z₀) :=
  ⟨fun i n d hd => single_above z₀ i n d (by omega),
   fun i n hn => single_vanish _ _ (by rintro rfl; contradiction)⟩

lemma single_budget (m r z₀) : Fast.Budget m r ‖z₀‖ (single z₀) := by
  refine ⟨fun i n d hd => single_above _ _ _ _ (by omega),?_⟩
  exact (Scaled.spike_bound (c := fun _ => 0) (h := fun i => flat (i.coeff z₀))
    (norm_nonneg _) (m := m) (r := r) (fun i => by
      simp [Modal.flat_norm,Scaled.coeff_abs,freq])).bound

lemma coeff_pair (i : Channel) (z₀ : ℂ) : i.coeff z₀ * i.other.coeff z₀ = (‖z₀‖:ℂ)^2 := by
  cases i <;> simp only [Channel.coeff,Channel.other,id_eq]
  · rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

end Band
end DelayedHopf

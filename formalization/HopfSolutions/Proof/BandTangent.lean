module

public import HopfSolutions.Proof.BandSingle

/-! Exact scalar cubic and differential on every retained harmonic. -/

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
variable {z₀ : ℂ}

lemma triple_low₁ (P Q J i n) :
    Tracks.triple P (low Q) (low J) i n =
    Rebuild.times (P i n) (Rebuild.times (Q i 0) (J i.other 0)) := by
  funext d
  simp only [Tracks.triple,conv_right (low_vanish _ _ _),Rebuild.times,
    Finset.mul_sum,mul_assoc,line,low,ite_true]

lemma triple_low₂ (P Q J i n) :
    Tracks.triple (low P) Q (low J) i n =
    Rebuild.times (P i 0) (Rebuild.times (Q i n) (J i.other 0)) := by
  funext d
  simp only [Tracks.triple,conv_right (low_vanish J _ _),conv_left (low_vanish P _ _),
    Rebuild.times,Finset.mul_sum,mul_assoc,line,low,ite_true]

lemma triple_low₃ (P Q J i n) :
    Tracks.triple (low P) (low Q) J i n =
    Rebuild.times (P i 0) (Rebuild.times (Q i 0) (J i.other n)) := by
  have hh (i j k) : ∀ n, n ≠ 0 →
      conv (line (low P) i j) (line (low Q) i k) n = 0 := by
    intro n hn
    rw [conv_right (low_vanish _ _ _),low_vanish _ _ _ _ hn,zero_mul]
  funext d
  simp only [Tracks.triple,conv_left (hh _ _ _),conv_right (low_vanish Q _ _),
    Rebuild.times,Finset.mul_sum,mul_assoc,line,low,ite_true]

lemma triple_single (P i n d) (z₀ : ℂ) :
    Tracks.triple P (single z₀) (single z₀) i n d =
      (‖z₀‖:ℂ)^2*P i n d := by
  have smul_flat (z w : ℂ) : z • flat w = flat (z*w) := by
    funext d
    by_cases hd : d = 0 <;> simp [flat,hd]
  have ht := triple_low₁ P (single z₀) (single z₀) i n
  rw [low_single,single_zero,single_zero,Scaled.left_const,smul_flat,Scaled.right_const,
    coeff_pair] at ht
  rw [ht]; rfl

lemma cubic_single (z₀ : ℂ) (i n d) :
    cubic (single z₀) i n d = (‖z₀‖:ℂ)^2*single z₀ i n d := triple_single ..

lemma tangent_single (P i n d) (z₀ : ℂ) :
    Tracks.tangent (single z₀) P i n d =
      2*(‖z₀‖:ℂ)^2*P i n d + (i.coeff z₀)^2*P i.other n d := by
  have h₂ := triple_low₂ (single z₀) P (single z₀) i n
  have h₃ := triple_low₃ (single z₀) (single z₀) P i n
  rw [low_single,single_zero,single_zero,Scaled.left_const,Scaled.right_const,
    smul_smul,coeff_pair] at h₂
  rw [low_single,single_zero,Scaled.left_const,Scaled.left_const] at h₃
  simp only [Tracks.tangent,Pi.add_apply,triple_single,h₂,h₃,Pi.smul_apply,smul_eq_mul]
  ring

end Band
end DelayedHopf

module

public import HopfSolutions.Proof.TrackGain

/-! Two angular powers beyond the summable tail for the solution, and a summable tail for its derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}

def Smooth (S : Set ℂ) (U : ℂ → Jet) := ∃ A ≥ (0:ℝ), ∀ z ∈ S, Gain 2 (U z) A

lemma Smooth.mono (h : Smooth S U) {T : Set ℂ} (ht : T ⊆ S) : Smooth T U := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun _ hz => ha _ (ht hz)⟩

lemma Law.boost {l : ℕ} (hs : Back a x y S) (h : Size a x y b c K)
    (hu : Law a x b S U G (forcing b U)) (hg : Smooth (wall a x y) G)
    (hh : ∃ M ≥ (0:ℝ), ∀ z ∈ S, Gain l (U z) M) (hl : l ≤ 1) :
    ∃ M ≥ (0:ℝ), ∀ z ∈ S, Gain (l+1) (U z) M := by
  obtain ⟨A,hA,ha⟩ := hg
  obtain ⟨M,hM,hm⟩ := hh
  have hp := tariff_nn h.pos hM b.m
  refine ⟨A+tariff K M b.m/c,add_nonneg hA (div_nonneg hp h.damp.le),?_⟩
  intro z hz i n d
  rw [hu.eq z hz]
  have hv := velocity_slope h.valid i n
  exact scaled_out hv hs hz h.damp (h.re i n) hp (pow_pos (freq_pos n) _)
    (g := fun z => G z i n d) (f := fun z => b.load z (U z) i n d)
    ((ha _ (foot hv (hs.sub hz))).lower (show l+1 ≤ 2 by omega) i n d)
    (fun w hw => h.angular (hs.sub hw) (hm w hw) hl i n d)

lemma Law.smooth (hs : Back a x y S) (h : Size a x y b c K)
    (hu : Law a x b S U G (forcing b U)) (hg : Smooth (wall a x y) G)
    (hc : Good S U) : Smooth S U := by
  obtain ⟨M,hM,hm⟩ := hc.bounded
  exact hu.boost hs h hg (hu.boost hs h hg
    ⟨M,hM,fun z hz => gain_zero.mpr (hm z hz)⟩ (Nat.zero_le 1)) le_rfl

lemma Size.drift_bound (h : Size a x y b c K) (hz : z ∈ triangle a x y)
    (hu : Gain 2 u A) : Bound (drift b z u) (K*A + tariff K A b.m) := by
  intro i n d
  rw [drift,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_mul,norm_neg]
    apply (mul_le_mul_of_nonneg_right (h.heat i n) (norm_nonneg _)).trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu i n d) h.pos.le
  have hh := h.angular hz (hu.lower (by decide : 1 ≤ 2)) le_rfl i n d
  rw [show tariff K A b.m*sqTail n = tariff K A b.m / freq n^2 by
    change _ * (1/freq n^2) = _; ring, le_div_iff₀ (sq_pos_of_pos (freq_pos n)),mul_comm]
  exact hh

lemma Size.drift_good (hs : Back a x y S) (h : Size a x y b c K) (hc : Good S U)
    (hu : Smooth S U) : Good S (fun z => drift b z (U z)) := by
  obtain ⟨A,hA,ha⟩ := hu
  exact ⟨drift_cont b hc,K*A+tariff K A b.m,
    add_nonneg (mul_nonneg h.pos.le hA) (tariff_nn h.pos hA _),
    fun z hz => h.drift_bound (hs.sub hz) (ha z hz)⟩

end Tracks
end DelayedHopf

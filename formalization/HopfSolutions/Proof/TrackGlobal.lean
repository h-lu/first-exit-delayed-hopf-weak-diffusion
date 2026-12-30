module

public import HopfSolutions.Proof.TrackTransport
public import HopfSolutions.Proof.SectionPrepared

/-! Four angular powers for the full construction, even beyond the current continuation interval. -/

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

lemma Gain.cap {j : ℕ} (hu : Gain j u A) (hM : 0 < M) : Gain j (cut M u) A := by
  intro i n d
  have hh := cap_norm (mul_pos hM (sqTail_pos n)) (u i n d)
  exact (mul_le_mul_of_nonneg_left hh (pow_pos (freq_pos n) j).le).trans (hu i n d)

lemma clip_boost {j : ℕ} (h : Size a x y b c K)
    (hu : (b.clipped G M).Solves a x y U) (hM : 0 < M) (hg : Smooth (wall a x y) G)
    (hh : ∃ A ≥ (0:ℝ), ∀ z ∈ triangle a x y, Gain j (U z) A) (hj : j ≤ 1) :
    ∃ A ≥ (0:ℝ), ∀ z ∈ triangle a x y, Gain (j+1) (U z) A := by
  obtain ⟨A,hA,ha⟩ := hg
  obtain ⟨D,hD,hd⟩ := hh
  have hs : Back a x y (triangle a x y) :=
    ⟨Subset.rfl,fun hz hv => hv.back hz⟩
  have hp := tariff_nn h.pos hD b.m
  refine ⟨A+tariff K D b.m/c,add_nonneg hA (div_nonneg hp h.damp.le),?_⟩
  intro z hz i n d
  rw [hu.2 hz]
  have hv := velocity_slope h.valid i n
  exact scaled_out hv hs hz h.damp (h.re i n) hp (pow_pos (freq_pos n) _)
    (g := fun z => G z i n d) (f := fun z => b.load z (cut M (U z)) i n d)
    ((ha _ (foot hv hz)).lower (show j+1 ≤ 2 by omega) i n d)
    (fun w hw => h.angular hw ((hd w hw).cap hM) hj i n d)

theorem construct_smooth (h : Size a x y b c K) (hg : Good (wall a x y) G)
    (hs : ∀ z ∈ wall a x y, Short b.m (G z)) (hh : Smooth (wall a x y) G) (hD : 0 ≤ D) :
    ∃ U, Built a x y D b G U ∧ Smooth (triangle a x y) U := by
  obtain ⟨A,hA,ha⟩ := hg.bounded
  let M := A + amount K D b.m/c
  have hp : 0 < M := add_pos_of_nonneg_of_pos hA (div_pos (amount_pos h.pos hD _) h.damp)
  obtain ⟨U,hu⟩ := h.solve hp hg
  obtain ⟨Q,hQ,hq⟩ := hu.1.bounded
  exact ⟨U,⟨hu.1,fun _ => clipped_short h.valid hu hs,fun _ hz => hu.entry hz,
    fun _ hw => clipped_exact h.valid hu hp (fun _ => h.recover hp hD hu ha hw)⟩,
    clip_boost h hu hp hh (clip_boost h hu hp hh
      ⟨Q,hQ,fun z hz => gain_zero.mpr (hq z hz)⟩ (Nat.zero_le 1)) le_rfl⟩

lemma speed_short (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (F : Trace) (z : ℂ) :
    Short m (Section.speed a η χ X m F z) := by
  intro i n d hd
  simp [Section.speed,entry,truncate,not_le_of_gt hd]

lemma varied_short (ha : a.Valid) (hu : (b.varied H U).Solves a x y V)
    (hh : ∀ z ∈ wall a x y, Short b.m (H z)) (hz : z ∈ triangle a x y) :
    Short b.m (V z) := by
  intro i n d hd
  have hv := velocity_slope ha i n
  rw [hu.2 hz]
  simp [Problem.step,out,Coeff.varied,drive,loadTerm,Coeff.variation,Coeff.timePart,truncate,
    not_le_of_gt hd,hh _ (foot hv hz) i n d hd]

lemma defect_short (hu : Short b.m (U z)) (hv : Short b.m (V z)) :
    Short b.m (defect a b U V z) := by
  intro i n d hd
  rw [defect_entry,drift,hu i n d hd,hv i n d hd,Coeff.load,truncate,ite_eq_right (not_le_of_gt hd)]
  ring

end Tracks
end DelayedHopf

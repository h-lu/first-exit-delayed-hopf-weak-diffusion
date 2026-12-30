module

public import HopfSolutions.Proof.SectorBound

/-! Choosing the continuations over the entire circle and proving the uniform polar law on the lattice sublevel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sector

open Carrier Slit Hyperbolic

variable {a : Data} {η χ χ₀ g : ℝ} {A : Waves}

def T (a : Data) (η : ℝ) (X : Space) :=
  blowup (‖Cwave a η .plus X‖^2) (‖Cwave a η .minus X‖^2)

lemma family (ha : a.Valid) (hA : CarrierPair a η χ A) :
    ∃ W, ContinuedFamily a η χ A W ∧ ∀ X, 0 < ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 →
      ∃ p : LogPair (initial a η X) (T a η X), Regular p ∧ W X = p.wave χ := by
  have point (X : Space) : ∃ w : Factors,
      (if ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 = 0 then w = fun _ _ => 0
       else Continued a η χ A X (T a η X) w) ∧
      (0 < ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 →
        ∃ p : LogPair (initial a η X) (T a η X), Regular p ∧ w = p.wave χ) := by
    by_cases he : ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 = 0
    · exact ⟨fun _ _ => 0,by simp [he]⟩
    have hs := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm he)
    obtain ⟨p,hp⟩ := constructed (u := initial a η X) (T := T a η X) hs rfl
    exact ⟨p.wave χ,by rw [ite_eq_right he]; exact p.continued χ ha hA,
      fun _ => ⟨p,hp,rfl⟩⟩
  choose W h1 h2 using point
  exact ⟨W,h1,h2⟩

theorem polarLaw (ha : a.Valid) (hl : Lattice a g) (hχ : 0 < χ₀) : PolarLaw a χ₀ g := by
  intro θ hθ
  obtain ⟨c,B,hc,hB,h⟩ := on_level ha hl
  obtain ⟨K,hK,hu⟩ := uniform_log ha hθ.1 hc hB
  obtain ⟨L,hL,he⟩ := exp_bound a hχ hK
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hu.and he)
  refine ⟨r/2,L,half_pos hr,hL,?_⟩
  filter_upwards [h] with η hh χ hχ' A hA
  obtain ⟨W,hW,hp⟩ := family ha hA
  refine ⟨W,hW,?_⟩
  intro X hX d hd hs hg
  have hU := hh X hX
  have hpos : ∀ i, 0 < ‖Cwave a η i X‖^2 := fun i => hc.trans_le (hU i).1
  have hsum := add_pos (hpos .plus) (hpos .minus)
  obtain ⟨p,hp',hwp⟩ := hp X hsum
  have hc' := clock_bound (u := initial a η X) (T := T a η X) hc (fun j => (hU j).1) rfl
  have hm := hr' (show d ∈ Metric.ball (0:ℂ) r by rw [Metric.mem_ball,dist_zero_right]; linarith)
  obtain ⟨hb,hy⟩ := hm.1 hd hg _ _ _ p hp' hU hc' (tx_def hsum.ne')
  refine ⟨Or.inr hb,?_⟩
  intro i j
  have hz : Cwave a η j X ≠ 0 := by
    intro hz
    have ht := hpos j
    simp [hz] at ht
  obtain ⟨hN,hE⟩ := exact_factor ha p W hwp (norm_pos_iff.mp hd) hb i j
    (hp' c B hc hB hU j).1 hz
  refine ⟨hN,?_⟩
  unfold time at hE
  rw [hE]
  exact hm.2 hd χ hχ' _ _ (hy j) i

end Sector
end DelayedHopf

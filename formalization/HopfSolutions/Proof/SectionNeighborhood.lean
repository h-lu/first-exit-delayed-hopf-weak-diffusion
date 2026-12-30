module

public import HopfSolutions.Proof.SectionTransfer

/-! Choice of a neighborhood strictly before the singularity and agreement on its real interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open Initial (EntranceAt)


lemma Initial.EntranceAt.mono {a : Data} {η x Y r r' K K' : ℝ} {u : Trajectory} {A : Waves}
    (h : EntranceAt a η u A x Y r K) (he : 0 < η) (hr : r' ≤ r) (hk : K ≤ K') :
    EntranceAt a η u A x Y r' K' := by
  obtain ⟨hs,F,U,w,hf,hu,h⟩ := h
  exact ⟨fun s hh => (hs s hh).trans (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)),
    F,U,w,hf,hu,fun t ht => Initial.SectionNorm.mono (W := U) (h t ht) he hr hk⟩

namespace Late

open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}


variable {x Y w r K : ℝ}

def apexTime (a : Data) (B Y : ℝ) := B+1+(Y+1)/a.q

lemma apexTime_lower (ha : a.Valid) (B : ℝ) (hy : 0 ≤ Y) : B+1 ≤ apexTime a B Y := by
  have := q_pos ha
  unfold apexTime
  exact le_add_of_nonneg_right (by positivity)

lemma left_bound (ha : a.Valid) (B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), cut a η ≤ -B-1 := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop ((B+1)/cutDepth a))] with η h
  unfold cut
  linarith only [(div_le_iff₀ (cutDepth_pos ha)).mp h]

lemma neighborhood (ha : a.Valid) (hc : cut a η ≤ -B-1)
    (hx : |x| ≤ B) (hw : w ≤ 1) : strip x Y w ⊆ region a η (apexTime a B Y) (x+w) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz.1
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  refine ⟨by linarith,by linarith,?_⟩
  have hq := q_pos ha
  unfold apexTime
  have hh := mul_div_cancel₀ (Y+1) hq.ne'
  linarith only [hh,hz.2,hw,mul_nonneg hq.le (show 0 ≤ B+1-z.re by linarith)]

lemma Solution.at_section (q : Solution a η B e χ h p U u)
    (hs : strong a η (p.r/64)) (hw : 0 < w) (hy : 0 ≤ Y)
    (hz : strip x Y w ⊆ region a η B e) (hx : slow a η e ∈ a.window)
    (hr : r ∈ Ioc 0 (p.r/32))
    (hl : ∀ z ∈ strip x Y w, Initial.SectionNorm a η
      (Initial.linearTrace a η) (Initial.free a η) z (r/2) K)
    {v : Trajectory} (hv : Mild a η (-beta χ) v)
    {A : Waves} (hA : CarrierPair a η χ A) :
    EntranceAt a η v A x Y (r/2) (max (p.uniform a B*alg) (K+p.fee a B r)) := by
  have real_in (t : ℝ) (ht : |t-x| < w) : (t:ℂ) ∈ region a η B e :=
    hz ⟨ht,by simp only [Complex.ofReal_im,abs_zero]; positivity⟩
  have hx' := (real_in x (by simpa)).2.1
  refine ⟨fun y hy => (q.axis hx hv ⟨hy.1,hy.2.trans ((slow_iff _ q.he).mpr hx')⟩).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)),
    sectionTrace a η u,U,w,⟨hw,q.analytic (strip_open x Y w) hz,?_⟩,?_,?_⟩
  · intro t ht
    have hh := real_in t ht
    have hs : slow a η t ∈ Icc (-a.T) (slow a η e) :=
      ⟨q.past.start.trans ((slow_iff a q.he).mpr hh.1),(slow_iff a q.he).mpr hh.2.1⟩
    refine ⟨⟨hs.1,hs.2.trans hx.2⟩,fun j => ?_⟩
    rw [(q.axis hx hv hs).1,sectionTrace,Function.comp_apply,Initial.section_real]
  · intro i
    exact ⟨(q.carriers.analytic i).mono (fun _ ht => (hz ht).2.1.trans_lt q.last),
      fun t ht => q.carriers.restrict A hA i t ((real_in t ht).2.1.trans q.last.le)⟩
  exact fun z ht => (q.transfer hs (hz ht) hr (hl z ht)).mono q.he le_rfl (le_max_right ..)

end Late
end DelayedHopf

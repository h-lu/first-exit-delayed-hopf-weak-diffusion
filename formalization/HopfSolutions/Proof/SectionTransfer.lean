module

public import HopfSolutions.Proof.SectionComparison

/-! All four frozen strip estimates follow from the linear estimates and the nonlinear correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}


def Params.fee (p : Params) (a : Data) (B r : ℝ) :=
  p.distance a B*Initial.mass r*(1+totalMass)
lemma Params.fee_pos (p : Params) (a : Data) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < p.fee a B r :=
  mul_pos (mul_pos (p.distance_pos ..) (Initial.mass_pos hr)) (add_pos zero_lt_one totalMass_pos)

lemma Solution.transfer {r K : ℝ} (q : Solution a η B e χ h p U u)
    (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e)
    (hr : r ∈ Ioc 0 (p.r/32))
    (hl : Initial.SectionNorm a η (Initial.linearTrace a η) (Initial.free a η) t (r/2) K) :
    Initial.SectionNorm a η (sectionTrace a η u) U t (r/2) (K+p.fee a B r) := by
  have he := q.he
  have hk := p.distance_pos a B
  have hm := Initial.mass_pos hr.1
  have hw := totalMass_pos
  have h₁ : K*η + p.distance a B*η*Initial.mass r ≤ (K+p.fee a B r)*η := by
    unfold Params.fee
    linarith only [mul_pos (mul_pos (mul_pos hk he) hm) hw]
  have h₂ : p.distance a B*Initial.mass r*totalMass ≤ p.fee a B r := by
    unfold Params.fee
    linarith only [mul_pos hk hm]
  refine ⟨fun i => ((strips (hl.1 i) hr.1 (q.incident ht hr.2 i))).mono le_rfl h₁,
    ?_,(strips hl.2.2.1 hr.1 (q.central hs ht hr.2)).mono le_rfl h₁,?_⟩
  · have hh := tails (G := sectionTrace a η u) hl.2.1 hr.1
      (show 0 ≤ p.distance a B*η*Real.sqrt η by positivity)
      (fun n hn m hm => q.fixed_odd ht hr.2 (by rw [index_at hm]; exact hn.2))
    apply hh.mono le_rfl
    linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ η*Real.sqrt η)]
  have hh := tails (G := sectionTrace a η u) hl.2.2.2 hr.1
    (show 0 ≤ p.distance a B*η^3 by positivity)
    (fun n hn m hm => q.fixed_even hs ht hr.2 (by rw [index_at hm]; exact hn.1))
  apply hh.mono le_rfl
  linarith only [mul_le_mul_of_nonneg_right h₂ (pow_pos he 3).le]

lemma strip_open (x Y w : ℝ) : IsOpen (strip x Y w) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

lemma Solution.analytic (q : Solution a η B e χ h p U u) {S : Set ℂ}
    (ho : IsOpen S) (hs : S ⊆ region a η B e) (j : ℤ) :
    AnalyticOnNhd ℂ (fun t => sectionTrace a η u t j) S := by
  let V := time a η ⁻¹' S
  have hv : IsOpen V := ho.preimage (by unfold time; fun_prop)
  have hw : V ⊆ slab a η B e := by
    intro z hz
    simpa only [section_time _ q.he] using q.in_region (hs (show time a η z ∈ S from hz))
  have ha := (q.reg j).analytic hv hw
  have hc : Differentiable ℂ (Initial.sectionTime a η) := by unfold Initial.sectionTime; fun_prop
  intro t ht
  have hx : Initial.sectionTime a η t ∈ V := by
    change time a η (Initial.sectionTime a η t) ∈ S
    rwa [time_section _ q.he]
  exact (ha _ hx).comp (hc.analyticAt t)

end Late
end DelayedHopf

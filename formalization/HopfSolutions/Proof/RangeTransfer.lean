module

public import HopfSolutions.Proof.RangeParity

/-! Two successive parity gains and the full entrance trace in spatial strip norms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open Initial (EntranceAt)

namespace Late.Wide

open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}

def Params.distance (p : Params) (a : Data) (B : ℝ) :=
  max (p.C*profile a B) (max (p.change a B) (p.even a B))

lemma Params.distance_pos (p : Params) (a : Data) (B : ℝ) : 0 < p.distance a B :=
  lt_max_of_lt_left (mul_pos p.hC (profile_pos ..))

namespace Solution
variable (q : Solution a η B e χ h p U u) {r : ℝ}
include q

lemma fixed_change (ht : t ∈ region a η B e) (hr : r ≤ p.r/32) (j : ℤ) :
    ‖difference a η U u t j‖ ≤ p.distance a B*η*E a η r j := by
  have h₁ : p.change a B ≤ p.distance a B := (le_max_left ..).trans (le_max_right ..)
  exact (q.difference_bound ht j).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ q.he.le)
      (E_mono (by linarith [p.hr,(q.hwidth ht).1]) ..)
      (E_pos ..).le (mul_pos (p.distance_pos ..) q.he).le)

lemma fixed_even (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e)
    (hr : r ≤ p.r/32) (hj : Even (index a η j)) :
    ‖sectionTrace a η u t j - Initial.linearTrace a η t j‖ ≤
      p.distance a B*η^3*E a η r j := by
  have h₁ : p.even a B ≤ p.distance a B := (le_max_right ..).trans (le_max_right ..)
  exact (q.even_error hs ht hj).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (pow_pos q.he 3).le)
      (E_mono hr ..) (E_pos ..).le (mul_pos (p.distance_pos ..) (pow_pos q.he 3)).le)

lemma fixed_odd (ht : t ∈ region a η B e) (hr : r ≤ p.r/32) (hj : |index a η j| ≠ 1) :
    ‖sectionTrace a η u t j - Initial.linearTrace a η t j‖ ≤
      p.distance a B*η*Real.sqrt η*E a η r j := by
  have hh := q.fixed_change ht hr j
  rw [difference,patch_add q.he,patch_rest hj,add_zero,scaled,scaled,← sub_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.mpr q.he)] at hh
  rwa [mul_right_comm (p.distance a B*η)]

lemma central (hs : strong a η (p.r/64)) (ht : t ∈ region a η B e)
    (hr : r ≤ p.r/32) (m : ℤ) :
    ‖(band a η (sectionTrace a η u) t 0 m/(η:ℂ)^2 + Initial.low a m) -
      (band a η (Initial.linearTrace a η) t 0 m/(η:ℂ)^2 + Initial.low a m)‖ ≤
      p.distance a B*η*Initial.decay r m := by
  have he := q.he
  have hd := p.distance_pos a B
  have hm := Initial.decay_pos r m
  rw [add_sub_add_right_eq_sub,← sub_div,band,band]
  split_ifs with h
  · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le,div_le_iff₀ (pow_pos he 2)]
    exact (q.fixed_even hs ht hr (j := 0*N a η+m)
      (by rw [index_at h]; exact ⟨0,by norm_num⟩)).trans
      ((mul_le_mul_of_nonneg_left (E_single h 0 r) (by positivity :
        0 ≤ p.distance a B*η^3)).trans_eq (by ring))
  rw [sub_self,zero_div,norm_zero]
  positivity

lemma incident (ht : t ∈ region a η B e) (hr : r ≤ p.r/32) (i : Side) (m : ℤ) :
    ‖(band a η (sectionTrace a η u) t i.sign m/(Real.sqrt η:ℂ) - fourierCoeff (U i t) m) -
      (band a η (Initial.linearTrace a η) t i.sign m/(Real.sqrt η:ℂ) -
        fourierCoeff (Initial.free a η i t) m)‖ ≤ p.distance a B*η*Initial.decay r m := by
  have hh := q.he
  have hd := p.distance_pos a B
  rw [band,band]
  split_ifs with hm
  · let j := i.sign*N a η+m
    have hi : index a η j = i.sign := index_at hm _
    have h := q.fixed_change ht hr j
    rw [difference,patch_add hh,patch_main hi,show off a η j = m from off_at hm _,
      correction_eq,mode] at h
    apply le_trans _ (mul_le_mul_of_nonneg_left (E_single hm i.sign r) (mul_pos hd hh).le)
    convert h using 2
    unfold sectionTrace Initial.linearTrace scaled j
    simp only [Function.comp_apply]
    ring
  rw [Initial.free_coeff,ite_eq_right hm,zero_div,zero_sub,sub_zero,sub_zero,norm_neg]
  have hr' := p.hr
  have hw := W_pos a t
  have he : Initial.decay (8*p.r) m ≤ η*Initial.decay r m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (q.strong.one q.carriers.small)
      (Initial.decay_pos ..).le)
    rw [Initial.decay,Initial.decay,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (away q.hn hm) hr'.le,
      mul_le_mul_of_nonneg_right hr (abs_nonneg (m:ℝ)),mul_nonneg hr'.le (abs_nonneg (m:ℝ))]
  have h₁ := (mul_le_mul_of_nonneg_left (W_max q.ha ht) p.hC.le).trans
    (show p.C*profile a B ≤ p.distance a B from le_max_left ..)
  exact (q.carriers.bound t (ht.2.1.trans q.last.le) i m).1.trans
    ((mul_le_mul h₁ he (Initial.decay_pos ..).le hd.le).trans_eq (by ring))

end Solution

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

variable {x Y w r K : ℝ}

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

end Late.Wide
end DelayedHopf

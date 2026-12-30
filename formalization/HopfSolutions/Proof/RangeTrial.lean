module

public import HopfSolutions.Proof.RangeFrame

/-! Trial norm, reflected cubic terms and a fixed majorant over the full phase interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late.Wide

open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}


structure Invariant (a : Data) (η B e : ℝ) (p : Params) (U : Pair) (u : Trace) : Prop where
  reg : Iteration.Regular (slab a η B e) u
  early : Iteration.Ball a η (slow a η B) (Iteration.gate a η) p.r (Iteration.size a p.L) u
  late : ∀ t ∈ region a η B e, Trial a η (p.b a η t) (p.R a B) U u t

namespace Frame
variable (q : Frame a η B e χ h p U)
include q

lemma he : 0 < η := q.carriers.small.1

lemma hn : 0 < N a η := q.carriers.site

lemma hs : p.r ∈ Icc 0 (a.σ/2) := ⟨p.hr.le,by linarith [q.linear.src,p.hr]⟩

lemma hβ : ‖-beta χ‖ ≤ 2*(1+p.P) := Iteration.beta_range q.phase

lemma start : -a.T ≤ slow a η e := q.past.start.trans ((slow_iff a q.he).mpr q.first)

lemma hwidth (ht : t ∈ region a η B e) : p.b a η t ∈ Icc (p.r/2) p.r :=
  range_width q.he p.hc q.shrink ht

lemma inside (ht : t ∈ region a η B e) : p.b a η t ∈ Icc 0 p.r :=
  ⟨(half_pos p.hr).le.trans (q.hwidth ht).1,(q.hwidth ht).2⟩

lemma hw (ht : t ∈ region a η B e) :
    Cells.Mixed (lowWeight a) (E a η (p.b a η t)) (budget a) :=
  mixed q.ha q.hn ⟨(q.inside ht).1,by linarith [(q.hwidth ht).2,q.linear.src,p.hr]⟩

lemma in_region (ht : t ∈ region a η B e) :
    Initial.sectionTime a η t ∈ slab a η B e :=
  region_slab q.ha q.he q.roof.toApex q.positive ht

lemma early_subset : slab a η B (cut a η) ⊆ slab a η B e :=
  fun _ hz => ⟨hz.1.trans ((slow_iff _ q.he).mpr q.first),hz.2⟩

lemma initial : Invariant a η B e p U (Late.seed a η U) :=
  ⟨seed_regular q.ha q.roof.toApex q.carriers q.last.le,
    early_seed q.ha q.roof q.tangent q.carriers q.hs.2 (q.first.trans q.last.le) q.past q.seed,
    fun _ _ => seed_trial a q.he _ (p.R_pos a B) U _⟩

lemma compare (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e) :
    Contrast (lowWeight a) (E a η (p.b a η t)) (s η) (W a t)
      (min (W a t) (delta a η (p.R a B) t)) (p.main a B) (scaled a η u t) (pure a η U t) :=
  comparison q.ha q.base q.carriers q.linear q.strong q.last.le ht (q.inside ht)
    (p.R_one a B) q.large (q.norm t ht) (hu.late _ ht)

lemma thirds (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e) :
    Blend (lowWeight a) (E a η (p.b a η t)) (react (scaled a η u) t)
      (p.cubic a B*s η^3) (p.cubic a B*W a t) ∧
    Blend (lowWeight a) (E a η (p.b a η t)) (react (scaled a η u) t-react (pure a η U) t)
      (p.cubic a B*s η^3) (p.cubic a B*delta a η (p.R a B) t*W a t) := by
  have hv := q.compare hu (region_conj ht)
  simp only [W_conj,delta_conj,Params.b,width_conj] at hv
  exact Contrast.cube (q.hw ht) (late_scales q.ha q.carriers.small (p.R_one a B) ht)
    (q.compare hu ht) hv (s_delta q.ha q.carriers.small (p.R_one a B) ht) (min_le_right ..)

lemma low (ht : t ∈ region a η B e) (hj : index a η j ≠ 0) :
    lowWeight a j ≤ embed (2*p.r)*W a t*E a η (p.b a η t) j := by
  have he := q.he
  have hw := W_pos a t
  have hE := E_pos a η (p.b a η t) j
  have hp := embed_pos (mul_pos zero_lt_two p.hr)
  have h₁ := (q.strong.floor q.ha q.carriers.small ht).trans
    (mul_le_of_le_one_left hw.le (pow_le_one₀ he.le q.carriers.small.2))
  exact (carrier_low q.hn p.hr (q.inside ht) (by linarith [q.linear.src]) hj).trans
    ((mul_le_mul_of_nonneg_right h₁ (mul_pos hp hE).le).trans_eq (by ring))

end Frame

def Params.uniform (p : Params) (a : Data) (B : ℝ) :=
  max (Iteration.size a p.L*(mix a + 1)) (p.main a B*(budget a + profile a B))

lemma Params.uniform_pos (p : Params) (a : Data) (B : ℝ) : 0 < p.uniform a B :=
  lt_max_of_lt_left (mul_pos (Iteration.size_pos a p.hL) (add_pos (mix_pos a) zero_lt_one))

namespace Frame
variable (q : Frame a η B e χ h p U)
include q

lemma eta2 : η^2 ≤ Real.sqrt η := by
  rw [← s_eq q.he]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ((s_small q.carriers.small).trans q.carriers.small.2)

lemma fixed_weight :
    Cells.Cover (E a η (p.r/2)) (32*totalMass^2) :=
  E_cover q.hn (half_pos p.hr).le

lemma upper : 0 ≤ p.uniform a B*Real.sqrt η :=
  mul_nonneg (p.uniform_pos a B).le (Real.sqrt_pos.mpr q.he).le

lemma domain : Iteration.Domain a η (slow a η B) (slow a η e) 0
    (E a η (p.r/2)) (32*totalMass^2) (p.uniform a B*Real.sqrt η) :=
  ⟨q.he,q.roof.toApex,q.start,by norm_num,q.fixed_weight,by positivity,q.upper⟩

lemma total (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e) (j : ℤ) :
    ‖scaled a η u t j‖ ≤ p.main a B*(budget a + profile a B)*E a η (p.b a η t) j := by
  have hm := p.main_pos a B
  have hs := (s_small q.carriers.small).trans q.carriers.small.2
  have hv := E_pos a η (p.b a η t) j
  have h₁ := (mul_le_of_le_one_left (low_pos a j).le hs).trans ((q.hw ht).bound j)
  have h₂ := mul_le_mul_of_nonneg_right (W_max q.ha ht) hv.le
  apply ((q.compare hu ht).all j).trans
  unfold profile
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,mul_le_mul_of_nonneg_left h₂ hm.le]

lemma bounded (hu : Invariant a η B e p U u) :
    Iteration.Bound (slab a η B e) (E a η (p.r/2)) (p.uniform a B*Real.sqrt η) u := by
  intro z hz j
  rcases late_or_early q.he hz with hh|hh
  · have hv := hu.early.coarse q.ha q.past q.hs (Iteration.size_pos a p.hL).le _ hh j
    apply hv.trans
    exact mul_le_mul (mul_le_mul (le_max_left ..) q.eta2 (sq_nonneg _) (p.uniform_pos ..).le)
      (E_mono (half_le_self p.hr.le) ..) (E_pos ..).le q.upper
  have hv := q.total hu hh j
  have ht := (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg η))
  rw [← Real.norm_of_nonneg (Real.sqrt_nonneg η),← Complex.norm_real,← norm_mul,
    scaled_mul q.he,section_time _ q.he,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg η),
    ← mul_assoc,mul_comm (Real.sqrt η)] at ht
  exact ht.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))
    (E_mono (q.hwidth hh).1 ..) (E_pos ..).le q.upper)

lemma approx_force (hu : Invariant a η B e p U u) (j : ℤ) :
    Approximable (slab a η B e) (Cells.forcing (-beta χ) u j) :=
  hu.reg.reaction (compact q.ha q.roof.toApex _) (fun _ hz => wedge_reflect hz)
    q.fixed_weight (q.bounded hu) q.upper _ _

end Frame

end Late.Wide
end DelayedHopf

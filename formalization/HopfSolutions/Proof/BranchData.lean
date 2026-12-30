module

public import HopfSolutions.Proof.BranchZone
public import HopfSolutions.Proof.TaylorOps

/-! The real clock, the phase logarithms and the scale parameter as analytic functions of displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p q : ℂ} {α β' : ℂ → ℂ} {j : Channel}


def jump (a : Data) (η : ℝ) (X : Space) :=
  scaleFactor a (intensity a η X .plus) (intensity a η X .minus)

def logMass (a : Data) (η : ℝ) (X : Space) (i : Side) := (Real.log ‖Cwave a η i X‖:ℂ)

structure Inputs (a : Data) (η : ℝ) (X : Space) (r K : ℝ) : Prop where
  valid : a.Valid
  pos : 0 < r
  cap : 0 < K
  alive : ∀ y : ℝ, |y| ≤ r → ∀ i, 0 < intensity a η (X+(y:Space)) i
  lift : Disk r K (fun y => (tx a η (X+(y:Space)):ℂ))
  arg : Disk r K (fun y => jump a η (X+(y:Space)))
  wave : ∀ i, Disk r K (fun y => Cwave a η i (X+(y:Space)))
  log : ∀ i, Disk r K (fun y => logMass a η (X+(y:Space)) i)

lemma inputs_of_zone (ha : a.Valid) (hr : 0 < r) (hk : 0 < K)
    (hs : ∀ z, ‖z‖ ≤ r → ∀ i, ‖feed a η X z i‖ ≤ K)
    (hz : ∀ z, ‖z‖ ≤ r → Zone a K (datum a η X z .plus) (datum a η X z .minus)) :
    Inputs a η X r K := by
  have hD (i) (z) := (analytic_datum a η X i).analyticAt z
  have h₀ (z) (hw : ‖z‖ ≤ r) (i) : datum a η X z i ∈ Complex.slitPlane ∧
      ‖Complex.log (datum a η X z i)‖ ≤ K := by
    have h := hz z hw
    cases i
    · exact ⟨h.valid.1,h.logp⟩
    · exact ⟨h.valid.2.1,h.logq⟩
  have hp (y : ℝ) (hy : |y| ≤ r) (i) : 0 < intensity a η (X+(y:Space)) i := by
    have he := Complex.slitPlane_ne_zero (h₀ y (by simpa) i).1
    rw [datum_match] at he
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (Complex.ofReal_ne_zero.mp he))
  refine ⟨ha,hr,hk,hp,?_,?_,?_,?_⟩
  · refine ⟨fun z => Geometry.instant a (datum a η X z .plus) (datum a η X z .minus),
      fun z hu => ⟨(hz z hu).valid.analytic (hD _ z) (hD _ z),(hz z hu).clock⟩,?_⟩
    intro y hy
    dsimp only
    rw [datum_match,datum_match,Geometry.instant_eq ha (hp y hy _) (hp y hy _),
      tx_def (add_pos (hp y hy .plus) (hp y hy .minus)).ne']
    rfl
  · refine ⟨fun z => scaleFactor a (datum a η X z .plus) (datum a η X z .minus),
      fun z hu => ⟨(hz z hu).reg (hD _ z) (hD _ z),(hz z hu).scale⟩,?_⟩
    intro y _
    simp only [datum_match,jump]
  · intro i
    exact ⟨fun z => feed a η X z i,fun z hu => ⟨(analytic_feed a η X i).analyticAt z,hs z hu i⟩,
      fun y _ => by simp only [feed_real,initial]⟩
  intro i
  refine ⟨fun z => Complex.log (datum a η X z i)/2,fun z hu =>
    ⟨((Geometry.log_analytic (h₀ z hu i).1).comp (f := fun z => datum a η X z i)
      (hD i z)).div_const,?_⟩,?_⟩
  · rw [norm_div]
    norm_num
    linarith [(h₀ z hu i).2]
  intro y hy
  dsimp only
  rw [datum_match,← Complex.ofReal_log (hp y hy i).le,intensity,Real.log_pow,logMass]
  push_cast
  ring


theorem inputs (ha : a.Valid) {g : ℝ} (hl : Lattice a g) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ X ∈ sublevel a η (3*g), Inputs a η X r K := by
  obtain ⟨c,B,hc,_,hB⟩ := Sector.on_level ha hl
  obtain ⟨s,C,hs,hC,hz⟩ := zones ha hc B
  obtain ⟨t,D,ht,hD,hd⟩ := feed_bounds ha
  let r := min t (s/(2*D^2))
  have hr : 0 < r := lt_min ht (by positivity)
  have hk : 0 < max C D := lt_max_of_lt_left hC
  refine ⟨r,_,hr,hk,?_⟩
  filter_upwards [hB,hd] with η hη he X hX
  apply inputs_of_zone ha hr hk (fun z hw i =>
    ((he X z (hw.trans (min_le_left ..)) i).1).trans (le_max_right ..))
  intro z hw
  have hb (i : Side) : ‖datum a η X z i - intensity a η X i‖ ≤ s :=
    (datum_move (he X) (hw.trans (min_le_left ..)) i).trans (by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 2*D^2)).mp (hw.trans (min_le_right ..)))
  exact (hz _ (hη X hX .plus) _ (hη X hX .minus) _ _ (hb .plus) (hb .minus)).strengthen
    (le_max_left ..)

lemma Inputs.nonzero (h : Inputs a η X r K) (hy : |x| ≤ r) (i : Side) :
    Cwave a η i (X+(x:Space)) ≠ 0 := by
  have hh := h.alive _ hy i
  intro he
  simp [intensity,he] at hh

lemma Inputs.finite (h : Inputs a η X r K) (hy : |x| ≤ r) :
    arrival a η (X+(x:Space)) ≠ ⊤ := by
  have hh := (add_pos (h.alive x hy .plus) (h.alive x hy .minus)).ne'
  unfold intensity at hh
  simp [arrival,hh]

def polarBound (a : Data) (χ₀ K : ℝ) :=
  Real.exp ((a.p+χ₀)*a.M*K) * (K * Real.exp K) * Real.exp (χ₀*K)

lemma polar_exp (a : Data) (η χ : ℝ) (X : Space) (i : Side) (hz : Cwave a η i X ≠ 0) :
    polar a η χ X i =
      Complex.exp ((-Complex.I*(a.p+χ)*a.M) * tx a η X) *
      (Cwave a η i X * Complex.exp (-1*logMass a η X i)) *
      Complex.exp ((-Complex.I*χ)*logMass a η X i) := by
  simp only [polar,logMass,neg_one_mul,Complex.exp_neg,← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr hz),div_eq_mul_inv]
  push_cast
  ring_nf

lemma Inputs.polar_disk (h : Inputs a η X r K) (hc : |χ| ≤ χ₀) (i) :
    Disk r (polarBound a χ₀ K) (fun x => polar a η χ (X+(x:Space)) i) := by
  have h₁ := (h.lift.scale (-Complex.I*(a.p+χ)*a.M)).exp
  have h₂ := (h.wave i).mul ((h.log i).scale (-1)).exp
  have h₃ := ((h.log i).scale (-Complex.I*χ)).exp
  apply ((h₁.mul h₂).mul h₃).congr (g := fun x => polar a η χ (X+(x:Space)) i)
    (fun x hx => (polar_exp a η χ _ i (h.nonzero hx i)).symm) |>.mono le_rfl
  have hm := h.valid.M_pos
  have hp := h.valid.p_pos
  have hk := h.cap
  have hg := (abs_nonneg χ).trans hc
  simp only [polarBound,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  have hu : |a.p+χ| ≤ a.p+χ₀ :=
    (abs_add_le ..).trans (add_le_add (abs_of_pos hp).le hc)
  gcongr

end Branch
end DelayedHopf

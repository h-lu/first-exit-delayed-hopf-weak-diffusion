module

public import HopfSolutions.Proof.DiskMargin
public import HopfSolutions.Proof.TranslationFourier
public import HopfSolutions.Proof.Projected

/-! Complex wave profiles on the half-plane preceding the first cut, with the prescribed real values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Initial

variable {a : Data} {η h k K B D χ : ℝ} {t : ℂ} {A : Waves}

def field (a : Data) (η χ : ℝ) (i : Side) (t z : ℂ) (X : Space) :=
  Complex.exp (a.lam*t) *
    factor χ (feed a η X z) (datum a η X z) (productTime a t) i

def wave (a : Data) (η χ : ℝ) (i : Side) (t : ℂ) : Profile :=
  if h : Continuous (field a η χ i t 0) then ⟨_,h⟩ else 0

lemma product_entire (a : Data) : Differentiable ℂ (productTime a) := by
  unfold productTime
  fun_prop

lemma field_translate (a : Data) (η χ : ℝ) (i : Side) (t : ℂ)
    (x : ℝ) (X : Space) :
    field a η χ i t x X = field a η χ i t 0 (X+(x:Space)) := by
  simp only [field,feed_real,datum_real,feed_zero,datum_zero]

variable (b : Buffer a η h k K B D)
include b

lemma Buffer.joint {Y : Type*} [TopologicalSpace Y]
    {X : Y → Space} {w z : Y → ℂ} (hX : Continuous X)
    (hw : Continuous w) (hz : Continuous z)
    (hp : ∀ y, ‖z y‖ ≤ k) (ht : ∀ y, (w y).re ≤ tStar a η-h)
    (χ : ℝ) (i : Side) :
    Continuous fun y => field a η χ i (w y) (z y) (X y) := by
  have hf := (continuous_apply i).comp ((cont_feed a η).comp (hX.prodMk hz))
  have hi := continuous_integral (S := Set.univ)
    ((cont_datum a η).comp (hX.prodMk hz)).continuousOn
    ((product_entire a).continuous.comp hw).continuousOn b.margin
    (fun y _ => b.safe (X y) (z y) (hp y) (w y) (ht y)) i
  have he : Continuous (fun y => Complex.exp (a.lam*w y)) := by fun_prop
  exact he.mul (hf.mul (continuous_const.mul (continuousOn_univ.mp hi)).cexp)

lemma Buffer.wave_eq (ht : t.re ≤ tStar a η-h) (χ : ℝ) (i : Side) :
    ⇑(wave a η χ i t) = field a η χ i t 0 := by
  have hc : Continuous (field a η χ i t 0) := b.joint continuous_id
    continuous_const continuous_const (fun _ => (norm_zero (E := ℂ)).le.trans b.radius.le) (fun _ => ht) χ i
  rw [wave,dite_eq_left hc]
  rfl

lemma Buffer.translations (ht : t.re ≤ tStar a η-h) (χ : ℝ) (i : Side) :
    Translates k (field a η χ i t) := by
  let S := Metric.closedBall (0:ℂ) k
  have hz (z : ℂ) (hh : z ∈ S) : ‖z‖ ≤ k := by simpa [S,Metric.mem_closedBall] using hh
  refine ⟨b.joint continuous_fst continuous_const
    (continuous_subtype_val.comp continuous_snd) (fun y => hz _ y.2.property)
    (fun _ => ht) χ i,fun X => ?_,field_translate a η χ i t⟩
  have hs := isCompact_closedBall (0:ℂ) k
  have h1 := regular_integral hs
    (u := datum a η X) (fun j => Approximable.of_entire (analytic_datum a η X j))
    (Approximable.const (productTime a t)) b.margin (fun z h => b.safe X z (hz z h) t ht) i
  exact (Approximable.const _).mul ((Approximable.of_entire (analytic_feed a η X i)).mul
    (((Approximable.const (beta χ)).mul h1 hs).post Complex.differentiable_exp hs) hs) hs

lemma Buffer.restriction (ha : a.Valid) (hA : CarrierPair a η χ A)
    (i : Side) (x : ℝ) (hx : x ≤ tStar a η-h) (X : Space) :
    wave a η χ i x X = A i x X := by
  rw [b.wave_eq (t := (x:ℂ)) hx,field,feed_zero,datum_zero]
  by_cases hu : ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 = 0
  · have hz : initial a η X i = 0 := by
      rw [initial,← norm_eq_zero]
      cases i <;> nlinarith [sq_nonneg ‖Cwave a η .plus X‖,sq_nonneg ‖Cwave a η .minus X‖]
    rw [factor,hz,zero_mul,mul_zero,vanishes ha hA hu]
  have ht := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hu)
  obtain ⟨p,_⟩ := Slit.constructed (u := initial a η X) ht rfl
  have hv := b.safe X 0 ((norm_zero (E := ℂ)).le.trans b.radius.le) (x:ℂ) hx
  rw [datum_zero] at hv
  have he := hv.2
  rw [norm_squares,norm_squares,Clock.speed,← div_eq_mul_inv,
    div_lt_iff₀ p.pos,one_mul] at he
  rw [factor_eq p b.margin hv ((lt_add_of_pos_right _ b.margin).trans he),
    ((p.continued χ ha hA).1 i).2.2.1,← mul_assoc]
  exact (congrArg (· * A i x X) (factor_undo a x)).trans (one_mul _)

end DiskFlow
end DelayedHopf

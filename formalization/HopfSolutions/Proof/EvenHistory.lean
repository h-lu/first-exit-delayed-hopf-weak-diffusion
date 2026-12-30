module

public import HopfSolutions.Proof.EvenKernel

/-! Rescaling the Volterra histories to a fixed interval. The singular endpoint is allowed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


abbrev Span := Icc (0:ℝ) 1
abbrev Below := Ico (0:ℝ) 1
abbrev Interior := Ioo (0:ℝ) 1

def Bound (U : Spectrum) (B : ℝ) :=
  ∀ x ∈ Below, ‖U x‖ ≤ B*fWeight x

structure Input (U : Spectrum) : Prop where
  cont : ContinuousOn U Below
  growth : ∃ B ≥ 0, Bound U B

def feed (d : Bool) (w : ℂ) (i j : Side) (U : Spectrum) (x v : ℝ) :=
  mul (link d w i j x v) (U v)

def scaled (d : Bool) (w : ℂ) (i j : Side) (U : Spectrum) (x t : ℝ) :=
  mul (modK d w i j x (x*t) t) (U (x*t))

def history (d : Bool) (w : ℂ) (i j : Side) (U : Spectrum) (x : ℝ) :=
  ∫ v in (0:ℝ)..x, feed d w i j U x v

variable {d : Bool} {w : ℂ} {x t v B : ℝ} {U : Spectrum}

lemma scaled_eq (hx : x ≠ 0) (d : Bool) (w : ℂ) (i j : Side) (U : Spectrum) (t : ℝ) :
    feed d w i j U x (x*t) = scaled d w i j U x t := by
  rw [feed,link,mul_div_cancel_left₀ _ hx,scaled]

lemma scale_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ) (f g : ℝ → E) (h : x ≠ 0 → ∀ t, f (x*t) = g t) :
    (∫ v in (0:ℝ)..x, f v) = x • ∫ t, g t ∂unit := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rw [← funext (h hx),← integral_unit,intervalIntegral.smul_integral_comp_mul_left,
    mul_zero,mul_one]

lemma scale_int {E : Type*} [NormedAddCommGroup E] (x : ℝ) (f g : ℝ → E)
    (h : x ≠ 0 → ∀ t, f (x*t) = g t) (hi : Integrable g unit) :
    IntervalIntegrable f volume 0 x := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rw [← IntervalIntegrable.comp_mul_left_iff (c := x) hx,zero_div,div_self hx,funext (h hx)]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi

lemma history_eq (d : Bool) (w : ℂ) (i j : Side) (U : Spectrum) (x : ℝ) :
    history d w i j U x = x • ∫ t, scaled d w i j U x t ∂unit :=
  scale_integral x _ _ fun hx => scaled_eq hx d w i j U

lemma modK_cont {X : Type*} [TopologicalSpace X] {S : Set X} {a b c : X → ℝ}
    (d : Bool) (hw : w ∈ zone) (i j : Side)
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hc : ContinuousOn c S)
    (hs : ∀ y ∈ S, a y-b y ∈ Span) (hl : ∀ y ∈ S, c y < 1) :
    ContinuousOn (fun y => modK d w i j (a y) (b y) (c y)) S := by
  have hJ := (J_cont w).comp_continuousOn (ha.prodMk hb)
  have hk := (K_cont hw i j).comp (ha.sub hb) hs
  have hd := (Kd_cont hw i j).comp (ha.sub hb) hs
  have ht : ContinuousOn (fun y => ell w*Real.log (1-c y)) S :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.sub hc).log (fun y hy => (sub_pos.mpr (hl y hy)).ne')))
  cases d
  · exact hJ.smul hk
  exact hJ.smul (hd.add (ht.smul hk))

lemma scaled_cont (d : Bool) (hw : w ∈ zone) (i j : Side)
    (hc : ContinuousOn U Below) (hx : x ∈ Span) :
    ContinuousOn (scaled d w i j U x) Interior := by
  have ha := modK_cont (S := Interior) (a := fun _ => x) (b := fun t => x*t)
    (c := fun t => t) d hw i j continuousOn_const (by fun_prop) continuousOn_id
    (fun _ ht => sub_mem hx (prod_mem hx (Ioo_subset_Icc_self ht))) (fun _ ht => ht.2)
  exact continuous_mul.comp_continuousOn (ha.prodMk (hc.comp (by fun_prop)
    (fun _ ht => prod_lt hx ht)))

lemma scaled_time (d : Bool) (hw : w ∈ zone) (i j : Side)
    (hc : ContinuousOn U Below) (ht : t ∈ Interior) :
    ContinuousOn (fun x => scaled d w i j U x t) Span := by
  have ha := modK_cont (S := Span) (a := fun x => x) (b := fun x => x*t)
    (c := fun _ => t) d hw i j continuousOn_id (by fun_prop) continuousOn_const
    (fun _ hx => sub_mem hx (prod_mem hx (Ioo_subset_Icc_self ht))) (fun _ _ => ht.2)
  exact continuous_mul.comp_continuousOn (ha.prodMk (hc.comp (by fun_prop)
    (fun _ hx => prod_lt hx ht)))

lemma scaled_bound (d : Bool) (hw : w ∈ zone) (i j : Side)
    (hx : x ∈ Span) (ht : t ∈ Interior) (hB : 0 ≤ B) (hb : ‖U (x*t)‖ ≤ B*fWeight (x*t)) :
    ‖scaled d w i j U x t‖ ≤ 2*B*envelope t := by
  have hn := logWeight_nn t
  have h := hb.trans (mul_le_mul_of_nonneg_left
    (fWeight_le (mul_le_of_le_one_left ht.1.le hx.2) ht.2) hB)
  exact (mul_norm ..).trans ((mul_le_mul
    (modK_bound d hw i j t hx (prod_mem hx (Ioo_subset_Icc_self ht))) h
    (norm_nonneg _) (by positivity)).trans_eq (by unfold envelope; ring))

end EvenFlow
end DelayedHopf

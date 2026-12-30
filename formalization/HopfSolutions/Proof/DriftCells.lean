module

public import HopfSolutions.Proof.DriftLinear

/-! Reduction at the two fundamental indices, without assuming reflection symmetry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

open Arc

def coeff (P : Spectrum) (n : ℤ) (x : ℝ) := P x n

lemma cont_coeff (hp : ContinuousOn P (Icc 0 1)) (n : ℤ) :
    ContinuousOn (coeff P n) (Icc 0 1) :=
  (atMode n).continuous.comp_continuousOn hp

lemma mix_coeff (hp : ContinuousOn P (Icc 0 1)) (hx : x ∈ Icc (0:ℝ) 1) (n : ℤ) :
    mix P x n = Drift.mean (coeff P n) x := by
  have h : ContinuousOn (fun t : ℝ => P (t^2*x)) (Icc 0 1) :=
    hp.comp (by fun_prop) (fun _ ht => scale_unit (sq_span ht) hx)
  exact eval_int ((h.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) n

lemma mix_tail (he : Err (fun x => high (P x))) (h₀ : P 0 = 0)
    (hp : ContinuousOn P (Icc 0 1)) (hn : 3 ≤ |n|) :
    Err (fun x => mix P x n) := by
  obtain ⟨B,hB,h⟩ := he.uniform (by rw [h₀,map_zero])
  refine ⟨B,hB,?_⟩
  filter_upwards [small,h] with x hx hh
  rw [mix_coeff hp (Ioo_subset_Icc_self hx)]
  unfold Drift.mean
  refine (norm_integral_le_of_norm_le_const (C := B*pow7 x) ?_).trans_eq (by simp)
  filter_upwards [unit_mem] with t ht
  have he' := (coord (high (P (t^2*x))) n).trans
    (hh _ (scale_span (sq_span (Ioo_subset_Icc_self ht)) hx.1.le))
  rwa [high_apply,ite_eq_left hn] at he'

lemma fundamental (hp : Weak w P Q) (hx : x ∈ Ioc (0:ℝ) 1) (hn : |n| = 1) :
    average3 P P Q x n = 3*P x n := by
  have hh : Odd n := by
    rw [Int.odd_iff]
    cases le_total 0 n with
    | inl h => rw [abs_of_nonneg h] at hn; omega
    | inr h => rw [abs_of_nonpos h] at hn; omega
  have hn₀ := odd_denom hp.unit hx hh
  rw [symbol_one hn,sub_zero] at hn₀
  rw [hp.eqn x hx n hh,symbol_one hn,sub_zero]
  rw [show w*x/(3*(w*x)) = (1/3:ℂ) by generalize w*(x:ℂ) = a at *; field_simp]
  ring

def cell (P Q : Spectrum) (n : ℤ) (x : ℝ) :=
  3*coeff P n x - (4*Drift.mean (coeff P n) x + 2*Drift.mean (coeff P (-n)) x +
    2*Drift.mean (coeff Q n) x + Drift.mean (coeff Q (-n)) x)

lemma cell_err (hp : Weak w P Q) (hq : Weak b Q P) (hr : Weak w R S) (hs : Weak b S R)
    (hn : |n| = 1) : Err (cell (P-R) (Q-S) n) := by
  have ha : ContinuousOn (P-R) (Icc 0 1) := hp.cont.sub hr.cont
  have hb : ContinuousOn (Q-S) (Icc 0 1) := hq.cont.sub hs.cont
  have ht : 3 ≤ |3*n| := by rw [abs_mul,hn]; norm_num
  have hu := mix_tail (tail_err hp hq hr hs) (by rw [Pi.sub_apply,hp.zero,hr.zero,sub_self]) ha ht
  have hv := mix_tail (tail_err hq hp hs hr) (by rw [Pi.sub_apply,hq.zero,hs.zero,sub_self]) hb ht
  refine ((((variation hp hq hr hs).2.mode n).add (hu.mul 2)).add hv).congr ?_
  filter_upwards [small] with x hx
  have hx' := Ioo_subset_Icc_self hx
  have hi : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  rw [Arc.sub_apply,change3,Arc.sub_apply,fundamental hp hi hn,fundamental hr hi hn,linear,
    times_e₂,cell]
  have hn' : n = 1 ∨ n = -1 := by
    rcases le_total 0 n with h|h
    · rw [abs_of_nonneg h] at hn; omega
    rw [abs_of_nonpos h] at hn; omega
  rcases hn' with rfl|rfl
  · rw [show (1:ℤ)-2=-1 by decide,show (1:ℤ)+2=3 by decide,mul_one]
    simp only [Arc.add_apply,mix_coeff ha hx',mix_coeff hb hx',coeff,Pi.sub_apply,Arc.sub_apply]
    ring
  rw [show (-1:ℤ)-2=-3 by decide,show (-1:ℤ)+2=1 by decide,neg_neg,
    show (3:ℤ)*(-1)=-3 by decide]
  simp only [Arc.add_apply,mix_coeff ha hx',mix_coeff hb hx',coeff,Pi.sub_apply,Arc.sub_apply]
  ring

end Drift
end DelayedHopf

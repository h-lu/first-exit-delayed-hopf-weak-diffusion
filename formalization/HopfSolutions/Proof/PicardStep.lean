module

public import HopfSolutions.Proof.PicardIntegral

/-! Contraction in a time-weighted uniform norm whenever all iterates remain in the same coefficient bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour
variable {a : Data} {b e η K M D : ℝ} {w : ℤ → ℝ} {β : ℂ} {u v : Trace}

def rate (M K : ℝ) := 4*lip M K+1

lemma rate_pos (M K : ℝ) : 0 < rate M K := by unfold rate lip; positivity

structure Domain (a : Data) (η b e : ℝ) (β : ℂ) (w : ℤ → ℝ) (K M : ℝ) : Prop where
  eta : 0 < η
  apex : Apex a b
  start : -a.T ≤ e
  cubic : ‖β‖ ≤ 2
  weight : Cells.Cover w K
  positive : 0 ≤ K
  bound : 0 ≤ M

def Controlled (S : Set ℂ) (w : ℤ → ℝ) (M : ℝ) (u : Trace) :=
  Regular S u ∧ Bound S w M u

lemma Domain.step (ha : a.Valid) (h : Domain a η b e β w K M)
    (hu : Controlled (wedge a b e) w M u) (hv : Controlled (wedge a b e) w M v)
    (hd : 0 ≤ D) (hh : Near (wedge a b e) a η (rate M K) w D u v) :
    Near (wedge a b e) a η (rate M K) w (D/2) (picard a η β u) (picard a η β v) := by
  intro z hz j
  have hc := compact ha h.apex e
  have hb : ∀ z ∈ wedge a b e, conj z ∈ wedge a b e := fun _ => wedge_reflect
  have hw := h.weight
  have hk := rate_pos M K
  have hp := eps_pos h.eta
  have ht := hw.pos j
  have hl : 0 ≤ lip M K := by unfold lip; positivity
  have hg : ∀ y ∈ wedge a b e, ‖Cells.forcing β u j y-Cells.forcing β v j y‖ ≤
      lip M K * D * w j * timeWeight a η (rate M K) y := by
    intro y hy
    have h₁ := hh _ (hb y hy)
    simp only [timeWeight,Complex.conj_re] at h₁
    exact (forcing_diff hw h.positive h.bound
      (mul_nonneg hd (timeWeight_pos a η (rate M K) y).le) hu.2 hv.2 hy
      (hb _ hy) h.cubic (hh _ hy) h₁ j).trans_eq (by ring)
  have hi := J_diff ha h.apex h.start (hu.1.reaction hc hb hw hu.2 h.bound β j)
    (hv.1.reaction hc hb hw hv.2 h.bound β j) h.eta hk (by positivity) hg hz j
  rw [picard,picard,add_sub_add_left_eq_sub,response,response,← sub_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  apply hi.trans
  have hj : 4*lip M K ≤ rate M K := le_add_of_nonneg_right zero_le_one
  have hh' := timeWeight_pos a η (rate M K) z
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hj hd]

lemma Domain.close (ha : a.Valid) (h : Domain a η b e β w K M)
    (hu : Bound (wedge a b e) w M u) (hv : Bound (wedge a b e) w M v) :
    Near (wedge a b e) a η (rate M K) w (2*M) u v := by
  intro z hz j
  have hp := h.weight.pos j
  have hh := (time_range ha h.apex h.eta (rate_pos M K) hz).1
  apply (norm_sub_le ..).trans
  refine (add_le_add (hu z hz j) (hv z hz j)).trans ?_
  rw [← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (mul_nonneg zero_le_two h.bound) hh) hp.le

end Iteration
end DelayedHopf

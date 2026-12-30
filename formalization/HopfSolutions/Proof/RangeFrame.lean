module

public import HopfSolutions.Proof.RangeCompare

/-! Dependence of the iteration budgets on a prescribed finite phase size. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late.Wide

open Contour Cells DiskFlow

structure Params where
  P : ℝ
  hP : 0 < P
  r : ℝ
  C : ℝ
  D : ℝ
  c : ℝ
  H : ℝ
  L : ℝ
  hr : 0 < r
  hC : 0 < C
  hD : 0 < D
  hc : 0 < c
  hL : 0 < L

namespace Params
variable (p : Params) (a : Data) (B : ℝ)

def b (η : ℝ) := width a η p.r p.c

def main := size a B p.r p.C p.D
def cubic := thirdCost (budget a) (ceiling a B) (p.main a B)
def entry := (1+p.P)*Iteration.error a p.L*(1+maxSize a B p.H)
def coupled := p.entry a B*(1+embed (2*p.r)) + patchCost p.r p.C
def gain (a : Data) (B : ℝ) := profile a B * (profile a B * duration a B)
def remCost :=
  2*(1+p.P)*(p.cubic a B*(1+embed (2*p.r)) + 5*carrierCost p.r p.C*gain a B) +
    p.c*patchCost p.r p.C*gain a B

def R := max 1 (max (p.entry a B + 4*(1+p.P)*p.cubic a B/damping a)
    (max (2*Real.exp 1*p.coupled a B) (2*Real.exp 1*p.remCost a B/rate a)))

lemma main_pos : 0 < p.main a B := size_pos a B p.r p.C p.hD
lemma cubic_pos : 0 < p.cubic a B :=
  thirdCost_pos (budget_pos a) (zero_lt_one.trans_le (ceiling_one a B)) (p.main_pos a B)
lemma entry_pos : 0 < p.entry a B :=
  mul_pos (mul_pos (add_pos zero_lt_one p.hP) (Iteration.error_pos a p.hL)) (add_pos zero_lt_one (Real.exp_pos _))
lemma coupled_pos : 0 < p.coupled a B :=
  add_pos (mul_pos (p.entry_pos a B) (add_pos zero_lt_one (embed_pos (mul_pos zero_lt_two p.hr))))
    (patchCost_pos p.hr p.hC)
lemma R_one : 1 ≤ p.R a B := le_max_left ..
lemma R_pos : 0 < p.R a B := zero_lt_one.trans_le (p.R_one a B)
lemma room : p.entry a B + 4*(1+p.P)*p.cubic a B/damping a ≤ p.R a B :=
  (le_max_left ..).trans (le_max_right ..)
lemma first : 2*Real.exp 1*p.coupled a B ≤ p.R a B :=
  (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
lemma last : 2*Real.exp 1*p.remCost a B/rate a ≤ p.R a B :=
  (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
lemma rem_pos (ha : a.Valid) (hB : 0 < B) : 0 < p.remCost a B := by
  have := p.cubic_pos a B
  have := patchCost_pos p.hr p.hC
  have := carrierCost_pos p.hr p.hC
  have := p.hc
  have := p.hP
  have := embed_pos (mul_pos zero_lt_two p.hr)
  have := duration_pos ha hB
  have := profile_pos a B
  unfold remCost gain
  positivity
end Params

structure Frame (a : Data) (η B e χ h : ℝ) (p : Params) (U : Pair) : Prop where
  phase : |χ| ≤ p.P
  ha : a.Valid
  base : 0 < B
  carriers : CarrierData a η χ h p.r p.C U
  linear : LinearData a η B p.r p.D
  past : Iteration.Early a η (slow a η B) (Iteration.gate a η) p.L
  price : (1+p.P)*Iteration.error a p.L*η ≤ 1
  seed : (patchCost p.r p.C*minSize a B p.H)*η ≤ 1
  roof : Opening a η (slow a η B)
  tangent : |slow a η B-a.p-a.B*η| ≤ p.H*η^2
  positive : 0 ≤ Iteration.gate a η
  first : cut a η ≤ e
  last : e < tStar a η-h
  cap : e ≤ B
  norm : ∀ t ∈ region a η B e, η*‖t‖ ≤ 1
  shrink : Narrows a η B p.r p.c
  strong : Late.strong a η p.r
  large : η*largest a B (p.R a B) ≤ 1
  detune : normal a η
  high : slow a η B-a.p ≤ a.p/4
  slope : ∀ j : ℤ, |index a η j| = 1 → ∀ t : ℂ, η*‖t‖ ≤ 1 →
    ‖generator a η j t-a.lam‖ ≤ p.c*η*(1+depth a η j)

variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}

lemma frames {P : ℝ} (hP : 0 < P) (ha : a.Valid) (hB : 0 < B) (hh : 0 < h) :
    ∃ p : Params, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ P → ∀ e, cut a η ≤ e →
      e < tStar a η-h → e ≤ B → Frame a η B e χ h p (wave a η χ) := by
  obtain ⟨v,C,hv,hC,hw⟩ := carrier_data (H := P) ha hh
  obtain ⟨r,D,hr,hr',hD,hl⟩ := linear_data ha hB hv
  obtain ⟨c,hc,hg⟩ := carrier_slope ha
  obtain ⟨H,_,hs⟩ := slow_gap ha B
  obtain ⟨L,hL,hu⟩ := Iteration.early ha hB
  let p : Params := ⟨P,hP,r,C,D,c,H,L,hr,hC,hD,hc,hL⟩
  refine ⟨p,?_⟩
  filter_upwards [hw,hl,hg,hs,hu,opening ha B,late_size ha hB,
    small_const (patchCost r C*minSize a B H),
    (Iteration.gate_limit a).eventually (le_mem_nhds ha.p_pos),narrows ha hr hc B,
    eventually_strong ha hr,control_small a B (p.R a B),normal_range ha,above ha B,small_const ((1+P)*Iteration.error a L)]
    with η hw hl hg hs hu ho ht hi hx hn hb hq hd hp hprice χ hχ e he h₁ h₂
  exact ⟨hχ,ha,hB,(hw χ hχ).shrink hr hr',hl,hu.1,hprice,hi,ho,hs,hx,he,h₁,h₂,ht e,hn,hb,hq,hd,hp,hg⟩

end Late.Wide
end DelayedHopf

module

public import HopfSolutions.Proof.MovingTurn

/-! Time differentiation and the exact infinite coefficient equations after changing the center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Moving

open Mobile Taylor Metric Passage Atlas Branch Carrier DelayedHopf.Field
variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s r R x y ε δ κ ρ σ J L : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g T : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {W₀ : Waves} {W : Space → Factors} {V : Quad} {F₀ : Frame}
variable {U : ℝ → Quad} {P Q E : Packet}
open Mobile.Bend
variable {D : ℝ}
def field (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) := seriesOf (profile a η χ W V X z p t)

def velocity (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) := seriesOf (slope a η χ W V X z p t)

def residual (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) := seriesOf (remainder a η χ W V X z p t)

namespace View
variable (q : View a η χ W V X z p t R J σ s r K)
include q

lemma physical_field (hx : |x| < R/2) :
    Moving.field a η χ W V X x p t =
      coefficients a η χ W V (X+(x:Space)) p (t+clock a η X x) := by
  funext i j d
  have he : (fun y => profile a η χ W V X x p t y i j) =ᶠ[𝓝 (0:ℝ)]
      fun y : ℝ => model a η χ W V (X+(x:Space)+(y:Space)) (t+clock a η X x) p i j := by
    filter_upwards [ball_mem_nhds (0:ℝ) q.bend.width] with y hy
    rw [(q.physical (y := y) (by simpa using (mem_ball_zero_iff.mp hy).le) hx).1]
  rw [Moving.field,coefficients,seriesOf,coef,coef,he.iteratedDeriv_eq]

lemma system (i j) :
    let b := Moving.field a η χ W V X z p t
    Moving.velocity a η χ W V X z p t i j =
      Fp a χ b i j + (η:ℂ) • Gp a χ b i j + Moving.residual a η χ W V X z p t i j := by
  let u := profile a η χ W V X z p t
  let l := slope a η χ W V X z p t
  let e := remainder a η χ W V X z p t
  have h₀ := q.bend.width
  have hu (i j) : AnalyticAt ℝ (fun x => u x i j) 0 := (q.values i j).an h₀
  have hd := q.speeds_an (y := 0) (by simpa) i j
  have hf := F_analytic hu a χ i j
  have hg := G_analytic hu a χ i j
  have he : (fun y => e y i j) =ᶠ[𝓝 (0:ℝ)]
      fun y => l y i j - F a χ (u y) i j - η*G a χ (u y) i j := by
    filter_upwards [ball_mem_nhds (0:ℝ) h₀] with y hy
    exact q.formula (by simpa using (mem_ball_zero_iff.mp hy).le) i j
  have hh : seriesOf e i j = seriesOf l i j - Fp a χ (seriesOf u) i j -
      (η:ℂ) • Gp a χ (seriesOf u) i j := by
    have he' : seriesOf e i j =
        coef (fun y => l y i j - F a χ (u y) i j - η*G a χ (u y) i j) := by
      funext d
      rw [seriesOf,coef,coef,he.iteratedDeriv_eq]
    rw [he',coef_sub (hd.fun_sub hf) (analyticAt_const.fun_mul hg),coef_sub hd hf,coef_scale,
      coef_F hu,coef_G hu]
    rfl
  change seriesOf l i j = Fp a χ (seriesOf u) i j + (η:ℂ) • Gp a χ (seriesOf u) i j + seriesOf e i j
  rw [hh]
  abel

lemma rate_at (hy : |y| ≤ s) (i j) :
    HasDerivAt (fun w => profile a η χ W V X z p w y i j)
      (slope a η χ W V X z p t y i j) t := by
  let T := clock a η X
  let b := basic a η χ W V X p i j
  let l := rate a η χ W V X p i j
  have hy' : ‖(y:ℂ)‖ ≤ s := by simpa
  have ht := q.bend.inside t q.inside hy'
  obtain ⟨D,hh⟩ := q.speeds i j
  have hv := ext_deriv (u := travel T b) (v := travel T l)
    (K := K/Real.sqrt r) (C := D) (t := t+ext T z-ext T (z+y)) q.pos
    (by
      filter_upwards [isOpen_ball.mem_nhds ht] with w hw
      exact ⟨(q.field i j).disk w hw,hh.disk w hw,fun _ hx =>
        q.deriv hw (hx.trans (half_le_self q.pos.le)) i j⟩)
    (q.bend.small q.inside hy')
  have hd := hv.comp t (((hasDerivAt_id' t).add_const (ext T z)).sub_const (ext T (z+y)))
  rw [mul_one] at hd
  exact hd

end View

end Moving
end DelayedHopf

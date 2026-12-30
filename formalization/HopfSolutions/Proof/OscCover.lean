module

public import HopfSolutions.Proof.OscProduct
public import HopfSolutions.Proof.SweepAxis
public import HopfSolutions.Proof.TimeExtend

/-! Identifying the analytic centre family with a zero disk of the frozen cover. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

variable {Δ : ZeroDisk} {Λ : Cover} {f₀ : ℂ → ℂ}

structure Atlas (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (d : ℕ) (r K : ℝ) (Λ : Cover) : Prop where
  pos : 0 < K
  disks : ∀ i, r ≤ (Λ.disk i).R ∧ FactorDisk a b η χ u d K (Λ.disk i)
  cover : ∀ x ∈ Icc 0 (2*π), (x:Space) ∈ sublevel a η b.g₀ →
    ∃ i, |x-(Λ.disk i).x| < (Λ.disk i).R

def Named (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) :=
  ∀ X ∈ sublevel a η (3*b.g₀/2), Fast.Specified a b η χ u X b.ball

lemma named (hp : Prepared a b χ₀) : Uniform a χ₀ (Named a b) := by
  filter_upwards [hp.2 b.ball le_rfl] with η h χ hc u hu
  exact (h _ hc _ hu).2.2

lemma atlas {Λ₀ : Covers} (ho : OrderWith a b χ₀ d Λ₀) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
      Atlas a b η χ u d r K (Λ₀ η χ u) := by
  obtain ⟨_,r,K,_,_,hr,hk,h⟩ := ho
  refine ⟨r,K,hr,hk,?_⟩
  filter_upwards [h] with η hη χ hc u hu
  exact ⟨hk,(hη _ hc _ hu).2.2.1,(hη _ hc _ hu).2.2.2.1⟩

lemma shifted_mem (hx : |x-Δ.x| < Δ.R) (hr : R ≤ Δ.R) (hw : ‖w‖ ≤ R) :
    (x:ℂ)+w ∈ ball (Δ.x:ℂ) (2*Δ.R) := by
  rw [mem_ball]
  have ht := dist_triangle ((x:ℂ)+w) (x:ℂ) (Δ.x:ℂ)
  rw [show dist ((x:ℂ)+w) x = ‖w‖ by rw [dist_eq_norm,add_sub_cancel_left],Clock.dist_real] at ht
  linarith

open Sweep
variable {A₀ : Waves} {W₀ : Space → Factors} {v : Quad} {u₀ : Trajectory}
variable {h₀ g₀ : ℝ} {d₀ : Settings a χ₀ h₀ g₀}
variable (e : Family d₀ b η χ B X u₀ A₀ W₀ v)
local notation "F₀" => (frame a b η χ X)
local notation "T₀" => (triangle a (Frame.left F₀) (Frame.right F₀))
local notation "S₀" => (ball (0:ℂ) d₀.s)
local notation "m₀" => (bigDegree b η)
local notation "r₀" => (b.Rstar*η)
variable {V₀ : Variations}
include e

local notation "D₀" => (smallDegree η)
local notation "z₀" => ((Fast.tip a b η χ X:ℝ):ℂ)
local notation "U₀" => (fun w => e.U w z₀)
local notation "P₀" => (fun w => Fast.projection a b η χ X (e.U w))
local notation "c₀" => (deriv (delta a η X) ξ)
local notation "s₀" => (Initial.sectionTime a η (z₀+delta a η X ξ))

open Fast
local notation "Φ₀" => (fun w => fastSolution a b η χ X w (e.U w))
local notation "A₁" => (b.ball/2*Real.sqrt η)
local notation "C₁" => (Fast.rateCost a D*Real.sqrt η)
local notation "M₁" => (Fast.cubicCost χ₀)
local notation "H₁" => (η^2*Fast.forcingCost a)
local notation "r₁" => (Fast.width η)
local notation "T₁" => (Fast.terminal η)
local notation "G₁" => (model a η χ X z₀ ξ)
local notation "J₁" => (jump P₀ Φ₀)
local notation "K₁" => (4/d₀.s)

local notation "Q₁" => (scaled η P₀ Φ₀)
local notation "E₁" => (remainderCost a b B M₁ K₁ η)
local notation "L₁" => (5*lip a M₁)
local notation "Z₁" => (Sweep.projectCost d₀ b + Sweep.mixCost d₀ b D)

lemma real_value (q : Shift.Range d₀ b D B η) (hn : Named a b η χ u₀)
    (hx : |x| < d₀.s) (hy : X+(x:Space) ∈ sublevel a η (3*b.g₀/2)) :
    e.mixedValue x = (signal a b η χ u₀ (X+(x:Space))).1 :=
  congrArg Prod.fst ((hn _ hy).2 _ (e.produces q.scale hx))

lemma coincidence (q : Shift.Range d₀ b D B η) (hn : Named a b η χ u₀)
    (hx : (x:Space) = X) (hc : |x-Δ.x| < Δ.R) (hr : R ≤ Δ.R) (hp : 0 < R)
    (hs : R < d₀.s) (ha : AnalyticOnNhd ℂ f₀ (ball (Δ.x:ℂ) (2*Δ.R)))
    (hf : ∀ y : ℝ, |y-Δ.x| < 2*Δ.R →
      (y:Space) ∈ sublevel a η (3*b.g₀/2) ∧ f₀ y = (signal a b η χ u₀ y).1) :
    EqOn e.mixedValue (fun z => f₀ (x+z)) (closedBall (0:ℂ) R) := by
  have h₁ : AnalyticOnNhd ℂ e.mixedValue (closedBall (0:ℂ) R) :=
    (e.mixed_hol q.scale).mono (closedBall_subset_ball hs)
  have h₂ : AnalyticOnNhd ℂ (fun z : ℂ => f₀ (x+z)) (closedBall (0:ℂ) R) :=
    fun _ hw => (ha _ (shifted_mem hc hr (mem_closedBall_zero_iff.mp hw))).comp
      (f := fun z : ℂ => x+z) (analyticAt_const.add analyticAt_id)
  apply Theta.real_germ h₁ h₂ (convex_closedBall _ _).isPreconnected
    (x := 0) (by simpa using hp.le)
  filter_upwards [ball_mem_nhds (0:ℝ) hp] with y hy
  rw [mem_ball_zero_iff,Real.norm_eq_abs] at hy
  have hu := hf (x+y) (by
    have ht := abs_sub_le (x+y) x Δ.x
    rw [add_sub_cancel_left] at ht
    linarith)
  rw [AddCircle.coe_add,hx] at hu
  rw [← Complex.ofReal_add,hu.2]
  exact real_value e q hn (hy.trans hs) hu.1


lemma product_on (q : Shift.Range d₀ b D B η) (hn : Named a b η χ u₀)
    (ht : Atlas a b η χ u₀ d r K Λ) (hr : R ≤ r) (hp : 0 < R) (hs : R < d₀.s) :
    ∃ (x : ℝ) (j : Fin Λ.m), (x:Space) = X ∧ ProductOn e.mixedValue (Λ.disk j) d x R K := by
  let y := AddCircle.equivIco (2*π) 0 X
  have hy : (y.val:Space) = X := AddCircle.coe_equivIco
  have hm : y.val ∈ Icc 0 (2*π) := ⟨y.property.1,by simpa using y.property.2.le⟩
  obtain ⟨j,hj⟩ := ht.cover _ hm (by rw [hy]; exact e.near)
  obtain ⟨hw,hd,_,f,G,hf,_,hg,hu⟩ := ht.disks j
  have h₁ := coincidence e q hn hy hj (hr.trans hw) hp hs hf hg
  have h₂ (z : ℂ) (hz : ‖z‖ ≤ R) :
      K⁻¹*product (Λ.disk j) y.val z ≤ ‖e.mixedValue z‖ ∧
      ‖e.mixedValue z‖ ≤ K*product (Λ.disk j) y.val z := by
    obtain ⟨he,hne,hb⟩ := hu _ (shifted_mem hj (hr.trans hw) hz)
    obtain ⟨ha,hc⟩ := Factor.unit_bounds ht.pos hne hb
    simp only [h₁ (mem_closedBall_zero_iff.mpr hz),he,norm_mul]
    exact ⟨mul_le_mul_of_nonneg_right ha (norm_nonneg _),mul_le_mul_of_nonneg_right hc (norm_nonneg _)⟩
  exact ⟨y.val,j,hy,hd,ht.pos,fun z hz => (h₂ z hz).1,fun z hz => (h₂ z hz).2⟩

end Oscillation
end DelayedHopf

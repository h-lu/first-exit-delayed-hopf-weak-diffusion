module

public import HopfSolutions.Proof.FactorQuotient

/-! Uniform extensions about real centers and converging subsequences on fixed disks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

def readout (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (y : ℝ) :=
  (signal a b η χ u y).1

structure Window (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (x R K : ℝ) (f : ℂ → ℂ) : Prop where
  bound : Bound f x R K
  axis : ∀ y : ℝ, |y-x| < R → (y:Space) ∈ sublevel a η (3*b.g₀/2) ∧
    f y = readout a b η χ u y

def Extensions (a : Data) (b : Setup) (χ₀ R K : ℝ) :=
  Uniform a χ₀ fun η χ u => ∀ x : ℝ, (x:Space) ∈ sublevel a η b.g₀ →
    ∃ f, Window a b η χ u x R K f

lemma Window.move (h : Window a b η χ u₀ y R K f) (hr : r + |x-y| ≤ R) :
    Window a b η χ u₀ x r K f := by
  refine ⟨h.bound.sub (by simpa [dist_eq_norm,← Complex.ofReal_sub] using hr),fun z hz => h.axis _ ?_⟩
  linarith [abs_sub_le z x y]

lemma Window.deriv (h : Window a b η χ u₀ x R K f) (hy : |y-x| < R) (n : ℕ) :
    iteratedDeriv n f y = iteratedDeriv n (readout a b η χ u₀) y := by
  induction n generalizing y with
  | zero => simp only [iteratedDeriv_zero]; exact (h.axis _ hy).2
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have he : ∀ᶠ v : ℝ in 𝓝 y, |v-x| < R :=
      (continuousAt_id.sub continuousAt_const).abs.eventually (gt_mem_nhds hy)
    have hm : (y:ℂ) ∈ closedBall (x:ℂ) R := by simpa [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub] using hy.le
    have hd := (Geometry.iter_analytic (h.bound.an _ hm) n).differentiableAt.hasDerivAt
    exact (hd.comp_ofReal.congr_of_eventuallyEq
      (f₁ := iteratedDeriv n (readout a b η χ u₀)) (he.mono fun v hv => (ih hv).symm)).deriv.symm

structure Sequence (a : Data) (b : Setup) (e p : ℕ → ℝ) (U : ℕ → Trajectory)
    (Y : ℕ → ℝ) : Prop where
  eta : Tendsto e atTop (𝓝[>] 0)
  phase : Tendsto p atTop (𝓝 0)
  mild : ∀ᶠ k in atTop, Mild a (e k) (-beta (p k)) (U k)
  sub : ∀ᶠ k in atTop, (Y k : Space) ∈ sublevel a (e k) b.g₀

variable {Y : ℕ → ℝ}

lemma Sequence.comp (h : Sequence a b e p U Y) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Sequence a b (e ∘ φ) (p ∘ φ) (U ∘ φ) (Y ∘ φ) :=
  ⟨h.eta.comp hφ,h.phase.comp hφ,hφ.eventually h.mild,hφ.eventually h.sub⟩

lemma Sequence.windows (h : Sequence a b e p U Y)
    (hc : 0 < χ₀) (hr : 0 < R) (hw : Extensions a b χ₀ R K)
    (hy : Tendsto Y atTop (𝓝 x)) :
    ∃ F : ℕ → ℂ → ℂ, ∀ᶠ k in atTop, Window a b (e k) (p k) (U k) x (R/2) K (F k) := by
  refine ⟨fun k => Classical.epsilon (Window a b (e k) (p k) (U k) (Y k) R K),?_⟩
  have hp : Tendsto (fun k => |p k|) atTop (𝓝 0) := by simpa using h.phase.abs
  filter_upwards [h.eta.eventually hw,h.mild,h.sub,hp.eventually_le_const hc,
    hy.eventually (ball_mem_nhds x (half_pos hr))] with k hu hm hs hh hz
  refine (Classical.epsilon_spec (hu _ hh _ hm _ hs)).move ?_
  rw [abs_sub_comm]
  rw [Real.dist_eq] at hz
  linarith


structure Converges (a : Data) (b : Setup) (e p : ℕ → ℝ) (U : ℕ → Trajectory)
    (x R K : ℝ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  pos : 0 < R
  window : ∀ᶠ k in atTop, Window a b (e k) (p k) (U k) x R K (F k)
  uniform : TendstoUniformlyOn F f atTop (closedBall (x:ℂ) R)

lemma Sequence.compact (h : Sequence a b e p U Y)
    (hc : 0 < χ₀) (hr : 0 < R) (hK : 0 < K) (hw : Extensions a b χ₀ R K)
    (hy : Tendsto Y atTop (𝓝 x)) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ), StrictMono φ ∧
      Converges a b (e ∘ φ) (p ∘ φ) (U ∘ φ) x (R/4) K F f := by
  obtain ⟨F,hF⟩ := h.windows hc hr hw hy
  obtain ⟨φ,f,hφ,hf⟩ := compact_disk (r := R/4) (s := R/4) hK (by positivity)
    (by linarith : R/4+R/4 ≤ R/2) (hF.mono fun _ hk => hk.bound)
  refine ⟨φ,F ∘ φ,f,hφ,by positivity,?_,hf⟩
  filter_upwards [hφ.tendsto_atTop.eventually hF] with k hk
  exact hk.move (by rw [sub_self,abs_zero]; linarith)

end Factor
end DelayedHopf

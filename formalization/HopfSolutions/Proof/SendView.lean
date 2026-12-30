module

public import HopfSolutions.Proof.SendPhase

/-! Moving coordinates and uniform inclusion up to the vertical boundary of the enlarged domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

def half (b : Setup) : Set ℂ := {z | b.Kstar ≤ z.re}

def cap (b : Setup) (R : ℝ) : Set ℂ := half b ∩ Metric.closedBall 0 R

lemma mem_cap : z ∈ cap b R ↔ z ∈ half b ∧ ‖z‖ ≤ R := by
  simp [cap]

lemma cap_compact (b : Setup) (R : ℝ) : IsCompact (cap b R) :=
  (isCompact_closedBall (0:ℂ) R).inter_left (isClosed_le continuous_const Complex.continuous_re)

lemma cap_convex (b : Setup) (R : ℝ) : Convex ℝ (cap b R) :=
  (convex_halfSpace_ge (Complex.reLm.isLinear) b.Kstar).inter (convex_closedBall ..)

def moving (a : Data) (b : Setup) (o : Sample) := frame a b o.η o.χ o.X

def contains (a : Data) (b : Setup) (o : Sample) (z : ℂ) :=
  o.time a z ∈ triangle a (moving a b o).left (moving a b o).right

def center (a : Data) (o : Sample) := shifted a o.η o.χ (tx a o.η o.X)

lemma center_eq (h : o.Valid a b) : (moving a b o).center = some (center a o) := by
  rw [moving,frame,ite_eq_left h.2.1]
  rfl

lemma gap_eq (a : Data) (o : Sample) (z : ℂ) :
    gapUp a (center a o) (o.time a z) = (o.η:ℂ)*z/a.Λ := by
  simp only [gapUp,center,Sample.time,sub_sub_cancel]

lemma gap_rescale (a : Data) (o : Sample) (z : ℂ) :
    a.Λ * gapUp a (center a o) (o.time a z) = (o.η:ℂ)*z := by
  rw [gap_eq,mul_div_cancel₀ _ Data.Valid.Λ_ne]

lemma cap_inside (h : o.Valid a b) (hs : Shape a b o.η D (moving a b o))
    (hz : z ∈ half b) (hw : ‖(o.η:ℂ)*z/a.Λ‖ ≤ min b.h₀ a.Y) :
    contains a b o z := by
  have hp := hs.valid.p_pos
  have he := hs.center _ (center_eq h)
  have h₁ := (Complex.re_le_norm _).trans (hw.trans (min_le_left ..))
  have h₂ := (Complex.im_le_norm _).trans (hw.trans (min_le_right ..))
  rw [← gap_eq,upper_re] at h₁
  rw [← gap_eq,upper_im] at h₂
  have hh : b.Kstar*o.η ≤ (a.Λ*gapUp a (center a o) (o.time a z)).re := by
    rw [gap_rescale,Complex.re_ofReal_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hz h.1.le
  rw [Passage.projected,upper_im,upper_re,he,pole,mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hh
  have hd : |(o.time a z).im| ≤ a.p*((moving a b o).right-(o.time a z).re) := by
    rw [abs_of_nonneg (by linarith only [h₂]),mul_sub]
    linarith only [hh]
  exact ⟨by linarith only [hs.lower,he,h₁],sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans hd) hp),hd⟩

structure Family (a : Data) (b : Setup) (ω : ι → Sample) (l : Filter ι) : Prop where
  eta : Tendsto (fun j => (ω j).η) l (𝓝[>] (0:ℝ))
  phase : Tendsto (fun j => (ω j).χ) l (𝓝 0)
  ok : ∀ᶠ j in l, (ω j).Valid a b

namespace Family
variable (h : Family a b ω l)
include h

lemma comp {ι' : Type*} {l' : Filter ι'} {g : ι' → ι} (hg : Tendsto g l' l) :
    Family a b (ω ∘ g) l' := ⟨h.eta.comp hg,h.phase.comp hg,hg.eventually h.ok⟩

lemma limit : Tendsto (fun j => (ω j).η) l (𝓝 0) := tendsto_nhdsWithin_iff.mp h.eta |>.1

lemma analysis (fit : d₀.Fits B b) (hb : 0 < B) :
    ∀ᶠ j in l, Nonempty (Analysis d₀ b B (ω j).η (ω j).χ (ω j).X (ω j).u) := by
  have hp := d₀.levels.phase
  have hc : Tendsto (fun j => |(ω j).χ|) l (𝓝 0) := by simpa using h.phase.abs
  filter_upwards [h.eta.eventually (uniform_analysis fit hb), h.ok,hc.eventually (ge_mem_nhds hp)]
    with j hu hj hh
  exact hu _ hh _ hj.2.2.1 _
end Family


lemma Family.inside (h : Family a b ω l) (fit : d₀.Fits B b) (hb : 0 < B) (R : ℝ) :
    ∀ᶠ j in l, ∀ z ∈ cap b R, contains a b (ω j) z := by
  have ht : Tendsto (fun j => (ω j).η*R/‖a.Λ‖) l (𝓝 0) := by
    simpa using (h.limit.mul_const R).div_const ‖a.Λ‖
  have hh : 0 < b.h₀ := by rw [fit.h]; exact d₀.margins.left
  filter_upwards [h.analysis fit hb,h.ok,
    ht.eventually (ge_mem_nhds (lt_min hh d₀.margins.valid.Y_pos))] with j hj hv hr z hz
  obtain ⟨e⟩ := hj
  apply cap_inside hv e.run.shape hz.1
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.1.le]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mem_cap.mp hz).2 hv.1.le) (norm_nonneg _)).trans hr

lemma Family.at_point (h : Family a b ω l) (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) : ∀ᶠ j in l, contains a b (ω j) z :=
  (h.inside fit hb ‖z‖).mono fun _ he => he z (mem_cap.mpr ⟨hz,le_rfl⟩)

end Emission
end DelayedHopf

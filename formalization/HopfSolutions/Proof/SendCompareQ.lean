module

public import HopfSolutions.Proof.SendBack

/-! Exact comparison on the sampling line with constants independent of the height. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

open ZeroMode.Scalar ReturnMap

def tripCost (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) :=
  travel a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H

lemma sample_vertex (e : Analysis d₀ b B o.η o.χ o.X o.u) :
    (vertex a b o : ℂ) ∈ (e.run.scene e.run.extended).region := by
  have ht := e.run.shape
  have hl := ht.lower
  have hp := ht.valid.p_pos
  have hw := (lt_min_iff.mp ht.small).2
  have hh := ht.margins.left
  unfold pole at hl
  have hv : 0 < (a.Y - b.Kstar*o.η)/a.p := div_pos (by linarith [ht.valid.Y_pos]) hp
  have hq : (moving a b o).left ≤ (moving a b o).right := by
    unfold moving; linarith only [hl,hh,hv]
  exact ⟨axis ht.valid (right_mem_Icc.mpr hq),le_rfl⟩

lemma sample_splice (h : Point d₀ b B o z) (hz : z.re = b.Kstar)
    (hi : 0 ≤ z.im) (hd : dist₀ a o z ≤ d₀.ρ) :
    Link (tripCost d₀ b) (o.η*scale3 (dist₀ a o z))
      (amplitude a o (o.time a z) * power (dist₀ a o z))
      (amplitude a o (vertex a b o)) := by
  obtain ⟨e⟩ := h.run
  have ha := e.run.shape.valid
  have hg : ‖gapUp a (center a o) (o.time a z)‖ = dist₀ a o z := gap_size h.valid _
  have hv := (Complex.re_le_norm _).trans (hg.trans_le hd)
  have hw := (Complex.im_le_norm _).trans (hg.trans_le hd)
  rw [upper_re] at hv
  rw [upper_im] at hw
  have hvx := sample_vertex (o := o) e
  have hh : Anchor (e.run.scene e.run.extended) (center a o) (o.time a z) := by
    refine ⟨hvx,center_eq h.valid,hit_edge h.valid ha hz,by linarith,by linarith,?_⟩
    change 0 ≤ (a.Λ*gapUp a (center a o) (o.time a z)).im
    rw [gap_rescale,Complex.im_ofReal_mul]
    exact mul_nonneg h.valid.1.le hi
  have he := splice (e.run.ready e.run.extended) hh
  have hf : (moving a b o).dist a (o.time a z) = dist₀ a o z :=
    (Atlas.upper_dist ha d₀.cutoff (center_eq h.valid)
      (hg.trans_le (hd.trans (d₀.cutoff.le ha)))).trans hg
  rw [← hf,← sample_raw h.valid e h.inside,← sample_raw h.valid e hvx.1]
  exact he

end Emission
end DelayedHopf

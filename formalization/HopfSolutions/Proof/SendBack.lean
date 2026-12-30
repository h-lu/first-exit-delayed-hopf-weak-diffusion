module

public import HopfSolutions.Proof.SendTranslateUnique
public import HopfSolutions.Proof.ReturnSplice

/-! Evaluation of the vertex comparison for an actual sample, with the original forcing. -/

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

def vertex (a : Data) (b : Setup) (o : Sample) := (moving a b o).right
def amplitude (a : Data) (o : Sample) (t : ℂ) :=
  ‖o.U t .direct 0 0 / (o.η:ℂ)^2 + forcing a o.X/a.Λ‖

lemma vertex_eq (h : o.Valid a b) :
    vertex a b o = xf a b o.η o.χ (tx a o.η o.X) := by
  rw [vertex,moving,frame,ite_eq_left h.2.1]

lemma vertex_Q (h : o.Valid a b) :
    amplitude a o (vertex a b o) / power o.η = ‖o.Q a b‖ := by
  rw [vertex_eq h,amplitude,Sample.Q,norm_div,Complex.norm_real]
  exact congrArg (fun x : ℝ => amplitude a o (xf a b o.η o.χ (tx a o.η o.X))/x)
    (Real.norm_of_nonneg (power_pos h.1).le).symm

lemma amplitude_eq (h : o.Valid a b) (z : ℂ) :
    amplitude a o (o.time a z) = ‖offset a o z .direct‖ * unit a false .direct := by
  have hm := h.2.2.2.2
  have hn : ‖normalizer a o.r .direct‖ = unit a false .direct := by
    simpa [rotate,factor] using (rotate_abs hm.1 hm.2.1 a false .direct 0)
  rw [offset,piece_zero,witness,div_mul_eq_div_div,← sub_div,neg_div,sub_neg_eq_add,
    norm_div,hn,div_mul_cancel₀ _ (unit_pos ..).ne']
  rfl

lemma sample_raw (h : o.Valid a b) (e : Analysis d₀ b B o.η o.χ o.X o.u)
    (ht : t ∈ triangle a (moving a b o).left (moving a b o).right) :
    raw0 (e.run.scene e.run.extended) t = amplitude a o t := by
  change ‖(bottom o.η (e.U t) .direct - forced a o.X .direct) 0‖ = _
  rw [Pi.sub_apply,forced,source_real,sub_neg_eq_add,bottom,amplitude,
    e.agrees h.2.1 h.2.2.2.1 ht]
  rfl

lemma hit_edge (h : o.Valid a b) (ha : a.Valid) (hz : z.re = b.Kstar) :
    (o.time a z).im = a.p*((moving a b o).right-(o.time a z).re) := by
  have he := congrArg Complex.re (gap_rescale a o z)
  rw [Passage.projected,upper_im,upper_re,Complex.re_ofReal_mul,hz] at he
  change _ = a.p*(vertex a b o-_)
  rw [vertex_eq h,xf,← show center a o = shifted a o.η o.χ (tx a o.η o.X) from rfl]
  rw [mul_sub,mul_add,mul_div_cancel₀ _ ha.p_pos.ne']
  linarith

end Emission
end DelayedHopf

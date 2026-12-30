module

public import HopfSolutions.Proof.MovingCentral

/-! Complex characters on the residual frequencies of the balanced cells. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
def phase (z : ℂ) (l : ℤ) := Complex.exp (l*z*Complex.I)

lemma phase_real (x : ℝ) (l : ℤ) : phase x l = fourier l (x:Space) := by
  simp only [phase,Band.wave_real,Complex.ofReal_mul,Complex.ofReal_intCast]

lemma phase_add (z : ℂ) (i j : ℤ) : phase z (i+j) = phase z i * phase z j := by
  simp [phase,add_mul,Complex.exp_add]

lemma phase_conj (z : ℂ) (i : ℤ) : conj (phase (conj z) i) = phase z (-i) := by
  simp only [phase,← Complex.exp_conj,map_mul,map_intCast,starRingEnd_self_apply,Complex.conj_I,
    Int.cast_neg,mul_neg,neg_mul]

lemma phase_bound (hz : ‖z‖ ≤ r) (l : ℤ) :
    ‖phase z l‖ ≤ Real.exp (r*|(l:ℝ)|) := by
  rw [phase,Complex.norm_exp,Real.exp_le_exp]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,mul_comm]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

def twist (a : Data) (η : ℝ) (z : ℂ) (f : ℤ → ℂ) (j : ℤ) :=
  f j * phase z (off a η j)

def buffer (a : Data) (η r : ℝ) (f : ℤ → ℂ) (j : ℤ) :=
  f j * (Real.exp (r*depth a η j):ℂ)

lemma buffer_env (hf : Envelope a η (2*r) A f) :
    Envelope a η r A (buffer a η r f) := by
  refine ⟨hf.pos,fun j => ?_⟩
  simpa only [buffer,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    show 2*r-r=r by ring] using hf.weight j r

lemma twist_env (hf : Envelope a η (2*r) A f) (hz : ‖z‖ ≤ r) :
    Envelope a η r A (twist a η z f) := by
  refine ⟨hf.pos,fun j => ?_⟩
  apply le_trans _ ((buffer_env hf).point j)
  rw [twist,buffer,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (phase_bound hz _) (norm_nonneg _)

lemma off_neg (hn : 0 < N a η) (j : ℤ) : off a η (-j) = -off a η j := by
  have hm : -off a η j ∈ offsets a η := by simpa [Band.mem_offsets] using mem hn j
  have he := off_at hm (-index a η j)
  rw [neg_mul,← neg_add,decomp hn] at he
  exact he

lemma mirror_twist (hn : 0 < N a η) (z : ℂ) (f : ℤ → ℂ) :
    mirror (twist a η (conj z) f) = twist a η z (mirror f) := by
  funext j
  simp only [mirror,twist,off_neg hn,map_mul,phase_conj,neg_neg]

end Modulated
end DelayedHopf

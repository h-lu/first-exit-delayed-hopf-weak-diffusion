module

public import HopfSolutions.Proof.SpectralProduct

/-! A single summable first-moment majorant shared by the bandwidths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}

open Initial

def momentMajor (a : Data) (η r : ℝ) (j : ℤ) :=
  sqTail (index a η j) * decay (r/2) (off a η j)
def momentSum (r : ℝ) := totalMass * Initial.mass r
def leak (a : Data) (η r : ℝ) := Real.exp (-(r/8)*(N a η:ℝ))

lemma momentMajor_pos (a : Data) (η r : ℝ) (j : ℤ) : 0 < momentMajor a η r j :=
  mul_pos (sqTail_pos _) (decay_pos ..)

lemma momentSum_pos (hr : 0 < r) : 0 < momentSum r := mul_pos totalMass_pos (mass_pos hr)
lemma leak_pos (a : Data) (η r : ℝ) : 0 < leak a η r := Real.exp_pos _

lemma moment_summable (hn : 0 < N a η) (hr : 0 < r) :
    Summable (momentMajor a η r) ∧ (∑' j, momentMajor a η r j) ≤ momentSum r := by
  have ho := decay_sum (half_pos hr)
  have hh := sqTail_sum.hasSum.mul ho.hasSum (sqTail_sum.mul_of_nonneg ho
    (fun _ => (sqTail_pos _).le) (fun _ => (decay_pos ..).le))
  have hu := hh.summable.comp_injective (inj hn)
  exact ⟨hu, (Summable.tsum_le_tsum_of_inj _ (inj hn)
    (fun _ _ => mul_nonneg (sqTail_pos _).le (decay_pos ..).le)
    (fun _ => le_rfl) hu hh.summable).trans_eq hh.tsum_eq⟩

lemma weight_major (hn : 0 < N a η) (r : ℝ) (j : ℤ) :
    freq (index a η j) * E a η (r/2) j ≤ momentMajor a η r j := by
  have ht := E_weight (mem hn j) (index a η j) (r/2)
  rw [decomp hn] at ht
  exact ht

structure Envelope (a : Data) (η r A : ℝ) (f : ℤ → ℂ) : Prop where
  pos : 0 ≤ A
  point : ∀ j, ‖f j‖ ≤ A * E a η r j

lemma Envelope.summed (hf : Envelope a η r A f) (hn : 0 < N a η) (hr : 0 < r) :
    Summable f := ((E_cover hn hr.le).sum.mul_left A).of_norm_bounded hf.point

lemma Envelope.conv (hf : Envelope a η r A f) (hg : Envelope a η r B g)
    (hn : 0 < N a η) (hr : 0 < r) : Envelope a η r (A*B*Cells.alg) (conv f g) :=
  ⟨mul_nonneg (mul_nonneg hf.pos hg.pos) Cells.alg_pos.le,
    (E_cover hn hr.le).conv hf.pos hg.pos hf.point hg.point⟩

lemma Envelope.weight (hf : Envelope a η r A f) (j : ℤ) (s : ℝ) :
    ‖f j‖ * Real.exp (s*depth a η j) ≤ A * E a η (r-s) j := by
  apply (mul_le_mul_of_nonneg_right (hf.point j) (Real.exp_pos _).le).trans_eq
  rw [E,E,show -(r-s)*depth a η j = -r*depth a η j + s*depth a η j by ring,Real.exp_add]
  ring

lemma Envelope.lift (hf : Envelope a η r A f) (hn : 0 < N a η) (hr : 0 < r)
    (hs : s ∈ Icc 0 (r/2)) (X : Space) (d : ℕ) :
    Estimate (s^d) (lift a η X f d) (A * momentSum r) := by
  obtain ⟨hu,hm⟩ := moment_summable hn hr
  refine (Estimate.series (u := fun j => piece a η X f d j) (pieceSum hn X f d)
    (hu.hasSum.mul_left A) (pow_nonneg hs.1 _) ?_).le (mul_le_mul_of_nonneg_left hm hf.pos)
  intro j
  apply (spike_est _ _ (pow_nonneg hs.1 _)).le
  rw [norm_mul,mul_assoc,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Section.character_bound _ _ _ hs.1) (norm_nonneg _)) (freq_pos _).le).trans
  have hh := (hf.weight j s).trans (mul_le_mul_of_nonneg_left
    (E_mono (show r/2 ≤ r-s by linarith [hs.2]) ..) hf.pos)
  apply (mul_le_mul_of_nonneg_left hh (freq_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_major hn r j) hf.pos

end Spectral
end DelayedHopf

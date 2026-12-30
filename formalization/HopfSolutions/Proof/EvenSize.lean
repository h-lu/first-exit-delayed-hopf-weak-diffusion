module

public import HopfSolutions.Proof.EvenMap

/-! Uniform estimates for the even Picard map in the weighted norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k : ℂ} {D B x : ℝ} {a : Fields}

def Budget (h k : ℂ) (B : ℝ) := ‖h‖ ≤ B ∧ ‖k‖ ≤ B

lemma Budget.nn (b : Budget h k B) : 0 ≤ B := (norm_nonneg _).trans b.1
lemma Budget.bound (b : Budget h k B) (i : Side) : ‖charge h k i‖ ≤ B := by
  cases i
  · exact b.1
  exact b.2

lemma kernelAt_bound (d : Bool) (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) :
    ‖kernelAt d w i j x‖ ≤ 2 := by
  cases d
  · exact (kernel_bound hw i j (disk_unit hx)).trans (by norm_num)
  exact (kernelD_bound hw i j (disk_unit hx)).trans (by norm_num)

lemma budget_init (b : Budget h k B) : ‖init h k‖ ≤ B := by
  rw [init,norm_neg]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_div,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith only [b.1,b.2]

lemma source_bound (d : Bool) (hw : w ∈ zone) (b : Budget h k B)
    (i : Side) (hx : x ∈ Span) : ‖source d w h k i x‖ ≤ 3*B*W x := by
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,norm_div,Complex.norm_ofNat]
  have hB := b.nn
  apply (add_le_add
    (mul_le_mul (b.bound i) (kernelAt_bound d hw .plus .minus hx) (norm_nonneg _) hB)
    (mul_le_mul (div_le_div_of_nonneg_right (b.bound i.other) (by norm_num : (0:ℝ) ≤ 2))
      (kernelAt_bound d hw i i hx) (norm_nonneg _) (by positivity))).trans
  linarith only [le_mul_of_one_le_right hB (W_one hx)]

def cost (d : Bool) : ℝ := if d then 24 else 0.006

lemma Size.drive_bound (s : Size D a) (hD : 0 ≤ D) (d : Bool) (hw : w ∈ zone)
    (b : Budget h k B) (i : Side) (hx : x ∈ Span) :
    ‖drive d w h k a i x‖ ≤ (3*B+cost d*D)*W x := by
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add (source_bound d hw b i hx) le_rfl))
    le_rfl).trans
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  cases d
  · rw [show cost false = 0.006 by rfl]
    linarith only [(s.component hD i).plain (by positivity) hw .plus .minus hx,
      (s.component hD i.other).plain (by positivity) hw i i hx]
  rw [show cost true = 24 by rfl]
  linarith only [(s.component hD i).deriv (by positivity) hw .plus .minus hx,
    (s.component hD i.other).deriv (by positivity) hw i i hx]

lemma Size.G_bound (s : Size D a) (hD : 0 ≤ D) (hw : w ∈ zone)
    (b : Budget h k B) (hx : x ∈ Span) :
    ‖G w h k a x‖ ≤ (3*B+26*D)*W x := by
  obtain ⟨_,hu,hv⟩ := values_norm.mp (s x hx)
  apply (coord _ 0).trans
  apply (norm_add_le ..).trans
  apply (add_le_add (s.drive_bound hD true hw b .plus hx) (mul_norm ..)).trans
  rw [kernel0_norm,show cost true = 24 by rfl]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le ..)
    (by norm_num : (0:ℝ) ≤ 4/3))).trans
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [hu,hv]

lemma Size.regular (s : Size D a) (hD : 0 ≤ D) (hw : w ∈ zone)
    (b : Budget h k B) (i : Side) (hx : x ∈ Span) {v : Modes} (hv : ‖v‖ ≤ D*W x) :
    ‖R (drive false w h k a i x - (x:ℂ) • v)‖ ≤ (B+0.336*D)*W x := by
  apply (R_bound _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (s.drive_bound hD false hw b i hx) le_rfl)) (by norm_num : (0:ℝ) ≤ 1/3)).trans
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hx.1,show cost false = 0.006 by rfl]
  linarith only [mul_le_of_le_one_left (norm_nonneg v) hx.2,hv,mul_nonneg hD (W_pos x).le]

lemma Size.next_size (s : Size D a) (hD : 0 ≤ D) (hw : w ∈ zone) (b : Budget h k B) :
    Size (12*B+0.5*D) (next w h k a) := by
  intro x hx
  have hB := b.nn
  have hw' := W_pos x
  have hn := mul_nonneg hD hw'.le
  have hb := le_mul_of_one_le_right hB (W_one hx)
  obtain ⟨_,hu,hv⟩ := values_norm.mp (s x hx)
  rw [values_norm]
  dsimp only [next]
  refine ⟨?_,?_,?_⟩
  · apply (norm_sub_le ..).trans
    have hi := integrate_bound (a := G w h k a) hx (by positivity : 0 ≤ 3*B+26*D)
      (fun _ ht => s.G_bound hD hw b ht)
    linarith only [hi,budget_init b,hn,hb,hB]
  · exact (s.regular hD hw b .plus hx hu).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hB,hD]) hw'.le)
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,center_norm]
  have hl := (coord _ 0).trans (s.drive_bound hD false hw b .minus hx)
  apply (add_le_add (mul_le_mul (centerFac_bound hw hx) hl (norm_nonneg _) (by norm_num))
    (mul_le_mul (zone_norm hw) (s.regular hD hw b .minus hx hv)
      (norm_nonneg _) (by norm_num))).trans
  rw [show cost false = 0.006 by rfl]
  linarith only [hb,hB,hn]

end EvenFlow
end DelayedHopf

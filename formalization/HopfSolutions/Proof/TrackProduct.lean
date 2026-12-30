module

public import HopfSolutions.Proof.TrackClass
public import HopfSolutions.Proof.ArcModes

/-! Three-linear convolution with the frozen ordering and no reduction of a harmonic modulo the carrier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}

open Wiener
variable {l : Jet} {A E : ℝ} {W : ℂ → Jet}

def alg := 32 * totalMass
lemma alg_pos : 0 < alg := mul_pos (by norm_num) totalMass_pos

lemma freq_add (n m : ℤ) : freq (n+m) ≤ freq n + freq m := by
  unfold freq
  rw [Int.cast_add]
  linarith [abs_add_le (n:ℝ) (m:ℝ)]

lemma tail_cover : Cells.Cover sqTail alg :=
  from_product sqTail_sum (fun n => (sqTail_pos n).le) le_rfl sqTail_pos
    (by simp [sqTail]) (fun _ => le_rfl) (fun i j =>
      prod_le (freq_pos i) (freq_pos j) (freq_pos (i+j)) (freq_add i j) (by decide : 2 ≤ 4))

def line (u : Jet) (i : Channel) (j : ℕ) : ℤ → ℂ := fun n => u i n j

def triple (u w l : Jet) : Jet := fun i n d =>
  ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d - j + 1),
    conv (conv (line u i j) (line w i k)) (line l i.other (d-j-k)) n

lemma cubic_eq (u : Jet) : cubic u = triple u u u := rfl

def fee (m : ℕ) := ((m:ℝ)+1)^2*alg^2
lemma fee_pos (m : ℕ) : 0 < fee m := by have := alg_pos; unfold fee; positivity

lemma triple_bound (hu : Bound u A) (hw : Bound w C) (hl : Bound l D)
    (hd : d ≤ m) (i n) :
    ‖triple u w l i n d‖ ≤ fee m*A*C*D*sqTail n := by
  have hp := hu.nn
  have hq := hw.nn
  have hr := hl.nn
  have hs := alg_pos
  have ht := sqTail_pos n
  let K := A*C*alg*D*alg*sqTail n
  have hk : 0 ≤ K := by unfold K; positivity
  have he (j k : ℕ) :
      ‖conv (conv (line u i j) (line w i k)) (line l i.other (d-j-k)) n‖ ≤ K :=
    tail_cover.conv (by positivity) hr
      (tail_cover.conv hp hq (fun _ => hu i _ j) (fun _ => hw i _ k)) (fun _ => hl ..) n
  unfold triple
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => ((m:ℝ)+1)*K) ?_).trans
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    have hh : (d:ℝ) ≤ m := by exact_mod_cast hd
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hh (1:ℝ))
      (show 0 ≤ ((m:ℝ)+1)*K by positivity)).trans_eq (by unfold K fee; ring)
  intro j hj
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => K) (fun k _ => he j k)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right ((Nat.sub_le d j).trans hd) 1) hk

lemma cont_conv {f g : ℂ → ℤ → ℂ} (hf : ∀ n, ContinuousOn (fun z => f z n) S)
    (hg : ∀ n, ContinuousOn (fun z => g z n) S)
    (hb : ∀ z ∈ S, ∀ n, ‖f z n‖ ≤ C*sqTail n) (hc : 0 ≤ C)
    (he : ∀ z ∈ S, ∀ n, ‖g z n‖ ≤ D*sqTail n) (n : ℤ) :
    ContinuousOn (fun z => conv (f z) (g z) n) S := by
  simp_rw [conv_fiber]
  refine continuousOn_tsum (f := fun p : Fiber n => fun z => f z p.val.1 * g z p.val.2)
    (fun p => (hf _).mul (hg _)) ((tail_cover.fiber n).mul_left (C*D)).summable ?_
  intro p z hz
  rw [norm_mul,mul_mul_mul_comm C D]
  exact mul_le_mul (hb z hz _) (he z hz _) (norm_nonneg _) (mul_nonneg hc (sqTail_pos _).le)

lemma cont_triple (hu : Good S U) (hv : Good S V) (hw : Good S W) (i n d) :
    ContinuousOn (fun z => triple (U z) (V z) (W z) i n d) S := by
  obtain ⟨A,hA,ha⟩ := hu.bounded
  obtain ⟨B,hB,hb⟩ := hv.bounded
  obtain ⟨C,hC,hc⟩ := hw.bounded
  have := alg_pos
  unfold triple
  refine continuousOn_finsetSum _ (fun j _ => continuousOn_finsetSum _ (fun k _ => ?_))
  refine cont_conv (f := fun z => conv (line (U z) i j) (line (V z) i k))
    (g := fun z => line (W z) i.other (d-j-k)) ?_ (fun l => hw.cont _ l _) ?_
    (by positivity : 0 ≤ A*B*alg) (fun z hz l => hc z hz _ l _) n
  · exact cont_conv (f := fun z => line (U z) i j) (g := fun z => line (V z) i k)
      (fun l => hu.cont _ l _) (fun l => hv.cont _ l _) (fun z hz l => ha z hz _ l _)
      hA (fun z hz l => hb z hz _ l _)
  exact fun z hz => tail_cover.conv hA hB (fun l => ha z hz _ l _) (fun l => hb z hz _ l _)

end Tracks
end DelayedHopf

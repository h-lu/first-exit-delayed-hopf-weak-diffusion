module

public import HopfSolutions.Proof.SpectralSource

/-! Conjugation, harmonic reversal and the fixed spatial displacement at the two fields. -/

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
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

def mirror (f : ℤ → ℂ) (j : ℤ) := conj (f (-j))

lemma char_neg (X : Space) (j : ℤ) (d : ℕ) :
    charTaylor X (-j) d = conj (charTaylor X j d) := by
  simp [charTaylor]

lemma mirror_lift (a : Data) (η : ℝ) (X : Space) (f : ℤ → ℂ) (d : ℕ) :
    lift a η X (mirror f) d = mirror (lift a η X f d) := by
  funext n
  simp only [mirror,lift,map_sum,map_mul]
  refine Finset.sum_nbij (fun j => -j) (fun j hj => ?_)
    (fun _ _ _ _ e => neg_injective e) ?_ (fun j _ => ?_)
  · simpa [Band.mem_offsets] using hj
  · intro j hj
    exact ⟨-j,by simpa [Band.mem_offsets] using hj,neg_neg j⟩
  rw [char_neg,starRingEnd_self_apply,neg_add,neg_mul]

lemma mirror_est (hf : Estimate s f A) : Estimate s (mirror f) A := by
  intro T
  apply le_trans _ (hf (T.image (fun i => -i)))
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  simp [mirror,freq]

lemma mirror_env (hn : 0 < N a η) (hr : 0 < r) (hf : Envelope a η r A f) :
    Envelope a η r A (mirror f) := by
  refine ⟨hf.pos,fun i => ?_⟩
  simpa only [mirror,RCLike.norm_conj,(E_cover hn hr.le).even] using hf.point (-i)

lemma entry_direct (hd : d ≤ m) :
    line (entry a η X m F z) .direct d = lift a η X (F z) d := by
  funext n
  rw [line,entry,truncate,ite_eq_left hd]
  rfl

lemma entry_other (hd : d ≤ m) :
    line (entry a η X m F z) .reflected d = lift a η X (mirror (F (conj z))) d := by
  rw [mirror_lift]
  funext n
  rw [line,entry,truncate,ite_eq_left hd]
  rfl

lemma entry_cube (hd : d ≤ m) :
    line (cubic (entry a η X m F z)) .direct d =
      triple (lift a η X (F z)) (lift a η X (F z)) (lift a η X (mirror (F (conj z)))) d := by
  funext n
  simp only [line,cubic,triple,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hj hk
  rw [← entry_direct (a := a) (η := η) (X := X) (F := F) (z := z) (show j ≤ m by omega),
    ← entry_direct (F := F) (z := z) (show k ≤ m by omega),
    ← entry_other (F := F) (z := z) (show d-j-k ≤ m by omega)]
  rfl

lemma fast_rev (a : Data) (η χ : ℝ) (X : Space) (s : ℂ) (u : Jet) :
    fastRhs a η χ X s (rev u) = rev (fastRhs a η χ X (conj s) u) := by
  funext i n d
  simp only [fastRhs,rev_cubic,rev,map_add,map_mul,map_sub,map_pow,map_neg,map_one,
    Complex.conj_ofReal,Complex.conj_ofNat,Complex.conj_I,Int.cast_neg,map_intCast,
    Complex.conj_natCast,coeff_conj,starRingEnd_self_apply,neg_eq_zero]
  split_ifs <;> simp [coeff_conj]

end Spectral
end DelayedHopf

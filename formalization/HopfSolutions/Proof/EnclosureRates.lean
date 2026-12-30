module

public import HopfSolutions.Proof.EnclosureDiscs

/-! A verified test gives actual rate disks at any point with a covered past. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


lemma transfer {x B b R r : ℂ} {U : Disc} {L E D F M : ℝ}
    (hL : 0 < L) (hb : L ≤ ‖B‖) (hd : ‖B-b‖ ≤ D) (hm : ‖U.c‖ ≤ M)
    (he : ‖6*(B*x)-R‖ ≤ E) (hf : ‖R-r‖ ≤ F)
    (hc : ‖6*(b*U.c)-r‖ + F + E + 6*D*M ≤ 6*L*U.r) : In x U := by
  apply le_of_mul_le_mul_left _ (show 0 < 6*L by positivity)
  apply le_trans _ hc
  calc
    _ ≤ 6*‖B‖*‖x-U.c‖ := by gcongr
    _ = ‖6*B*(x-U.c)‖ := by rw [norm_mul,norm_mul,Complex.norm_ofNat]
    _ = ‖-(6*(b*U.c)-r)+(R-r)+(6*(B*x)-R) + -(6*(B-b)*U.c)‖ := by congr 1; ring
    _ ≤ _ := by
      apply (norm_add_le ..).trans
      apply add_le_add ((norm_add_le ..).trans _) _
      · apply add_le_add ((norm_add_le ..).trans _) he
        rw [norm_neg]
        exact add_le_add le_rfl hf
      rw [norm_neg,norm_mul,norm_mul,Complex.norm_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hm (norm_nonneg _)
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans hd))

lemma transfer_g {g R r : ℂ} {U : Disc} {E F : ℝ}
    (he : ‖6*g-R‖ ≤ E) (hf : ‖R-r‖ ≤ F)
    (hc : ‖6*U.c-r‖ + F + E ≤ 6*U.r) : In g U := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 6 by norm_num)
  apply le_trans _ hc
  rw [show 6*‖g-U.c‖ = ‖6*(g-U.c)‖ by rw [norm_mul,Complex.norm_ofNat],
    show 6*(g-U.c) = -(6*U.c-r)+(R-r)+(6*g-R) by ring]
  apply (norm_add_le ..).trans
  apply add_le_add ((norm_add_le ..).trans _) he
  rw [norm_neg]
  exact add_le_add le_rfl hf

structure Within (w : ℂ) (a : Fields) (r : ℝ) (D : Rates) : Prop where
  x : In (X a r) D.x
  z : In (Z a r) D.z
  t : In (T a r) D.t
  g : In (G w 1 0 a r) D.g
  u : UH a r ≤ D.u
  v : VH a r ≤ D.v

variable {w : ℂ} {a : Fields} {C : Cell} {P : Disc} {K : Frame} {D : Rates} {r : ℝ}

lemma Test.rates (t : Test P C K D) (s : Model w a) (hP : In w⁻¹ P)
    (v : C.Valid) (hr : r ∈ Icc C.l C.h) (p : Past w a r) (f : At a r (wide C K D)) :
    Within w a r D := by
  have hv := v.mem hr
  have hx := transfer (by linarith only [v.lo]) (div_x hr)
    (by simpa only [add_sub_add_left_eq_sub] using gap_mid hr)
    t.mx (x_res s hv hr.2 f.b) f.q.rx_le t.x
  have hz := transfer (by norm_num) (div_z s hv)
    (show ‖((r:ℂ)-w⁻¹)-((C.mid:ℂ)-P.c)‖ ≤ C.gap+P.r by
      rw [sub_sub_sub_comm]
      exact (norm_sub_le ..).trans (add_le_add (gap_mid hr) hP))
    t.mz (z_res s hv hr.2 f.b) f.q.rz_le t.z
  have ht := transfer (by linarith only [v.hi]) (div_t s hv hr.2)
    (show ‖((r:ℂ)+3*w⁻¹)-((C.mid:ℂ)+3*P.c)‖ ≤ C.gap+3*P.r by
      rw [add_sub_add_comm,← mul_sub]
      apply (norm_add_le ..).trans
      rw [norm_mul,Complex.norm_ofNat]
      exact add_le_add (gap_mid hr) (mul_le_mul_of_nonneg_left hP (by norm_num)))
    t.mt (t_res s hv hr.2 f.b) f.q.rt_le t.t
  exact ⟨hx,hz,ht,transfer_g (g_res s hv hr.2 p f.b) (rg_le hx hz ht) t.g,
    le_of_mul_le_mul_left ((u_res s hv hr.1 hr.2 f.b).trans t.u) (by linarith only [v.lo]),
    le_of_mul_le_mul_left ((v_res s hv hr.2 f.b).trans t.v) (by linarith only [v.hi])⟩

end Enclosure
end DelayedHopf

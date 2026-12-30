module

public import HopfSolutions.Proof.EnclosureWide

/-! Transport of a disk by an integral with a fixed-sign weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {w : ℂ} {a : Fields} {C : Cell} {P V N : Disc} {s : ℝ}

lemma advance {x y δ : ℂ} (h : update s P V N) (hx : In x P)
    (he : y = x + δ) (hd : ‖δ-(s:ℂ)*V.c‖ ≤ |s| * V.r) : In y N := by
  unfold In
  apply le_trans _ h
  rw [show y-N.c = (P.c+(s:ℂ)*V.c-N.c)+(x-P.c)+(δ-s*V.c) by rw [he]; ring]
  exact (norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add le_rfl hx)) hd)

lemma weighted_disc {k : ℝ → ℝ} {f : ℝ → ℂ}
    (v : C.Valid) (hi : IntegrableOn k Span) (hn : ∀ t ∈ Span, 0 ≤ k t)
    (hf : ContinuousOn f Span) (hs : (∫ t in C.l..C.h, k t) = s)
    (hb : ∀ t ∈ Icc C.l C.h, In (f t) V) :
    ‖(∫ t in C.l..C.h, k t • f t)-(s:ℂ)*V.c‖ ≤ |s| * V.r := by
  have h0 := hb C.l ⟨le_rfl,v.ord⟩
  have hr : 0 ≤ s := hs ▸ intervalIntegral.integral_nonneg v.ord (fun _ ht => hn _ (v.mem ht))
  rw [abs_of_nonneg hr,← hs,← Complex.real_smul,← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_sub (across (hi.smul_continuousOn hf isCompact_Icc) v.left v.right)
      (across (hi.smul_continuousOn (continuousOn_const (c := V.c)) isCompact_Icc) v.left v.right)]
  apply partial_weight v ⟨v.ord,le_rfl⟩ hi hn h0.nn
  intro t ht
  have hm := Ioo_subset_Icc_self ht
  have hp := hn t (v.mem hm)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (hb _ hm) hp

lemma plain_disc {f : ℝ → ℂ} (v : C.Valid) (hf : ContinuousOn f Span)
    (hb : ∀ t ∈ Icc C.l C.h, In (f t) V) :
    ‖(∫ t in C.l..C.h, f t)-(C.width:ℂ)*V.c‖ ≤ |C.width| * V.r := by
  simpa only [one_smul] using weighted_disc (k := fun _ => 1) v
    (continuousOn_const.integrableOn_compact isCompact_Icc) (fun _ _ => zero_le_one) hf
    (show (∫ _ in C.l..C.h, (1:ℝ)) = C.width by
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]; rfl) hb

lemma neg_disc {δ : ℂ} (hd : ‖δ-(s:ℂ)*V.c‖ ≤ |s| * V.r) :
    ‖-δ-((-s:ℝ):ℂ)*V.c‖ ≤ |-s| * V.r := by
  rw [Complex.ofReal_neg,neg_mul,← neg_sub',norm_neg,abs_neg]
  exact hd

lemma Model.X_cont (s : Model w a) : ContinuousOn (X a) Span :=
  second.continuous.comp_continuousOn s.cont.snd.fst
lemma Model.Z_cont (s : Model w a) : ContinuousOn (Z a) Span :=
  (atMode 0).continuous.comp_continuousOn s.cont.snd.snd
lemma Model.T_cont (s : Model w a) : ContinuousOn (T a) Span :=
  second.continuous.comp_continuousOn s.cont.snd.snd
lemma Model.UH_cont (s : Model w a) : ContinuousOn (UH a) Span :=
  (tail.continuous.comp_continuousOn s.cont.snd.fst).norm
lemma Model.VH_cont (s : Model w a) : ContinuousOn (VH a) Span :=
  (tail.continuous.comp_continuousOn s.cont.snd.snd).norm

end Enclosure
end DelayedHopf

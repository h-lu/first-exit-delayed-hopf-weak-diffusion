module

public import HopfSolutions.Proof.ArcData

/-! Simultaneous bounds for values and differences on a complex time disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {r m d a b M L c : ℝ} {f g : ℂ → E}

structure Rate (r : ℝ) (f : ℂ → E) (m d : ℝ) : Prop where
  val : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ m
  diff : ∀ z, ‖z‖ ≤ r → ∀ v, ‖v‖ ≤ r → ‖f z-f v‖ ≤ d*‖z-v‖

lemma Rate.mono (h : Rate r f m d) (ha : m ≤ a) (hb : d ≤ b) : Rate r f a b :=
  ⟨fun z hz => (h.val z hz).trans ha,fun z hz v hv =>
    (h.diff z hz v hv).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

lemma Rate.congr (h : Rate r f m d) (hh : ∀ z, ‖z‖ ≤ r → g z = f z) : Rate r g m d :=
  ⟨fun z hz => (hh z hz).symm ▸ h.val z hz,
   fun z hz v hv => by rw [hh z hz,hh v hv]; exact h.diff z hz v hv⟩

lemma Rate.add (h : Rate r f m d) (k : Rate r g a b) :
    Rate r (fun z => f z + g z) (m+a) (d+b) := by
  refine ⟨fun z hz => norm_add_le_of_le (h.val _ hz) (k.val _ hz),fun z hz v hv => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact norm_add_le_of_le (h.diff _ hz _ hv) (k.diff _ hz _ hv)

lemma Rate.sub (h : Rate r f m d) (k : Rate r g a b) :
    Rate r (fun z => f z - g z) (m+a) (d+b) := by
  refine ⟨fun z hz => (norm_sub_le ..).trans (add_le_add (h.val _ hz) (k.val _ hz)),
    fun z hz v hv => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.diff _ hz _ hv) (k.diff _ hz _ hv))

lemma Rate.value_nonneg (h : Rate r f m d) (hr : 0 ≤ r) : 0 ≤ m :=
  (norm_nonneg _).trans (h.val 0 (by simpa))

lemma Rate.shrink (h : Rate r f m d) (hc : c ≤ r) : Rate c f m d :=
  ⟨fun _ hz => h.val _ (hz.trans hc),fun _ hz _ hv => h.diff _ (hz.trans hc) _ (hv.trans hc)⟩

lemma Rate.constant (u : E) (r : ℝ) : Rate r (fun _ => u) ‖u‖ 0 :=
  ⟨fun _ _ => le_rfl,fun _ _ _ _ => by simp⟩

lemma Rate.id (r : ℝ) : Rate r (fun z : ℂ => z) r 1 :=
  ⟨fun _ h => h,fun _ _ _ _ => by simp⟩

lemma Rate.pre (h : Rate (c*r) f m d) (hc : 0 ≤ c) :
    Rate r (fun z => f (c*z)) m (d*c) := by
  have hh (z : ℂ) (hz : ‖z‖ ≤ r) : ‖(c:ℂ)*z‖ ≤ c*r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hz hc
  refine ⟨fun _ hz => h.val _ (hh _ hz),fun _ hz _ hv =>
    (h.diff _ (hh _ hz) _ (hh _ hv)).trans_eq ?_⟩
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,mul_assoc]

lemma Rate.map [NormedSpace ℂ E] [NormedSpace ℂ F]
    (h : Rate r f m d) (T : E →L[ℂ] F) (hc : 0 ≤ c) (ht : ∀ x, ‖T x‖ ≤ c*‖x‖) :
    Rate r (fun z => T (f z)) (c*m) (c*d) := by
  refine ⟨fun _ hz => (ht _).trans (mul_le_mul_of_nonneg_left (h.val _ hz) hc),fun z hz v hv => ?_⟩
  rw [← map_sub,mul_assoc]
  exact (ht _).trans (mul_le_mul_of_nonneg_left (h.diff _ hz _ hv) hc)

lemma Rate.smul [NormedSpace ℂ E] {s : ℂ → ℂ} (h : Rate r s m d) (k : Rate r f a b)
    (hr : 0 ≤ r) : Rate r (fun z => s z • f z) (m*a) (d*a+m*b) := by
  have hm := h.value_nonneg hr
  refine ⟨fun z hz => ?_,fun z hz v hv => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul (h.val _ hz) (k.val _ hz) (norm_nonneg _) hm
  rw [show s z • f z - s v • f v = (s z-s v) • f z + s v • (f z-f v) by
    rw [sub_smul,smul_sub]; abel]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul]
  exact (add_le_add
    (mul_le_mul (h.diff _ hz _ hv) (k.val _ hz) (norm_nonneg _)
      ((norm_nonneg _).trans (h.diff _ hz _ hv)))
    (mul_le_mul (h.val _ hv) (k.diff _ hz _ hv) (norm_nonneg _) hm)).trans_eq (by ring)

lemma Rate.scale [NormedSpace ℂ E] (h : Rate r f m d) (s : ℂ) :
    Rate r (fun z => s • f z) (‖s‖*m) (‖s‖*d) := by
  refine ⟨fun z hz => ?_,fun z hz v hv => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h.val _ hz) (norm_nonneg _)
  rw [← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.diff _ hz _ hv) (norm_nonneg _)

lemma Rate.conv {u v : ℂ → Modes} (h : Rate r u m d) (k : Rate r v a b) (hr : 0 ≤ r) :
    Rate r (fun z => mul (u z) (v z)) (m*a) (d*a+m*b) := by
  have hm := h.value_nonneg hr
  refine ⟨fun z hz => (mul_norm ..).trans (mul_le_mul (h.val _ hz) (k.val _ hz)
    (norm_nonneg _) hm),fun z hz w hw => ?_⟩
  rw [show mul (u z) (v z)-mul (u w) (v w) =
      mul (u z-u w) (v z)+mul (u w) (v z-v w) by
    rw [map_sub,_root_.sub_apply,map_sub]; abel]
  apply (norm_add_le ..).trans
  exact (add_le_add
    ((mul_norm ..).trans (mul_le_mul (h.diff _ hz _ hw) (k.val _ hz) (norm_nonneg _)
      ((norm_nonneg _).trans (h.diff _ hz _ hw))))
    ((mul_norm ..).trans (mul_le_mul (h.val _ hw) (k.diff _ hz _ hw)
      (norm_nonneg _) hm))).trans_eq (by ring)

end Arc
end DelayedHopf

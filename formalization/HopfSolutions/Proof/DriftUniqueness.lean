module

public import HopfSolutions.Proof.DriftTilt

/-! Apply the weighted Dirichlet contraction to pairs with matching slopes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

open Arc

lemma near (h : Weak w P Q) (k : Weak w R S) (hd : Err (fun x => P x - R x))
    (hK : 0 ≤ K) : ∃ D ≥ 0, Near K D P R := by
  obtain ⟨C,hC,h₁⟩ := hd
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁
  change 0 < δ at hδ
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.cont.sub k.cont)
  have hpδ : 0 < pow7 δ := Real.rpow_pos_of_pos hδ _
  refine ⟨max C (M/pow7 δ),le_max_of_le_left hC,fun x hx => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow7_le hK hx.1) (le_max_of_le_left hC))
  rcases eq_or_lt_of_le hx.1 with he|he
  · subst x
    simp [h.zero,k.zero,pow7,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  rcases lt_or_ge x δ with hlt|hge
  · exact (show ‖P x-R x‖ ≤ C*pow7 x from hh ⟨he,hlt⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow7_nn hx.1))
  apply (hM x hx).trans
  apply ((div_le_iff₀ hpδ).mp (le_max_right C (M/pow7 δ))).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hge (by norm_num : (0:ℝ) ≤ 7/4))
    (le_max_of_le_left hC)

lemma lip (h : Weak w P Q) (k : Weak w R S) (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖P x-R x‖ ≤ 1/3 * ‖average3 P P Q x-average3 R R S x‖ := by
  have ht : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  apply norm_le_of_sum ((Arc.mass _).mul_left (1/3))
  intro n
  rw [Arc.sub_apply]
  rcases Int.even_or_odd n with hn|hn
  · rw [h.parity x ht n (by have := Int.even_iff.mp hn; omega),
      k.parity x ht n (by have := Int.even_iff.mp hn; omega),sub_zero,norm_zero]
    positivity
  rw [Arc.sub_apply,h.eqn x hx n hn,k.eqn x hx n hn,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (odd_mult_norm h.unit hx hn) (norm_nonneg _)

lemma improve (h : Weak w P Q) (k : Weak w R S)
    (ha : Growth K P) (hb : Growth K R) (hc : Growth K Q)
    (h₁ : Near K D P R) (h₂ : Near K D Q S) : Near K (0.98*D) P R := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl|hx'
  · simp [h.zero,k.zero,weight,pow7,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  exact (lip h k ⟨hx',hx.2⟩).trans ((mul_le_mul_of_nonneg_left
    (averaged_est ha hb hc h₁ h₂ h.cont k.cont h.second k.second hx)
    (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq (by ring))

lemma unique (hp : Weak w P Q) (hq : Weak b Q P) (hr : Weak w R S) (hs : Weak b S R)
    (h₁ : Err (fun x => P x - R x)) (h₂ : Err (fun x => Q x - S x)) :
    EqOn P R (Icc 0 1) ∧ EqOn Q S (Icc 0 1) := by
  obtain ⟨a,ha₀,ha₁⟩ := growth_of_origin hp.zero hp.cont
  obtain ⟨b,hb₀,hb₁⟩ := growth_of_origin hr.zero hr.cont
  obtain ⟨c,hc₀,hc₁⟩ := growth_of_origin hq.zero hq.cont
  obtain ⟨e,he₀,he₁⟩ := growth_of_origin hs.zero hs.cont
  let L := a+b+c+e
  have hL : 0 ≤ L := by unfold L; positivity
  have ga := ha₁.mono (show a ≤ L by unfold L; linarith)
  have gb := hb₁.mono (show b ≤ L by unfold L; linarith)
  have gc := hc₁.mono (show c ≤ L by unfold L; linarith)
  have ge := he₁.mono (show e ≤ L by unfold L; linarith)
  obtain ⟨d,_,hd⟩ := near hp hr h₁ hL
  obtain ⟨f,_,hf⟩ := near hq hs h₂ hL
  have hu (n : ℕ) : Near L (0.98^n*max d f) P R ∧ Near L (0.98^n*max d f) Q S := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact ⟨hd.mono (le_max_left ..),hf.mono (le_max_right ..)⟩
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ⟨improve hp hr ga gb gc ih.1 ih.2,improve hq hs gc ge ga ih.2 ih.1⟩
  exact ⟨Near.unique fun n => (hu n).1,Near.unique fun n => (hu n).2⟩

lemma translate (hp : Weak 1 P Q) (hq : Weak w Q P) (h : OddSystem w R S) :
    ∃ z : ℂ, EqOn P (tilt z R) (Icc 0 1) ∧ EqOn Q (tilt z S) (Icc 0 1) := by
  have hr : Weak 1 R S := canonical hq.unit (candidates h).1
  have hs : Weak w S R := canonical hq.unit (candidates h).2
  obtain ⟨z,h₁,h₂⟩ := slopes hp hq hr hs
  exact ⟨z,unique hp hq (tilt_weak hr z) (tilt_weak hs z) (distance h₁ hr) (distance h₂ hs)⟩

end Drift
end DelayedHopf

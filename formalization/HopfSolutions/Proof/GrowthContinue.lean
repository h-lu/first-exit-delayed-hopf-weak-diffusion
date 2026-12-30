module

public import HopfSolutions.Proof.GrowthConstruct

/-! Continuation by the earliest contact in a closed triangle and continuity of the weighted jet mass. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u' : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}
variable {H₀ Y R K : ℝ} {u : Trajectory} {G : Trace} {E : Waves} {P₀ : DiskFlow.Pair}
variable {w₁ H : ℝ}

lemma continuation {g : ℂ → ℝ} (ha : a.Valid) (hg : ContinuousOn g (triangle a x y))
    (h₀ : ∀ z ∈ wall a x y, g z < A)
    (h : ∀ t ∈ Icc x y, (∀ z ∈ slab a x y t, g z ≤ A) → ∀ z ∈ slab a x y t, g z < A) :
    ∀ z ∈ triangle a x y, g z < A := by
  intro z hz
  by_contra! he
  have hc := compact_triangle ha x y
  have hb := hc.of_isClosed_subset
    (hc.isClosed.isClosed_le (continuousOn_const (c := A)) hg) (fun _ hw => hw.1)
  obtain ⟨w,⟨hw,hd⟩,hm⟩ := hb.exists_isMinOn ⟨z,hz,he⟩ Complex.continuous_re.continuousOn
  apply hd.not_gt
  refine h w.re ⟨hw.1,hw.2.1⟩ ?_ w ⟨hw,le_rfl⟩
  intro u hu
  by_contra! hp
  have ht := one_slope ha
  have hv : ContinuousOn (g ∘ along u 1) (Icc x u.re) :=
    hg.comp (by unfold along; fun_prop) (fun _ hr => ht.back hu.1 hr)
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hu.1.1 hv
    (show A ∈ Icc _ _ from ⟨(h₀ _ (foot ht hu.1)).le,by simp [hp.le]⟩)
  have hn : s ≠ u.re := by
    rintro rfl
    simp [hp.ne'] at hs'
  have hh : w.re ≤ (along u 1 s).re := hm (show _ ∈ {b | b ∈ triangle a x y ∧ A ≤ g b}
    from ⟨ht.back hu.1 hs,hs'.symm.le⟩)
  rw [ht.re] at hh
  exact hn (le_antisymm hs.2 (hu.2.trans hh))

def totalJet (b : Setup) (η : ℝ) (F : Frame) (J : ℂ → Jet) (z : ℂ) :=
  ∑' n, jetMass (bigDegree b η) (F.rad b η z.re) (J z) n

lemma jet_major (hr : r ∈ Icc 0 R) (hv : Gain 2 u₀ M) (m : ℕ) (n : ℤ) :
    jetMass m r u₀ n ≤ (2*M*(∑ d ∈ Finset.range (m+1), R^d))*Cells.sqTail n := by
  have h₁ := hv.lower (by decide : 1 ≤ 2)
  simp only [Gain,pow_one] at h₁
  change freq n * _ ≤ _
  rw [mul_right_comm (2*M),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [← mul_assoc,mul_add]
  have hp : 0 ≤ freq n := (freq_pos _).le
  exact mul_le_mul ((add_le_add (h₁ .direct n d) (h₁ .reflected n d)).trans_eq (by ring))
    (pow_le_pow_left₀ hr.1 hr.2 d) (pow_nonneg hr.1 _) (by
      have := hv.bound.nn; have := Cells.sqTail_pos n; positivity)

lemma real_series {S : Set ℂ} {f : ℂ → ℤ → ℝ} {p : ℤ → ℝ}
    (hf : ∀ n, ContinuousOn (fun z => f z n) S) (hp : Summable p)
    (hm : ∀ n z, z ∈ S → ‖f z n‖ ≤ p n) :
    ContinuousOn (fun z => ∑' n, f z n) S :=
  continuousOn_tsum (f := fun n z => f z n) hf hp hm

namespace Construction
variable (h : Construction a b η χ χ₀ B X F G J W)
include h
lemma major :
    ∃ p : ℤ → ℝ, Summable p ∧ ∀ n z, z ∈ triangle a F.left F.right →
      ‖jetMass (bigDegree b η) (F.rad b η z.re) (J z) n‖ ≤ p n := by
  obtain ⟨M,_,hm⟩ := h.sol.decay
  refine ⟨_,Cells.sqTail_sum.mul_left (2*M*(∑ d ∈ Finset.range (bigDegree b η + 1),
    F.rad b η F.left ^d)),?_⟩
  intro n z hz
  have hr := h.room.radius_pos F hz.2.1
  rw [Real.norm_of_nonneg (jet_nonneg hr.le _ _ _)]
  exact jet_major ⟨hr.le,(le_add_of_nonneg_right (mul_nonneg
    (mul_pos h.room.Rpos h.room.ep).le (sub_nonneg.mpr hz.1))).trans
      (rad_drop F b η h.room.spare hz.1)⟩ (hm z hz) _ _

lemma coordinate (n : ℤ) : ContinuousOn (fun z =>
    jetMass (bigDegree b η) (F.rad b η z.re) (J z) n) (triangle a F.left F.right) := by
  unfold jetMass
  have hr : ContinuousOn (fun z : ℂ => F.rad b η z.re) (triangle a F.left F.right) :=
    ((rad_cont F b η).comp Complex.continuous_re).continuousOn
  have hc (d : ℕ) : ContinuousOn (fun z =>
      (‖J z .direct n d‖+‖J z .reflected n d‖)*F.rad b η z.re ^ d)
      (triangle a F.left F.right) :=
    ((h.sol.solution.good.cont .direct n d).norm.add
      (h.sol.solution.good.cont .reflected n d).norm).mul (hr.pow d)
  exact (continuousOn_const (c := 1+|(n:ℝ)|)).mul
    (continuousOn_finsetSum (Finset.range (bigDegree b η+1)) (fun d _ => hc d))

lemma continuous : ContinuousOn (totalJet b η F J) (triangle a F.left F.right) := by
  obtain ⟨_,hp,hm⟩ := h.major
  unfold totalJet
  exact real_series (f := fun z => jetMass (bigDegree b η) (F.rad b η z.re) (J z)) h.coordinate hp hm

lemma bound (hz : z ∈ triangle a F.left F.right) (ht : totalJet b η F J z ≤ A) :
    JetBound (bigDegree b η) (F.rad b η z.re) A (J z) := by
  obtain ⟨_,hp,hm⟩ := h.major
  exact ⟨short_iff.mp (h.sol.solution.short _ hz),hp.of_norm_bounded (fun n => hm n z hz),ht⟩

lemma extend (h₀ : Starts a b η F J A) (ha : A < 1)
    (h₁ : ∀ t ∈ Icc F.left F.right, Slice a b η χ χ₀ B X F G J W t →
      ∀ z ∈ slab a F.left F.right t, totalJet b η F J z < 1) :
    Slice a b η χ χ₀ B X F G J W F.right := by
  have hw (z) (hz : z ∈ wall a F.left F.right) : totalJet b η F J z < 1 := by
    rw [totalJet,hz.2]
    exact (h₀ z hz).2.2.trans_lt ha
  have hh := continuation h.room.valid h.continuous hw (fun t ht hq =>
    h₁ t ht ⟨h,fun z hz => h.bound hz.1 (hq z hz)⟩)
  exact ⟨h,fun z hz => h.bound hz.1 (hh z hz.1).le⟩
end Construction

end Growth
end DelayedHopf

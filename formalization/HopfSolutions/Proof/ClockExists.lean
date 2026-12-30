module

public import HopfSolutions.Proof.Speed

/-! Attainment and uniform bounds for the earliest finite arrival, without choosing a limiting lattice phase. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Clock


variable {a : Data} {η : ℝ}

lemma S_envelope (a : Data) (η : ℝ) :
    ∃ X, (envelope .peak (Cwave a η))^2 ≤ S a η X := by
  obtain ⟨X,hX,_⟩ := Band.peak_attained (C_cont a η)
  refine ⟨X,?_⟩
  rw [hX]
  linarith [(S_bounds a η X).1,sq_nonneg (‖Cwave a η .plus X‖ - ‖Cwave a η .minus X‖)]

lemma S_large (ha : a.Valid) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ X, IsMaxOn (S a η) univ X ∧ S a η X ∈ Icc l u := by
  obtain ⟨b,hb,hl⟩ := Band.B_lower ha 1
  obtain ⟨B,hB,hu⟩ := Band.B_upper ha 1
  refine ⟨b^2,3*B^2,by positivity,by positivity,?_⟩
  filter_upwards [hl,hu,slow_interval ha 1] with η hh hg h0
  obtain ⟨X,_,hX⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (S_cont a η).continuousOn
  obtain ⟨Y,hY⟩ := S_envelope a η
  have hh' := hh .peak 0 h0
  have hg' := hg .peak 0 h0
  rw [Band.B_zero] at hh' hg'
  refine ⟨X,hX,(pow_le_pow_left₀ hb.le hh' 2).trans (hY.trans (hX (mem_univ Y))),?_⟩
  obtain ⟨_,_,hd⟩ := Band.peak_attained (C_cont a η)
  have h := (hd X).trans hg'
  have hs := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
  linarith [(S_bounds a η X).2,mul_nonneg (norm_nonneg (Cwave a η .plus X))
    (norm_nonneg (Cwave a η .minus X))]

lemma isLeast_of_max (ha : a.Valid) {X : Space} (hm : IsMaxOn (S a η) univ X)
    (hp : 0 < S a η X) : IsLeast (times a η) (value a (S a η X)) := by
  refine ⟨⟨X,arrival_eq hp⟩,?_⟩
  rintro t ⟨Y,hY⟩
  have hy' : 0 < S a η Y :=
    (div_pos (mul_pos zero_lt_two ha.M_pos) (Real.exp_pos _)).trans_le
      ((arrival_le ha η t Y).mp hY.le)
  rw [arrival_eq hy'] at hY
  rw [← WithTop.coe_eq_coe.mp hY]
  exact value_anti ha hy' (hm (mem_univ Y))

theorem clockExists (ha : a.Valid) : ClockExists a := by
  obtain ⟨l,u,hl,hu,h⟩ := S_large ha
  refine ⟨|value a u| + |value a l| + 1,by positivity,?_⟩
  filter_upwards [h,Band.N_bound ha] with η he hn
  obtain ⟨X,hm,hx⟩ := he
  have hp := hl.trans_le hx.1
  have hs := isLeast_of_max ha hm hp
  have hv : tStar a η = value a (S a η X) := hs.csInf_eq
  rw [hv]
  refine ⟨hn.2.1,hs,abs_le.mpr ?_,fun h => (closed_sublevel ha _ _).measurableSet⟩
  constructor <;> linarith [value_anti ha hl hx.1,value_anti ha hp hx.2,
    neg_le_abs (value a u), le_abs_self (value a l),
    abs_nonneg (value a l),abs_nonneg (value a u)]

lemma sublevel_iff (a : Data) (η h : ℝ) (X : Space) :
    X ∈ sublevel a η h ↔ arrival a η X ≠ ⊤ ∧ gap a η X ≤ h := by
  unfold sublevel gap tx
  simp only [mem_ofPred_eq]
  cases arrival a η X with
  | top => simp
  | coe y => rw [WithTop.coe_le_coe]; simp [add_comm]

lemma gap_nonneg (hm : IsLeast (times a η) (tStar a η)) {X : Space}
    (hx : arrival a η X ≠ ⊤) : 0 ≤ gap a η X := by
  unfold gap
  apply sub_nonneg.mpr
  apply hm.2
  exact ⟨X,by unfold tx; cases h : arrival a η X with
    | top => exact (hx h).elim
    | coe y => simp⟩

lemma sublevel_mono (a : Data) (η : ℝ) : Monotone (sublevel a η) := by
  intro h k hk X hx
  exact le_trans hx (WithTop.coe_le_coe.mpr (add_le_add_right hk _))

lemma cdf_mono (a : Data) (η : ℝ) : Monotone (cdf a η) := by
  intro h k hk
  exact measureReal_mono (sublevel_mono a η hk)

lemma cdf_neg (hm : IsLeast (times a η) (tStar a η)) {h : ℝ} (hh : h < 0) :
    cdf a η h = 0 := by
  have he : sublevel a η h = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hX
    obtain ⟨hx,hg⟩ := (sublevel_iff a η h X).mp hX
    exact hh.not_ge ((gap_nonneg hm hx).trans hg)
  rw [cdf,he,measureReal_empty]

end Clock
end DelayedHopf

module

public import HopfSolutions.Proof.CubicScales

/-! Converting a trial error envelope into the two simultaneous estimates needed for the cubic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Cells
variable {a : Data} {η B e h r C D b R χ : ℝ} {U : Pair} {t : ℂ} {u : Trace}

def Trial (a : Data) (η b R : ℝ) (U : Pair) (u : Trace) (t : ℂ) :=
  Blend (lowWeight a) (E a η b) (difference a η U u t)
    (R*η*s η) (η*control a R t*W a t)

lemma seed_trial (a : Data) (he : 0 < η) (b : ℝ) (hR : 0 < R) (U : Pair) (t : ℂ) :
    Trial a η b R U (seed a η U) t := by
  intro j
  rw [difference,sub_self,norm_zero]
  have := low_pos a j
  have := E_pos a η b j
  have := s_pos he
  have := W_pos a t
  have := control_pos a hR t
  positivity

def size (a : Data) (B r C D : ℝ) :=
  max (D+1) (max (2*carrierCost r C + (1+2*seedCost r C D))
    ((1+seedCost r C D)*(profile a B*duration a B)))

lemma size_pos (a : Data) (B r C : ℝ) (hd : 0 < D) : 0 < size a B r C D :=
  lt_max_of_lt_left (by positivity)

lemma preliminary (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (hR : 1 ≤ R) (hs : η*largest a B R ≤ 1)
    (ht : t ∈ region a η B e) : R*η ≤ 1 ∧ η*control a R t ≤ 1 := by
  have h := zero_le_one.trans hR
  have hh := (mul_le_mul_of_nonneg_left (control_le ha h ht) he.1.le).trans hs
  exact ⟨(mul_comm R η).le.trans
    ((mul_le_mul_of_nonneg_left (min_control a h t) he.1.le).trans hh),hh⟩

lemma trade_error (ha : a.Valid) (hB : 0 < B) (he : η ∈ Ioc 0 1)
    (hR : 1 ≤ R) (hs : η*largest a B R ≤ 1) (hv : η*‖t‖ ≤ 1)
    (ht : t ∈ region a η B e) {A : ℝ} (hA : 0 < A) :
    η*control a R t*W a t + A*(1+‖t‖)*η*W a t ≤ (1+2*A)*W a t ∧
    η*control a R t*W a t + A*(1+‖t‖)*η*W a t ≤
      (1+A)*(profile a B*duration a B)*delta a η R t := by
  have h₁ := (preliminary ha he hR hs ht).2
  have hw := W_pos a t
  have hc := hR.trans (min_control a (zero_le_one.trans hR) t)
  constructor
  · have h2 : (1+‖t‖)*η ≤ 2 := by linarith [he.2]
    linarith only [mul_le_mul_of_nonneg_right h₁ hw.le,
      mul_le_mul_of_nonneg_left h2 (mul_pos hA hw).le]
  have he' := he.1
  have hcp := zero_lt_one.trans_le hc
  have ht' := pace_trade ha hB ht
  have hn : (1+‖t‖)*W a t ≤ control a R t*(profile a B*duration a B*pace a t) :=
    ht'.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ (1+‖t‖)*W a t).trans ht') hc)
  unfold delta
  linarith only [mul_le_mul_of_nonneg_left hn (mul_pos hA he').le,
    mul_le_mul_of_nonneg_left (trade ha hB ht) (mul_pos he' hcp).le]

lemma comparison (ha : a.Valid) (hB : 0 < B)
    (hc : CarrierData a η χ h r C U) (hd : LinearData a η B r D)
    (hs : strong a η r) (hx : e ≤ tStar a η-h) (ht : t ∈ region a η B e)
    (hb : b ∈ Icc 0 r) (hR : 1 ≤ R) (hg : η*largest a B R ≤ 1) (hv : η*‖t‖ ≤ 1)
    (hu : Trial a η b R U u t) :
    Contrast (lowWeight a) (E a η b) (s η) (W a t) (min (W a t) (delta a η R t))
      (size a B r C D) (scaled a η u t) (pure a η U t) := by
  let A := seedCost r C D
  let M := size a B r C D
  have hA := seedCost_pos hc.width hc.pos hd.pos
  have hK := carrierCost_pos hc.width hc.pos
  have hf := hc.pure_bound (ht.2.1.trans hx) hb
  have h₁ : D+1 ≤ M := le_max_left ..
  have h₂ : 2*carrierCost r C + (1+2*A) ≤ M := (le_max_left ..).trans (le_max_right ..)
  have h₃ : (1+A)*(profile a B*duration a B) ≤ M := (le_max_right ..).trans (le_max_right ..)
  have he := hc.small.1
  have H := (preliminary ha hc.small hR hg ht).1
  have hw := W_pos a t
  have hS := s_pos he
  have hT := s_delta ha hc.small hR ht
  have h₀ : (R*η*s η + D*s η) ≤ M*s η := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hS.le,mul_le_mul_of_nonneg_right H hS.le]
  obtain ⟨h₄,h₅⟩ := trade_error ha hB hc.small hR hg hv ht hA
  have hw₁ := (hS.le.trans hT)
  have h₆ := mul_le_mul_of_nonneg_right h₃ hw₁
  have hm : 2*carrierCost r C ≤ M := by unfold A at *; linarith
  have hh (j) :
      ‖scaled a η u t j - pure a η U t j‖ ≤ M*s η*lowWeight a j +
        (η*control a R t*W a t + A*(1+‖t‖)*η*W a t)*E a η b j := by
    have h := norm_add_le_of_le (hu j) (seed_error hc hd hs hx ht hb j)
    rw [difference,sub_add_sub_cancel] at h
    apply h.trans
    unfold A
    linarith only [mul_le_mul_of_nonneg_right h₀ (low_pos a j).le]
  refine ⟨size_pos a B r C hd.pos,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · have h := norm_add_le_of_le (hh j) (hf j)
    rw [sub_add_cancel] at h
    apply h.trans
    have hh' : η*control a R t*W a t + A*(1+‖t‖)*η*W a t + 2*carrierCost r C*W a t ≤
        M*W a t := by
      unfold A at *
      linarith only [h₄,mul_le_mul_of_nonneg_right h₂ hw.le]
    change _ ≤ M*s η*_ + M*W a t*_
    linarith only [mul_le_mul_of_nonneg_right hh' (E_pos a η b j).le]
  · rw [zero_mul,zero_add]
    exact (hf j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hw.le)
      (E_pos ..).le)
  apply (hh j).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (E_pos ..).le
  rcases le_total (W a t) (delta a η R t) with h|h
  · rw [min_eq_left h]
    exact h₄.trans (mul_le_mul_of_nonneg_right (by unfold M A at *; linarith) hw.le)
  rw [min_eq_right h]
  exact h₅.trans h₆

end Late
end DelayedHopf

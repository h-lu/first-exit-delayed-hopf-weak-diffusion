module

public import HopfSolutions.Proof.TwoCarriers

/-! A common spatial width for the exact carrier pair, both complex continuations and the cubic terms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Cells
variable {a : Data} {η χ h r C b p B e : ℝ} {U : Pair} {t : ℂ}

structure CarrierData (a : Data) (η χ h r C : ℝ) (U : Pair) : Prop where
  width : 0 < r
  pos : 0 < C
  small : η ∈ Ioc 0 1
  site : 0 < N a η
  phase : |χ| ≤ 1
  analytic : Smooth a η h U
  restrict : ∀ A, CarrierPair a η χ A → ∀ i (x : ℝ), x ≤ tStar a η-h → ∀ X, U i x X = A i x X
  bound : ∀ t : ℂ, t.re ≤ tStar a η-h → ∀ i m,
    ‖mode U i t m‖ ≤ C*W a t*Initial.decay (8*r) m ∧
    ‖DiskFlow.correction a η U i m t‖ ≤ C*W a t*Real.exp (2*a.M*t.re)*Initial.decay (8*r) m
  cube : ∀ t : ℂ, t.re ≤ tStar a η-h → ∀ i j l m,
    ‖coeff m (tri U i j l t)‖ ≤ C*(W a t)^3*Initial.decay (8*r) m
  approx : ∀ {S : Set ℂ}, IsCompact S → ∀ {v}, Approximable S v →
    (∀ z ∈ S, (v z).re ≤ tStar a η-h) → ∀ i m, Approximable S (DiskFlow.correction a η U i m ∘ v)
  ode : ∀ t ∈ half a η h, ∀ i m,
    HasDerivAt (DiskFlow.correction a η U i m)
      (a.lam * DiskFlow.correction a η U i m t - beta χ * coeff m (fundamental U i t)) t

lemma carrier_data (ha : a.Valid) (hh : 0 < h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ 1 →
      CarrierData a η χ h r C (wave a η χ) := by
  obtain ⟨r,C,hr,hC,he⟩ := estimates ha hh
  obtain ⟨v,D,hv,hD,hg⟩ := cubics ha hh
  let u := min r v/8
  have h₁ : 8*u ≤ r := by unfold u; linarith [min_le_left r v]
  have h₂ : 8*u ≤ v := by unfold u; linarith [min_le_right r v]
  refine ⟨u,max C D,by unfold u; positivity,lt_max_of_lt_left hC,?_⟩
  filter_upwards [he,hg,eta_small,Band.N_bound ha] with η hu hf hs hn χ hc
  have ht := hu χ hc
  refine ⟨by unfold u; positivity,lt_max_of_lt_left hC,⟨hs.1,hs.2.1⟩,hn.2.1,hc,
    ht.analytic,ht.restrict,?_,?_,ht.approx,ht.ode⟩
  · intro t h i m
    have hq := ht.bound t h i m
    have hp := Initial.size_pos a t
    have hw := W_pos a t
    have hd := Initial.decay_pos r m
    have hle := mul_le_mul (le_max_left C D) (size_W ha t) hp.le (le_max_of_le_left hC.le)
    exact ⟨hq.1.trans (mul_le_mul hle (decay_mono h₁ _) hd.le (by positivity)),
      hq.2.trans (mul_le_mul (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
        (decay_mono h₁ _) hd.le (by positivity))⟩
  intro t h i j l m
  have hw := W_pos a t
  exact (hf χ hc t h i j l m).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (decay_mono h₂ _) (Initial.decay_pos ..).le (by positivity))

def carrierCost (r C : ℝ) := C*embed (2*r)
lemma carrierCost_pos (hr : 0 < r) (hc : 0 < C) : 0 < carrierCost r C :=
  mul_pos hc (embed_pos (mul_pos zero_lt_two hr))

namespace CarrierData
variable (u : CarrierData a η χ h r C U)
include u

lemma component (ht : t.re ≤ tStar a η-h) (hb : b ∈ Icc 0 r) (i : Side) (j : ℤ) :
    ‖mode U i t (j-shift a η i)‖ ≤ carrierCost r C*W a t*E a η b j := by
  have hc := u.pos
  have hw := W_pos a t
  apply (u.bound _ ht i _).1.trans
  exact (mul_le_mul_of_nonneg_left (shifted u.site u.width hb
    (show 2*r ≤ 8*r by linarith [u.width]) i j) (by positivity : 0 ≤ C*W a t)).trans_eq
      (by unfold carrierCost; ring)

lemma pure_bound (ht : t.re ≤ tStar a η-h) (hb : b ∈ Icc 0 r) (j : ℤ) :
    ‖pure a η U t j‖ ≤ 2*carrierCost r C*W a t*E a η b j := by
  rw [pure_eq _ _ _ .plus]
  exact (norm_add_le_of_le (u.component ht hb .plus j) (u.component ht hb Side.plus.other j)).trans_eq (by ring)

lemma pure_sum (ht : t.re ≤ tStar a η-h) : Summable (pure a η U t) :=
  ((E_cover u.site u.width.le).sum.mul_left (2*carrierCost r C*W a t)).of_norm_bounded
    (u.pure_bound ht ⟨u.width.le,le_rfl⟩)

end CarrierData


lemma CarrierData.shrink (u : CarrierData a η χ h r C U) (hp : 0 < p) (hr : p ≤ r) :
    CarrierData a η χ h p C U := by
  refine ⟨hp,u.pos,u.small,u.site,u.phase,u.analytic,u.restrict,?_,?_,u.approx,u.ode⟩
  · intro t ht i m
    have he := u.bound _ ht i m
    have hc := u.pos
    have hw := W_pos a t
    have hh := decay_mono (show 8*p ≤ 8*r by linarith) m
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_left hh (by positivity)),
      he.2.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩
  intro t ht i j l m
  have hc := u.pos
  have hw := W_pos a t
  exact (u.cube _ ht i j l m).trans (mul_le_mul_of_nonneg_left
    (decay_mono (by linarith) m) (by positivity))

end Late
end DelayedHopf

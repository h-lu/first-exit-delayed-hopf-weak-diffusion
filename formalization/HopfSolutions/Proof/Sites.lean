module

public import HopfSolutions.Proof.Weight
public import HopfSolutions.Proof.ModeError

/-! A single filter for all nonnegative frequencies and every carrier time up to a fixed distance beyond the linear center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


lemma odd_distance (x : ℝ) : |(oddNear x : ℝ) - x| ≤ 1 := by
  unfold oddNear
  push_cast
  exact abs_le.mpr ⟨by linarith [Int.le_ceil (x/2)], by linarith [Int.ceil_lt_add_one (x/2)]⟩

lemma N_odd (a : Data) (η : ℝ) : Odd (N a η) := by
  unfold N oddNear
  exact ⟨⌈k₀ a η / 2⌉ - 1, by ring⟩

lemma eta_tendsto : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  nhdsWithin_le_nhds

lemma eta_small : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 ∧ 1 ≤ L η ∧ η * L η ≤ 1 :=
  (eventually_mem_nhdsWithin.and
    ((eta_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      ((tendsto_L.eventually (eventually_ge_atTop 1)).and
        (tendsto_eta_L.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))))))

lemma linCenter_large {a : Data} (ha : a.Valid) :
    Tendsto (linCenter a) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_L.atTop_div_const (by linarith [ha.M_pos])

namespace Band

structure Site where
  η : ℝ
  t : ℝ
  j : ℤ

def run (a : Data) (C : ℝ) : Filter Site :=
  comap Site.η (𝓝[>] (0 : ℝ)) ⊓
    𝓟 {x | x.t ∈ Icc 0 (linCenter a x.η + C) ∧ 0 ≤ x.j}

def m (a : Data) (x : Site) : ℝ := (x.j : ℝ) - N a x.η
def δ (x : Site) : ℝ := x.η * L x.η
def k (a : Data) (η : ℝ) := Real.sqrt (1 - a.p * a.M * η)
def α (a : Data) (η : ℝ) := a.p * a.M / (1 + k a η)
def y (a : Data) (x : Site) := Real.sqrt a.D * ((x.j : ℝ) - k₀ a x.η)
def v (a : Data) (x : Site) := Real.sqrt a.D * x.η ^ 2 * (x.j : ℝ)
def w (a : Data) (x : Site) := -(v a x + k a x.η) * y a x
def R (x : Site) := (x.η ^ 2 * (1 + (x.j : ℝ)))⁻¹
def hlog (a : Data) (x : Site) := 15 / (2 * a.M) * L x.η + x.t
def shift (a : Data) (x : Site) := -(a.p * a.H ^ 2 / 4) + x.η * hlog a x
def tilt (a : Data) (x : Site) := a.p * w a x + shift a x

variable {a : Data} {C : ℝ}

lemma uniform {P : Site → Prop} :
    (∀ᶠ x in run a C, P x) ↔ ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc 0 (linCenter a η + C), ∀ j : ℤ, 0 ≤ j → P ⟨η,t,j⟩ := by
  rw [run, eventually_inf_principal, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun η => ?_)
  exact ⟨fun H t ht j hj => H ⟨η,t,j⟩ rfl ⟨ht,hj⟩,
    fun H x hx hy => H x.t (by rw [←hx]; exact hy.1) x.j hy.2 |>
      (fun e => by subst η; exact e)⟩

lemma at_scale (a : Data) (C : ℝ) : Tendsto Site.η (run a C) (𝓝[>] (0 : ℝ)) :=
  tendsto_comap.mono_left inf_le_left

lemma in_range (a : Data) (C : ℝ) :
    ∀ᶠ x in run a C, x.t ∈ Icc 0 (linCenter a x.η + C) ∧ 0 ≤ x.j :=
  uniform.mpr <| Eventually.of_forall fun _ _ h _ e => ⟨h,e⟩

lemma k_lim (a : Data) : Tendsto (k a) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  unfold k
  simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (eta_tendsto.const_mul (a.p * a.M))).sqrt

lemma k_small (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 / 2 ≤ k a η ∧ k a η ≤ 1 ∧ k a η ^ 2 = 1 - a.p * a.M * η ∧
      k a η = 1 - η * α a η ∧ 0 ≤ α a η ∧ α a η ≤ a.p * a.M := by
  have hp := mul_pos ha.p_pos ha.M_pos
  filter_upwards [eta_small,
    (k_lim a).eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    (eta_tendsto.const_mul (a.p*a.M)).eventually (ge_mem_nhds
      (by simp : a.p*a.M*0 < (1:ℝ)))] with η hη hk hs
  have h2 : k a η ^ 2 = 1 - a.p*a.M*η := Real.sq_sqrt (sub_nonneg.mpr hs)
  have hp' : 0 < 1 + k a η := by linarith
  refine ⟨hk, Real.sqrt_le_one.mpr (sub_le_self _ (mul_pos hp hη.1).le),h2,?_,?_,?_⟩
  · unfold α
    field_simp
    linarith
  · exact (div_pos hp hp').le
  · exact div_le_self hp.le (by linarith)

lemma center_eq (ha : a.Valid) {η : ℝ} (hη : 0 < η) :
    Real.sqrt a.D * η ^ 2 * k₀ a η = k a η := by
  have := Real.sqrt_pos.mpr ha.D_pos
  change _ * (k a η / _) = _
  field_simp

lemma N_bound (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 / 4 ≤ Real.sqrt a.D * η ^ 2 * (N a η : ℝ) ∧
      0 < N a η ∧ (N a η : ℝ)⁻¹ ≤ 4 * Real.sqrt a.D * η ^ 2 := by
  have hd := Real.sqrt_pos.mpr ha.D_pos
  have hc : Tendsto (fun η : ℝ => Real.sqrt a.D * η ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.pow 2).const_mul (Real.sqrt a.D)
  filter_upwards [eta_small, k_small ha, hc.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with η he hk hs
  have hd' : 0 < Real.sqrt a.D * η ^ 2 := mul_pos hd (pow_pos he.1 _)
  have ho : |(N a η : ℝ) - k₀ a η| ≤ 1 := odd_distance _
  have hn : 1 / 4 ≤ Real.sqrt a.D * η ^ 2 * (N a η : ℝ) := by
    linarith [hk.1, center_eq ha he.1,
      mul_le_mul_of_nonneg_left (abs_le.mp ho).1 hd'.le]
  have hn' : 0 < (N a η : ℝ) := pos_of_mul_pos_right (by linarith : 0 <
    Real.sqrt a.D * η ^ 2 * (N a η : ℝ)) hd'.le
  refine ⟨hn,by exact_mod_cast hn',?_⟩
  rw [inv_le_iff_one_le_mul₀ hn']
  linarith

lemma v_eq (ha : a.Valid) {x : Site} (he : 0 < x.η) :
    v a x = k a x.η + x.η ^ 2 * y a x := by
  unfold v y
  linear_combination center_eq ha he

lemma omega_eq (ha : a.Valid) {x : Site} (he : 0 < x.η)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η) :
    omega a x.η x.j = a.p * a.M * x.η + x.η ^ 2 * w a x := by
  have hv : v a x ^ 2 = a.D * eps x.η * (x.j : ℝ)^2 := by
    unfold v eps
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.D_pos.le]
    ring
  unfold omega w
  linear_combination hv - hk - (v a x + k a x.η) * (v_eq ha he)

end Band
end DelayedHopf

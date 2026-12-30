module

public import HopfSolutions.Proof.HeatMode
public import Mathlib.Topology.MetricSpace.Contracting

/-! The integral map on continuous paths, conjugated by a positive exponential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Heat


open scoped NNReal

variable {a : Data} {η k : ℝ} {F G : Trajectory} {H : Profile → Profile} {C : ℝ≥0}

lemma apply_sub (ha : a.Valid) (hη : 0 < η) (hc : Continuous F) (hd : Continuous G)
    {s : ℝ} (hs : s ∈ a.window) :
    apply a η F s - apply a η G s = apply a η (F-G) s := by
  have hu := (synth_sum (mode_summable ha hη hc hs)).sub (synth_sum (mode_summable ha hη hd hs))
  exact hu.unique ((synth_sum (mode_summable ha hη (hc.sub hd) hs)).congr_fun
    fun j => by rw [mode_sub hc hd,sub_smul])

lemma apply_congr (h : EqOn F G a.window) (η : ℝ) :
    EqOn (apply a η F) (apply a η G) a.window := by
  intro s hs
  unfold apply
  congr 1
  funext j
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  dsimp only
  rw [h (Icc_subset_Icc_right hs.2 hr)]

scoped instance windowCompact (d : Data) : CompactSpace ↥d.window := by
  unfold Data.window
  infer_instance

abbrev Paths (a : Data) := C(↥a.window, Profile)

def decode (ha : a.Valid) (b : ℝ) (u : Paths a) : Trajectory :=
  fun s => (scale b s)⁻¹ • u (projIcc _ _ ha.start_mem.2 s)

def encode (a : Data) (b : ℝ) (u : Trajectory) (hu : ContinuousOn u a.window) :
    Paths a := ⟨fun x => scale b x.val • u x.val,
      (show Continuous (fun x : ↥a.window => scale b x.val) by unfold scale; fun_prop).smul
        hu.domRestrict⟩

lemma decode_cont (ha : a.Valid) (b : ℝ) (u : Paths a) : Continuous (decode ha b u) := by
  have h : Continuous (scale b) := by unfold scale; fun_prop
  exact (h.inv₀ (fun x => (scale_pos b x).ne')).smul (u.continuous.comp continuous_projIcc)

lemma decode_encode (ha : a.Valid) (b : ℝ) (hu : ContinuousOn F a.window) :
    EqOn (decode ha b (encode a b F hu)) F a.window := by
  intro s hs
  rw [decode,projIcc_of_mem _ hs]
  exact inv_smul_smul₀ (scale_pos b s).ne' _

lemma encode_decode (ha : a.Valid) (b : ℝ) (u : Paths a) :
    encode a b _ (decode_cont ha b u).continuousOn = u := by
  ext1 x
  change scale b x.val • decode ha b u x.val = _
  rw [decode,projIcc_of_mem _ x.property,smul_inv_smul₀ (scale_pos b x.val).ne']
  rfl

def transform (ha : a.Valid) (hη : 0 < η) (hH : LipschitzWith C H) (k : ℝ)
    (u : Paths a) : Paths a :=
  encode a (slope a η k) _ (continuousOn_apply ha hη
    (hH.continuous.comp (decode_cont ha (slope a η k) u)))

lemma transform_le (ha : a.Valid) (hη : 0 < η) (hH : LipschitzWith C H) (hk : 0 < k)
    (u v : Paths a) :
    ‖transform ha hη hH k u - transform ha hη hH k v‖ ≤
      (∑' j, rho a k j) * (C * ‖u-v‖) := by
  let b := slope a η k
  let U := H ∘ decode ha b u
  let V := H ∘ decode ha b v
  have hc := hH.continuous.comp (decode_cont ha b u)
  have hd := hH.continuous.comp (decode_cont ha b v)
  have hr : 0 ≤ ∑' j, rho a k j := tsum_nonneg fun j => (rho_pos ha hk j).le
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖scale b x.val • apply a η U x.val - scale b x.val • apply a η V x.val‖ ≤ _
  rw [← smul_sub,apply_sub ha hη hc hd x.property,norm_smul,Real.norm_of_nonneg (scale_pos _ _).le]
  refine apply_weight ha hη hk x.property ?_
  intro r _
  have hs := hH.dist_le_mul (decode ha b u r) (decode ha b v r)
  rw [dist_eq_norm,dist_eq_norm] at hs
  refine (mul_le_mul_of_nonneg_left hs (scale_pos b r).le).trans ?_
  rw [decode,decode,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (scale_pos _ _)).le,
    mul_left_comm,← mul_assoc (scale b r),mul_inv_cancel₀ (scale_pos b r).ne',one_mul]
  exact mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm _) C.coe_nonneg


lemma contraction (ha : a.Valid) (hη : 0 < η) (hH : LipschitzWith C H) :
    ∃ k : ℝ, ∃ q : ℝ≥0, ContractingWith q (transform ha hη hH k) := by
  have ht := (rho_zero ha).mul_const (C:ℝ)
  rw [zero_mul] at ht
  obtain ⟨k,hk,hq⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_const zero_lt_one)).exists
  have hr : 0 ≤ ∑' j, rho a k j := tsum_nonneg fun j => (rho_pos ha hk j).le
  refine ⟨k,⟨_,mul_nonneg hr C.coe_nonneg⟩,hq,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  exact (transform_le ha hη hH hk u v).trans_eq (mul_assoc _ _ _).symm

def Sol (a : Data) (η : ℝ) (H : Profile → Profile) (u : Trajectory) : Prop :=
  Continuous u ∧ EqOn u (apply a η (H ∘ u)) a.window

theorem solve (ha : a.Valid) (hη : 0 < η) (hH : LipschitzWith C H) :
    ∃ u, Sol a η H u ∧ ∀ v, Sol a η H v → EqOn u v a.window := by
  obtain ⟨k,q,hq⟩ := contraction ha hη hH
  let b := slope a η k
  let x := ContractingWith.fixedPoint _ hq
  have hx : transform ha hη hH k x = x := hq.fixedPoint_isFixedPt
  let u := decode ha b x
  have hu : Continuous u := decode_cont _ _ _
  refine ⟨u,⟨hu,?_⟩,?_⟩
  · have ht := decode_encode ha b (continuousOn_apply ha hη (hH.continuous.comp hu))
    change EqOn (decode ha b (transform ha hη hH k x)) _ _ at ht
    rwa [hx] at ht
  intro v hv
  let y := encode a b v hv.1.continuousOn
  have he : EqOn (decode ha b y) v a.window := decode_encode ha b hv.1.continuousOn
  have hy : Function.IsFixedPt (transform ha hη hH k) y := by
    ext1 s
    have hh : EqOn (H ∘ decode ha b y) (H ∘ v) a.window :=
      fun _ ht => congrArg H (he ht)
    change scale b s.val • apply a η (H ∘ decode ha b y) s.val = scale b s.val • v s.val
    rw [apply_congr hh η s.property,← hv.2 s.property]
  have hxy : y = x := hq.fixedPoint_unique hy
  rwa [hxy] at he

end Heat
end DelayedHopf

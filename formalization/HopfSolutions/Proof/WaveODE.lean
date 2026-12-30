module

public import HopfSolutions.Proof.WaveHolomorphic

/-! The reflected carrier equation in complex time, with both mixed terms recorded separately. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Initial

variable {a : Data} {η h k K B D χ : ℝ} {t : ℂ} {A : Waves}

abbrev Pair := Side → ℂ → Profile

def tri (U : Pair) (i j l : Side) (z : ℂ) :=
  (U i z * star (U j (conj z))) * U l z

def fundamental (U : Pair) (i : Side) (z : ℂ) :=
  tri U i i i z + tri U i i.other i.other z + tri U i.other i.other i z

def driver (a : Data) (χ : ℝ) (U : Pair) (i : Side) (z : ℂ) : Profile :=
  a.lam • U i z + (-beta χ) • fundamental U i z

lemma at_real (a : Data) (χ : ℝ) (U : Pair) (i : Side) (x : ℝ) (X : Space) :
    driver a χ U i x X = a.lam * U i x X - beta χ * U i x X *
      ((‖U i x X‖ ^ 2 + 2 * ‖U i.other x X‖ ^ 2 : ℝ) : ℂ) := by
  simp only [driver,fundamental,tri,Complex.conj_ofReal,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,ContinuousMap.star_apply]
  simp only [← starRingEnd_apply,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

def Smooth (a : Data) (η h : ℝ) (U : Pair) :=
  ∀ i, AnalyticOnNhd ℂ (U i) (half a η h)

variable {U : Pair}

lemma Smooth.pt (hU : Smooth a η h U) (i : Side) (X : Space) :
    AnalyticOnNhd ℂ (fun z => U i z X) (half a η h) :=
  fun z hz => ((ContinuousMap.evalCLM ℂ (M := ℂ) X).analyticAt _).comp (hU i z hz)

lemma Smooth.pt_star (hU : Smooth a η h U) (i : Side) (X : Space) :
    AnalyticOnNhd ℂ (fun z => conj (U i (conj z) X)) (half a η h) := by
  apply DifferentiableOn.analyticOnNhd _ (half_open a η h)
  intro z hz
  exact (differentiableAt_conj_conj_iff.mpr
    ((hU.pt i X (conj z) hz).differentiableAt)).differentiableWithinAt

lemma Smooth.source (hU : Smooth a η h U) (χ : ℝ) (i : Side) (X : Space) :
    AnalyticOnNhd ℂ (fun z => driver a χ U i z X) (half a η h) := by
  have hh (i j l) : AnalyticOnNhd ℂ (fun z => tri U i j l z X) (half a η h) :=
    ((hU.pt i X).mul (hU.pt_star j X)).mul (hU.pt l X)
  exact (analyticOnNhd_const.mul (hU.pt i X)).add
    (analyticOnNhd_const.mul (((hh i i i).add (hh i i.other i.other)).add
      (hh i.other i.other i)))

lemma Smooth.ode (hU : Smooth a η h U) (hA : CarrierPair a η χ A)
    (he : ∀ i (x : ℝ), x ≤ tStar a η-h → ∀ X, U i x X = A i x X)
    (i : Side) (ht : t ∈ half a η h) :
    HasDerivAt (U i) (driver a χ U i t) t := by
  suffices hd : deriv (U i) t = driver a χ U i t by
    rw [← hd]
    exact (hU i t ht).differentiableAt.hasDerivAt
  ext1 X
  have hf : AnalyticOnNhd ℂ (fun z => deriv (U i) z X) (half a η h) :=
    fun z hz => ((ContinuousMap.evalCLM ℂ (M := ℂ) X).analyticAt _).comp ((hU i).deriv z hz)
  let y := tStar a η-h-1
  have hy : y < tStar a η-h := by unfold y; linarith
  apply Theta.real_germ hf (hU.source χ i X)
    (convex_halfSpace_re_lt _).isPreconnected (x := y) hy _ ht
  filter_upwards [gt_mem_nhds hy] with x hx
  have ht' : (x:ℂ) ∈ half a η h := hx
  have hd : HasDerivAt (fun z => U i z X) (deriv (U i) x X) (x:ℂ) :=
    (ContinuousMap.evalCLM ℂ (M := ℂ) X).hasFDerivAt.comp_hasDerivAt _
      (hU i _ ht').differentiableAt.hasDerivAt
  have hf' : HasDerivAt (fun r => A i r X) (deriv (U i) x X) x := by
    apply hd.comp_ofReal.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with r hr
    exact (he i r hr.le X).symm
  rw [at_real,he i x hx.le,he i.other x hx.le]
  exact hf'.unique (((hA i).2 X).2 x)


def mode (U : Pair) (i : Side) (t : ℂ) (m : ℤ) := fourierCoeff (U i t) m
def correction (a : Data) (η : ℝ) (U : Pair) (i : Side) (m : ℤ) (t : ℂ) :=
  fourierCoeff (U i t - free a η i t) m

lemma correction_eq (a : Data) (η : ℝ) (U : Pair) (i : Side) (m : ℤ) (t : ℂ) :
    correction a η U i m t = mode U i t m - fourierCoeff (free a η i t) m := by
  rw [correction,mode,← coeff_apply,map_sub]
  rfl

lemma free_deriv (a : Data) (η : ℝ) (i : Side) (t : ℂ) :
    HasDerivAt (free a η i) (a.lam • free a η i t) t := by
  unfold free
  rw [smul_smul]
  have hh : HasDerivAt (fun z => Complex.exp (a.lam*z))
      (a.lam*Complex.exp (a.lam*t)) t := by
    rw [mul_comm a.lam (Complex.exp _)]
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul a.lam).cexp
  exact hh.smul_const _

lemma correction_deriv {i : Side} (hd : HasDerivAt (U i) (driver a χ U i t) t) (η : ℝ) (m : ℤ) :
    HasDerivAt (correction a η U i m)
      (a.lam * correction a η U i m t -
        beta χ * fourierCoeff (fundamental U i t) m) t := by
  have hh := (coeff m).hasFDerivAt.comp_hasDerivAt t (hd.sub (free_deriv a η i t))
  rw [driver,map_sub,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul] at hh
  convert hh using 1
  · rfl
  rw [correction,← coeff_apply,map_sub,← coeff_apply]
  ring


structure Estimates (a : Data) (η χ h r C : ℝ) (U : Pair) : Prop where
  analytic : Smooth a η h U
  restrict : ∀ A, CarrierPair a η χ A → ∀ i (x : ℝ), x ≤ tStar a η-h → ∀ X, U i x X = A i x X
  bound : ∀ t : ℂ, t.re ≤ tStar a η-h → ∀ i m,
    ‖mode U i t m‖ ≤ C*size a t*decay r m ∧
    ‖correction a η U i m t‖ ≤ C*size a t*Real.exp (2*a.M*t.re)*decay r m
  approx : ∀ {S : Set ℂ}, IsCompact S → ∀ {v}, Approximable S v →
    (∀ z ∈ S, (v z).re ≤ tStar a η-h) → ∀ i m, Approximable S (correction a η U i m ∘ v)
  ode : ∀ t ∈ half a η h, ∀ i m,
    HasDerivAt (correction a η U i m)
      (a.lam * correction a η U i m t - beta χ * fourierCoeff (fundamental U i t) m) t

theorem estimates (ha : a.Valid) (hh : 0 < h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ 1 →
      Estimates a η χ h r C (wave a η χ) := by
  obtain ⟨k,K,B,D,hk,hK,_,_,hb⟩ := buffer_exists ha hh
  let C := max (waveSize K B D) (corrSize a K B D)
  refine ⟨k/2,C,half_pos hk,lt_max_of_lt_left (waveSize_pos hK B D),?_⟩
  filter_upwards [hb] with η b χ hc
  have hf : Smooth a η h (wave a η χ) := b.analytic ha hc
  refine ⟨hf,fun _ hA => b.restriction ha hA,?_,
    fun {_} hs {_} hv ht => b.excess_approx hs hv ht χ,?_⟩
  · intro t ht i m
    have he := b.spectrum ha hc ht i m
    have hd := (decay_pos (k/2) m).le
    have hs := (size_pos a t).le
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left ..) hs) hd),he.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hs)
          (Real.exp_pos _).le) hd)⟩
  exact fun _ ht i m => correction_deriv
    (hf.ode (is_pair ha η χ) (b.restriction ha (is_pair ha η χ)) i ht) η m

end DiskFlow
end DelayedHopf

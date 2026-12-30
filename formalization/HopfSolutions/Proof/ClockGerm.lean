module

public import HopfSolutions.Proof.TimeIdentity
public import Mathlib.Analysis.Analytic.Order

/-! Removing the apparent singularity on P = Q in the analytic continuation of the clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry

lemma log_analytic {z : ℂ} (h : z ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.log z :=
  DifferentiableOn.analyticOnNhd (fun _ hu =>
    (Complex.hasDerivAt_log hu).differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane _ h

def E (z : ℂ) := z+z^2/2 - (1+z)*Complex.log (1+z)
def ψ (z : ℂ) := if z = 0 then 1/6 else E z / z^3

lemma E_analytic {z : ℂ} (h : 1 + z ∈ Complex.slitPlane) : AnalyticAt ℂ E z := by
  have hc : AnalyticAt ℂ (fun z => Complex.log (1+z)) z :=
    (log_analytic h).comp (f := fun z => 1+z) (by fun_prop)
  unfold E
  fun_prop

lemma E_taylor : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ z : ℂ, E z = z^3/6 + z^4*F z := by
  have h0 : 1+(0:ℂ) ∈ Complex.slitPlane := by simp
  have h : ∀ᶠ z : ℂ in 𝓝 0, 1 + z ∈ Complex.slitPlane :=
    (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds h0)
  have h1 : deriv E =ᶠ[𝓝 0] (fun z => z-Complex.log (1+z)) := by
    filter_upwards [h] with z hz
    have hd := (hasDerivAt_id' z).const_add 1
    have he : HasDerivAt E (z-Complex.log (1+z)) z := by
      convert ((hasDerivAt_id' z).add (((hasDerivAt_id' z).pow 2).div_const 2)).sub
        (hd.mul (hd.clog hz)) using 1
      · rfl
      have hn := Complex.slitPlane_ne_zero hz
      field_simp
      ring
    exact he.deriv
  have h2 : deriv (deriv E) =ᶠ[𝓝 0] (fun z => z/(1+z)) := by
    apply h1.deriv.trans
    filter_upwards [h] with z hz
    have hh := ((hasDerivAt_id' z).sub (((hasDerivAt_id' z).const_add 1).clog hz)).deriv
    refine hh.trans ?_
    have hn := Complex.slitPlane_ne_zero hz
    field_simp
    ring
  have h3 : deriv (deriv (deriv E)) 0 = 1 := by
    rw [h2.deriv_eq]
    refine ((hasDerivAt_id' (0:ℂ)).div ((hasDerivAt_id' _).const_add 1)
      (show 1+(0:ℂ) ≠ 0 by norm_num)).deriv.trans ?_
    norm_num
  obtain ⟨F,hF,he⟩ := (E_analytic h0).exists_eq_sum_add_pow_mul 4
  refine ⟨F,hF,?_⟩
  intro z
  have ht := he z
  have he0 : E 0 = 0 := by simp [E]
  have he1 : deriv E 0 = 0 := by simpa using h1.self_of_nhds
  have he2 : deriv (deriv E) 0 = 0 := by simpa using h2.self_of_nhds
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,Nat.factorial,he0,he1,he2,h3] at ht
  rw [ht]

lemma ψ_analytic {z : ℂ} (h : 1+z ∈ Complex.slitPlane) : AnalyticAt ℂ ψ z := by
  by_cases hz : z = 0
  · subst z
    obtain ⟨F,hF,he⟩ := E_taylor
    have ha : AnalyticAt ℂ (fun z => 1/6 + z*F z) 0 := by fun_prop
    apply ha.congr
    filter_upwards with z
    by_cases hu : z = 0
    · simp [hu,ψ]
    rw [ψ,ite_eq_right hu,he]
    field_simp
  apply ((E_analytic h).div (analyticAt_id.pow 3) (pow_ne_zero 3 hz)).congr
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
  simp [ψ,show w ≠ 0 from hw]

def rel (p q : ℂ) := (p-q)/q
def duration (p q : ℂ) := ψ (rel p q) / q
def instant (a : Data) (p q : ℂ) := Complex.log (2*a.M*duration p q) / (2*a.M)

variable {a : Data} {P Q : ℝ}

lemma rel_eq (P : ℝ) (hq : 0 < Q) : 1+rel P Q = ((P/Q:ℝ):ℂ) := by
  rw [rel,Complex.ofReal_div]
  have h := Complex.ofReal_ne_zero.mpr hq.ne'
  field_simp
  ring

lemma duration_eq (hp : 0 < P) (hq : 0 < Q) :
    duration P Q = (blowup P Q : ℂ) := by
  rcases eq_or_ne P Q with he|he
  · subst Q
    rw [Slit.equal_clock hp,duration]
    simp [ψ,rel]
    ring
  have hd : P-Q ≠ 0 := sub_ne_zero.mpr he
  have hn : rel P Q ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne he)) (Complex.ofReal_ne_zero.mpr hq.ne')
  have ht := Theta.real_id hp hq
  rw [duration,ψ,ite_eq_right hn,E,rel_eq P hq,
    ← Complex.ofReal_log (div_pos hp hq).le,rel]
  suffices ((P-Q)/Q + ((P-Q)/Q)^2/2 - P/Q*Real.log (P/Q)) / ((P-Q)/Q)^3 / Q = blowup P Q by
    exact_mod_cast this
  rw [← ht]
  field_simp
  ring

lemma instant_eq (ha : a.Valid) (hp : 0 < P) (hq : 0 < Q) :
    instant a P Q = (Carrier.inv a (blowup P Q) : ℂ) := by
  have ht := Clock.positive hp.le hq.le (add_pos hp hq)
  have h := mul_pos (mul_pos zero_lt_two ha.M_pos) ht
  rw [instant,duration_eq hp hq,Carrier.inv,Complex.ofReal_div,Complex.ofReal_log h.le]
  push_cast
  rfl

def Domain (a : Data) (p q : ℂ) : Prop :=
  p ∈ Complex.slitPlane ∧ q ∈ Complex.slitPlane ∧ 1+rel p q ∈ Complex.slitPlane ∧
  2*a.M*duration p q ∈ Complex.slitPlane

lemma real_mem {x : ℝ} (hx : 0 < x) : (x:ℂ) ∈ Complex.slitPlane := Or.inl hx

lemma domain_real (ha : a.Valid) (hp : 0 < P) (hq : 0 < Q) :
    Domain a P Q := by
  refine ⟨real_mem hp,real_mem hq,?_,?_⟩
  · rw [rel_eq P hq]; exact real_mem (div_pos hp hq)
  rw [duration_eq hp hq]
  have ht := Clock.positive hp.le hq.le (add_pos hp hq)
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
    real_mem (mul_pos (mul_pos zero_lt_two ha.M_pos) ht)

lemma Domain.limit {ι : Type*} {l : Filter ι} {p q : ι → ℂ} {u v : ℂ}
    (h : Domain a u v) (hp : Tendsto p l (𝓝 u)) (hq : Tendsto q l (𝓝 v)) :
    (∀ᶠ k in l, Domain a (p k) (q k)) ∧
      Tendsto (fun k => instant a (p k) (q k)) l (𝓝 (instant a u v)) := by
  have hn := Complex.slitPlane_ne_zero h.2.1
  have hr : Tendsto (fun k => rel (p k) (q k)) l (𝓝 (rel u v)) := (hp.sub hq).div hq hn
  have ht : Tendsto (fun k => duration (p k) (q k)) l (𝓝 (duration u v)) :=
    ((ψ_analytic h.2.2.1).continuousAt.tendsto.comp hr).div hq hn
  have hm := ht.const_mul (2 * a.M : ℂ)
  refine ⟨?_,(hm.clog h.2.2.2).div_const _⟩
  exact (hp.eventually (Complex.isOpen_slitPlane.mem_nhds h.1)).and
    ((hq.eventually (Complex.isOpen_slitPlane.mem_nhds h.2.1)).and
      (((hr.const_add 1).eventually (Complex.isOpen_slitPlane.mem_nhds h.2.2.1)).and
        (hm.eventually (Complex.isOpen_slitPlane.mem_nhds h.2.2.2))))

lemma Domain.analytic {p q : ℂ → ℂ} {z : ℂ}
    (h : Domain a (p z) (q z)) (hp : AnalyticAt ℂ p z) (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (fun w => instant a (p w) (q w)) z := by
  have hn := Complex.slitPlane_ne_zero h.2.1
  have hr : AnalyticAt ℂ (fun w => rel (p w) (q w)) z := (hp.sub hq).div hq hn
  have ht : AnalyticAt ℂ (fun w => duration (p w) (q w)) z :=
    ((ψ_analytic h.2.2.1).comp (f := fun w => rel (p w) (q w)) hr).div hq hn
  have hm : AnalyticAt ℂ (fun w => 2 * a.M * duration (p w) (q w)) z :=
    analyticAt_const.mul ht
  exact ((log_analytic h.2.2.2).comp (f := fun w => 2 * a.M * duration (p w) (q w)) hm).div_const

end Geometry
end DelayedHopf

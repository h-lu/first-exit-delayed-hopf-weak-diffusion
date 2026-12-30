module

public import HopfSolutions.Proof.FastCubic

/-! Scalar variation of constants at either endpoint of the fast interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}

variable {f g : ℝ → ℂ}

def solve (z c : ℂ) (f : ℝ → ℂ) (s t : ℝ) :=
  Tracks.kernel z t s*c + ∫ x in s..t, Tracks.kernel z t x * f x

@[simp] lemma solve_self (z c f s) : solve z c f s s = c := by simp [solve,Tracks.kernel]

lemma solve_factor (z c : ℂ) (f : ℝ → ℂ) (s t : ℝ) :
    solve z c f s t = Complex.exp (-z*t) *
      (Complex.exp (z*s)*c + ∫ x in s..t, Complex.exp (z*x)*f x) := by
  simp only [solve,Tracks.kernel,Complex.ofReal_sub,mul_add]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  · rw [← mul_assoc,← Complex.exp_add]
    ring_nf
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [← mul_assoc,← Complex.exp_add]
  ring_nf

lemma contiguous (hs : s ∈ Icc x y) (ht : t ∈ Icc x y) : uIcc s t ⊆ Icc x y :=
  uIcc_subset_Icc hs ht

lemma int_deriv (hf : ContinuousOn f (Icc x y)) (hs : s ∈ Icc x y) (ht : t ∈ Icc x y) :
    HasDerivWithinAt (fun v => ∫ u in s..v, f u) (f t) (Icc x y) t := by
  have he (v) (hv : v ∈ Icc x y) : (∫ u in s..v, f u) =
      (∫ u in x..v, f u) - ∫ u in x..s, f u := by
    have hi (w) (hw : w ∈ Icc x y) (v) (hv : v ∈ Icc x y) :=
      (hf.mono (contiguous hw hv)).intervalIntegrable (μ := volume)
    rw [eq_sub_iff_add_eq',intervalIntegral.integral_add_adjacent_intervals
      (hi _ (left_mem_Icc.mpr (hs.1.trans hs.2)) _ hs) (hi _ hs _ hv)]
  exact ((integral_deriv hf ht).sub_const _).congr he (he _ ht)

lemma solve_deriv (hf : ContinuousOn f (Icc x y)) (hs : s ∈ Icc x y)
    (ht : t ∈ Icc x y) (z c : ℂ) :
    HasDerivWithinAt (solve z c f s) (-z*solve z c f s t + f t) (Icc x y) t := by
  have hc : ContinuousOn (fun v : ℝ => Complex.exp (z*v)*f v) (Icc x y) :=
    ContinuousOn.mul (by fun_prop) hf
  have hd := ((((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp).hasDerivWithinAt).mul
    ((int_deriv hc hs ht).const_add (Complex.exp (z*s)*c))
  rw [show solve z c f s = _ from funext (solve_factor z c f s)]
  convert hd using 1
  simp only [Complex.ofReal_one,mul_one]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add,neg_mul z (t:ℂ),
    neg_add_cancel,Complex.exp_zero]
  ring


lemma constant (hd : ∀ v ∈ Icc x y, HasDerivWithinAt f 0 (Icc x y) v)
    (ht : t ∈ Icc x y) : f t = f x := by
  have hc : ContinuousOn f (Icc x t) := fun v hv =>
    (hd v ⟨hv.1,hv.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0:ℂ))
    ht.1 hc (fun v hv => (hd v ⟨hv.1.le,hv.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hv.1 (hv.2.trans_le ht.2))) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using h.symm)

lemma solve_eq (hf : ContinuousOn f (Icc x y)) (hs : s ∈ Icc x y)
    (hg : ∀ v ∈ Icc x y, HasDerivWithinAt g (-z*g v+f v) (Icc x y) v)
    (ht : t ∈ Icc x y) : g t = solve z (g s) f s t := by
  let H (v : ℝ) := Complex.exp (z*v)*(g v - solve z (g s) f s v)
  have hd (v) (hv : v ∈ Icc x y) : HasDerivWithinAt H 0 (Icc x y) v := by
    convert ((((hasDerivAt_id' v).ofReal_comp.const_mul z).cexp).hasDerivWithinAt).mul
      ((hg v hv).sub (solve_deriv hf hs hv z (g s))) using 1
    simp only [Complex.ofReal_one,Pi.sub_apply]
    ring
  have he := (constant hd ht).trans (constant hd hs).symm
  simp only [H,solve_self,sub_self,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _))

lemma solve_sub (hf : ContinuousOn f (Icc x y)) (hg : ContinuousOn g (Icc x y))
    (hs : s ∈ Icc x y) (ht : t ∈ Icc x y) (z v w : ℂ) :
    solve z v f s t - solve z w g s t = solve z (v-w) (f-g) s t := by
  have hi {h : ℝ → ℂ} (hh : ContinuousOn h (Icc x y)) :
      IntervalIntegrable (fun u => Tracks.kernel z t u * h u) volume s t :=
    ContinuousOn.intervalIntegrable (ContinuousOn.mul (by unfold Tracks.kernel; fun_prop)
      (hh.mono (contiguous hs ht)))
  rw [solve,solve,solve,add_sub_add_comm,← intervalIntegral.integral_sub (hi hf) (hi hg)]
  simp only [Pi.sub_apply,mul_sub]

end Fast
end DelayedHopf

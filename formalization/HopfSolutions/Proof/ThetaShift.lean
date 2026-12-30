module

public import HopfSolutions.Proof.PhaseReturn

/-! Vertical translates of the holomorphic intensity and the common positive growth factor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

open Complex (I)
variable {τ b : ℂ} {f : ℂ → ℂ}

def multiplier (τ b : ℂ) (n : ℤ) (z : ℂ) :=
  Complex.exp (-π * I * (n^2 * τ + 2*n*(z+b)))

lemma shift_step (hf : Law τ b f) (z : ℂ) (n : ℤ) :
    (f (z+n*τ) = multiplier τ b n z * f z) ↔
    (f (z+((n+1:ℤ):ℂ)*τ) = multiplier τ b (n+1) z * f z) := by
  have he : z+((n+1:ℤ):ℂ)*τ = z+n*τ+τ := by push_cast; ring
  have hm : multiplier τ b (n+1) z = mult τ b (z+n*τ) * multiplier τ b n z := by
    simp only [multiplier,mult,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,hf.shift,hm,mul_assoc]
  exact (mul_right_inj' (show mult τ b (z+n*τ) ≠ 0 from Complex.exp_ne_zero _)).symm

lemma Law.shift_int (hf : Law τ b f) (n : ℤ) (z : ℂ) :
    f (z+n*τ) = multiplier τ b n z * f z := by
  induction n using Int.induction_on with
  | zero => simp [multiplier]
  | succ n ih => exact (shift_step hf z _).mp ih
  | pred n ih => exact (shift_step hf z _).mpr (by rwa [sub_add_cancel])

def power (f : ℂ → ℂ) (z : ℂ) := f z * conj (f (conj z))
def rise (τ : ℂ) (n : ℤ) := Real.exp (2 * π * (n:ℝ)^2 * τ.im)
def up (τ : ℂ) (n : ℤ) (z : ℂ) := z + n * τ.im * I

lemma power_real (f : ℂ → ℂ) (x : ℝ) : power f x = (‖f x‖^2:ℝ) := by
  simp [power,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma periodic_int (hf : Law τ b f) (m : ℤ) (z : ℂ) : f (z+m) = f z := by
  simpa using hf.period.int_mul m z

lemma vertical (hf : Law τ b f) {n m : ℤ} {r : ℝ} (hr : (n:ℝ)*τ.re = m+r)
    (x : ℝ) : f (up τ n x) = multiplier τ b n (x - n*τ.re) * f (x-r) := by
  have he : up τ n x = (x - n*(τ.re:ℂ)) + n*τ := by
    unfold up
    linear_combination (n:ℂ) * (Complex.re_add_im τ)
  have h1 : (n:ℂ)*τ.re = m + (r:ℂ) := by exact_mod_cast hr
  rw [he,hf.shift_int,h1,show (x:ℂ) - (m + (r:ℂ)) = x-r+((-m:ℤ):ℂ) by push_cast; ring,
    periodic_int hf]

lemma mult_pair (τ b : ℂ) (n : ℤ) (x : ℝ) :
    multiplier τ b n (x - n*τ.re) * conj (multiplier τ b (-n) (x - (-n:ℤ)*τ.re)) =
    rise τ n * Complex.exp (-2*π*I*n*((2*(x+b.re):ℝ):ℂ)) := by
  rw [multiplier,multiplier,← Complex.exp_conj,rise,Complex.ofReal_exp,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  have hτ : τ - conj τ = 2*τ.im*I := by apply Complex.ext <;> simp; ring
  have hb : b + conj b = 2*(b.re:ℂ) := by apply Complex.ext <;> simp; ring
  simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,map_intCast,map_pow,Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  linear_combination -(π:ℂ) * I * n^2 * hτ - 2*(π:ℂ)*I*n * hb -
    2*(π:ℂ)*n^2*τ.im * Complex.I_sq

lemma power_up (hf : Law τ b f) {n m : ℤ} {r : ℝ} (hr : (n:ℝ)*τ.re = m+r)
    (x : ℝ) :
    power f (up τ n x) = rise τ n * (Complex.exp (-2*π*I*n*((2*(x+b.re):ℝ):ℂ)) *
      (f (x-r) * conj (f (x+r)))) := by
  have hm : ((-n:ℤ):ℝ)*τ.re = (-m:ℤ) + (-r:ℝ) := by push_cast; linarith
  have he : conj (up τ n x) = up τ (-n) x := by simp [up]
  rw [power,he,vertical hf hr,vertical hf hm,map_mul,mul_mul_mul_comm,mult_pair,
    mul_assoc,Complex.ofReal_neg,sub_neg_eq_add]

lemma rise_pos (τ : ℂ) (n : ℤ) : 0 < rise τ n := Real.exp_pos _

lemma rise_top (h : 0 < τ.im) {N : ℕ → ℤ} (hn : Tendsto (fun k => (N k:ℝ)) atTop atTop) :
    Tendsto (fun k => rise τ (N k)) atTop atTop := by
  apply Real.tendsto_exp_atTop.comp
  exact (tendsto_mul_const_atTop_of_pos h).mpr
    ((tendsto_const_mul_atTop_of_pos (mul_pos zero_lt_two Real.pi_pos)).mpr
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hn))

lemma returns_neg {N : ℕ → ℤ} {x : ℝ} (hn : Returns N x) :
    Returns (fun k => -N k) x := by
  obtain ⟨r,h,he⟩ := hn
  refine ⟨fun k => -r k,by simpa using h.neg,?_⟩
  intro k
  obtain ⟨m,hm⟩ := he k
  exact ⟨-m,by push_cast; linarith⟩

lemma power_limit (hf : Law τ b f) (x : ℝ) {N : ℕ → ℤ} (hr : Returns N τ.re)
    (hs : Returns N (2*(x+b.re))) :
    Tendsto (fun k => power f (up τ (N k) x) / rise τ (N k)) atTop (𝓝 (power f x)) := by
  obtain ⟨r,ht,he⟩ := hr
  have hu : Tendsto (fun k => (r k:ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have h₁ : Tendsto (fun k => (x:ℂ) - r k) atTop (𝓝 (x:ℂ)) := by
    simpa using hu.const_sub (x:ℂ)
  have h₂ : Tendsto (fun k => (x:ℂ) + r k) atTop (𝓝 (x:ℂ)) := by
    simpa using hu.const_add (x:ℂ)
  have h := (phase_limit hs).mul ((hf.diff.continuous.continuousAt.tendsto.comp h₁).mul
    (continuous_star.continuousAt.tendsto.comp (hf.diff.continuous.continuousAt.tendsto.comp h₂)))
  rw [one_mul] at h
  conv_rhs => rw [power,Complex.conj_ofReal]
  apply h.congr
  intro k
  obtain ⟨m,hm⟩ := he k
  rw [power_up hf hm,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (rise_pos τ _).ne')]
  rfl

lemma both_limits (hf : Law τ b f) (h : 0 < τ.im) (x : ℝ) :
    ∃ (Z : ℕ → ℂ) (D : ℕ → ℝ), (∀ k, 0 < D k) ∧ Tendsto D atTop atTop ∧
      Tendsto (fun k => power f (Z k) / D k) atTop (𝓝 (power f x)) ∧
      Tendsto (fun k => power f (-(Z k)) / D k) atTop (𝓝 (power f (-(x:ℂ)))) := by
  obtain ⟨N,hN,hr,hs,hu⟩ := simultaneous τ.re (2*(x+b.re)) (2*(-x+b.re))
  refine ⟨fun k => up τ (N k) x,fun k => rise τ (N k),fun _ => rise_pos _ _,rise_top h hN,
    power_limit hf x hr hs,?_⟩
  have hh := power_limit hf (-x) (returns_neg hr) (returns_neg hu)
  simpa [up,rise,neg_add,add_comm] using hh

end Theta
end DelayedHopf

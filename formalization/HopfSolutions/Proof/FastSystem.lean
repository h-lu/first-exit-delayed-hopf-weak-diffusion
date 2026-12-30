module

public import HopfSolutions.Proof.FastPropagate

/-! The remaining linear drift, cubic and source after separating the heat multiplier. -/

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

structure System where
  heat : Channel → ℤ → ℂ
  shift : ℝ → Channel → ℤ → ℂ
  first : Channel → ℤ → ℂ
  second : Channel → ℤ → ℂ
  factor : Channel → ℂ
  feed : Jet

namespace System
variable {F : System}

def lin (F : System) (t : ℝ) (P : Jet) : Jet :=
  fun i n => F.shift t i n • P i n + spatial (F.first i n) (F.second i n) (P i n)

def react (F : System) (P : Jet) : Jet :=
  fun i n => F.factor i • P i n

def load (F : System) (t : ℝ) (P : Jet) : Jet :=
  F.lin t P + F.react (cubic P) + F.feed

def step (F : System) (m : ℕ) (T : ℝ) (P : Jet) (U : ℝ → Jet) :=
  propagate m T F.heat P (fun t => F.load t (U t))

def Solves (F : System) (m : ℕ) (T : ℝ) (P : Jet) (U : ℝ → Jet) :=
  Evolution m T F.heat P (fun t => F.load t (U t)) U

lemma lin_sub (F : System) (t P Q) : F.lin t (P-Q) = F.lin t P - F.lin t Q := by
  funext i n d
  simp only [lin,spatial,gradient,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma load_sub (F : System) (t P Q) :
    F.load t P - F.load t Q = F.lin t (P-Q) + F.react (cubic P - cubic Q) := by
  rw [load,load,add_sub_add_right_eq_sub,add_sub_add_comm,lin_sub]
  funext i n d
  simp [react,mul_sub]

lemma load_cont (hf : ∀ i n, ContinuousOn (fun t => F.shift t i n) I) (hr : 0 < r)
    (h : Path I m r A U) : Coherent I (fun t => F.load t (U t)) := by
  intro i n d
  simp only [load,lin,spatial,gradient,react,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (((hf i n).mul (h.cont i n d) |>.add
    ((continuousOn_const.mul (continuousOn_const.mul (h.cont i n _))).add
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.mul
        (h.cont i n _)))))).add
    (continuousOn_const.mul (h.cubic_cont hr i n d))).add continuousOn_const

lemma lin_bound (hr : 0 < r) (hc : 0 ≤ C) (hp : Budget m r A P)
    (hf : ∀ i n, ‖F.shift t i n‖ + loss m r (F.first i n) (F.second i n)/r*m ≤ C*freq n) :
    Control m r (fun _ => 1) (F.lin t P) (C*A) := by
  apply scale_control hp.bound hc
  intro i n
  rw [one_mul,lin,← mul_assoc]
  apply (pnorm_add hr.le _ _ _).trans
  rw [pnorm_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hf i n) (pnorm_nn hr.le _ _))
  rw [add_mul,mul_assoc (_/r)]
  exact add_le_add le_rfl ((spatial_le (hp.cut i n) hr _ _).trans
    (mul_le_mul_of_nonneg_left (moment_le hr.le _ _) (div_nonneg (loss_nn hr _ _ _) hr.le)))

lemma react_bound (hr : 0 ≤ r) (hM : 0 ≤ M) (hf : ∀ i, ‖F.factor i‖ ≤ M)
    (hp : Control m r freq P A) : Control m r (fun _ => 1) (F.react P) (M*A) := by
  apply scale_control hp hM
  intro i n
  rw [react,one_mul,pnorm_scale]
  exact mul_le_mul (hf i) (le_mul_of_one_le_left (pnorm_nn hr m _) (freq_one n))
    (pnorm_nn hr m _) hM

end System

end Fast
end DelayedHopf

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Exceptional diffusion ratios

Section 5 and Appendix B. The response is defined by the normalized Volterra system.
Source is Haibo Lu, *First exit in delayed Hopf bifurcation with weak complex diffusion*.
Statement only. The theorem remains open pending independent semantic review.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-- Angular convolution. Mathlib sums over all integer pairs with j + k = n. -/
def conv (f g : ℤ → ℂ) (n : ℤ) : ℂ :=
  DiscreteConvolution.addRingConvolution f g n

/-! ### The diffusion arc and the exceptional set, (5.11)–(5.19) -/

/-- Integer-indexed, absolutely summable complex sequences. -/
abbrev Modes := ↥(lp (fun _ : ℤ => ℂ) 1)

/-- A sequence depending on the inverse Laplace variable ξ. -/
abbrev Spectrum := ℝ → Modes

/-- Dirichlet(1/2,1/2,1/2) average of the three odd inputs. -/
def triple (A C : Spectrum) (ξ : ℝ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..(1 - t),
    conv (conv (A (t * ξ)) (A (r * ξ))) (C ((1 - t - r) * ξ)) n /
      ((2 * π * Real.sqrt (t * r * (1 - t - r)) : ℝ) : ℂ)

/-- The Fourier multiplier of the limiting linear operator. -/
def symbol (n : ℤ) : ℂ := 1 - (n : ℂ) ^ 2

/-- Leading coefficients at ±1 and ±3 in (5.14) with translation κ = 0.
Use b = 1 for a and b = w for c. -/
def oddStart (w b : ℂ) (ξ : ℝ) (n : ℤ) : ℂ :=
  if |n| = 1 then
    1 + (1 + w) / 96 * ξ * Real.log ξ + (2 * b - 1 - w) / 288 * ξ
  else if |n| = 3 then b * ξ / 24 else 0

/-- Normalization at ξ = 0. The high-mode remainder is in the sum norm. -/
def OddOrigin (w b : ℂ) (A : Spectrum) : Prop :=
  (∀ n, A 0 n = if |n| = 1 then 1 else 0) ∧
  ∃ K > (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
    (∀ n, |n| = 1 → ‖A ξ n - oddStart w b ξ n‖ ≤ K * ξ ^ 2 * (1 + |Real.log ξ| ^ 2)) ∧
    (∑' n : ℤ, if 3 ≤ |n| then ‖A ξ n - oddStart w b ξ n‖ else 0) ≤
      K * ξ ^ 2 * (1 + |Real.log ξ|)

/-- Normalized odd system on the arc. There w ≠ 0. -/
def OddSystem (w : ℂ) (A C : Spectrum) : Prop :=
  ContinuousOn A (Icc 0 1) ∧ ContinuousOn C (Icc 0 1) ∧
  OddOrigin w 1 A ∧ OddOrigin w w C ∧
  (∀ ξ ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, Even n → A ξ n = 0 ∧ C ξ n = 0) ∧
  ∀ ξ ∈ Ioc (0 : ℝ) 1, ∀ n : ℤ, Odd n →
    A ξ n = ξ / (3 * ((ξ : ℂ) - symbol n)) * triple A C ξ n ∧
    C ξ n = w * ξ / (3 * (w * ξ - symbol n)) * triple C A ξ n

/-- Arcsine average of the two sequence inputs in (5.12). -/
def double (A C : Spectrum) (ξ : ℝ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    conv (A (t * ξ)) (C ((1 - t) * ξ)) n / ((π * Real.sqrt (t * (1 - t)) : ℝ) : ℂ)

/-- The kernel D, B or F with the specified numerical divisor. -/
def volKernel (A C : Spectrum) (b : ℂ) (ξ : ℝ) (n : ℤ) : ℂ :=
  double A C ξ n / b

/-- Volterra convolution in ξ combined with convolution of all angular modes. -/
def vol (K : ℝ → ℤ → ℂ) (U : Spectrum) (ξ : ℝ) (n : ℤ) : ℂ :=
  ∫ v in (0 : ℝ)..ξ, conv (K (ξ - v)) (U v) n

/-- Continuous representatives of the even Volterra system (5.13) below ξ = 1. -/
def EvenSystem (w h k : ℂ) (A C U V : Spectrum) : Prop :=
  let D := volKernel A C 3
  let B := volKernel A A 6
  let F := volKernel C C 6
  ContinuousOn U (Ico 0 1) ∧ ContinuousOn V (Ico 0 1) ∧
  (∀ ξ ∈ Icc (0 : ℝ) 1, Summable (D ξ) ∧ Summable (B ξ) ∧ Summable (F ξ)) ∧
  (∀ ξ ∈ Ico (0 : ℝ) 1, ∀ n : ℤ, Odd n → U ξ n = 0 ∧ V ξ n = 0) ∧
  ∀ ξ ∈ Ioo (0 : ℝ) 1, ∀ n : ℤ, Even n →
    ((ξ : ℂ) - symbol n) * U ξ n =
      h * D ξ n + k * B ξ n + vol D U ξ n + vol B V ξ n ∧
    (w * ξ - symbol n) * V ξ n =
      w * (k * D ξ n + h * F ξ n + vol D V ξ n + vol F U ξ n)

/-- The normalized coefficient is the one-sided limit (5.15) of a genuine solution. -/
def Response (w h k z : ℂ) : Prop :=
  ∃ A C U V, OddSystem w A C ∧ EvenSystem w h k A C U V ∧
    Tendsto (fun ξ : ℝ => (Real.rpow (1 - ξ) (1 / 3) : ℂ) * U ξ 0)
      (𝓝[<] (1 : ℝ)) (𝓝 z)

/-- Parametrization of the diffusion arc. -/
def arc (p : ℝ) : ℂ := ((p : ℂ) - Complex.I) / ((p : ℂ) + Complex.I)

/-- ℒ₁ at w(p). Its defining relation and uniqueness are required below. -/
def ell₁ (p : ℝ) : ℂ := Classical.epsilon (Response (arc p) 1 0)

/-- ℒ₂ at w(p). Its defining relation and uniqueness are required below. -/
def ell₂ (p : ℝ) : ℂ := Classical.epsilon (Response (arc p) 0 1)

/-- The exact equality of squared moduli in (5.19). No endpoints are included. -/
def exceptional : Set ℝ :=
  {p | p ∈ Ioo (0 : ℝ) 1 ∧ ‖ell₁ p‖ ^ 2 - Real.exp (2 * π * p) * ‖ell₂ p‖ ^ 2 = 0}

/-- Uniqueness of the normalized odd pair on [0,1], and of the continuous even
representative below 1. All representatives have the prescribed left limit. -/
def ArcSolutions (p : ℝ) : Prop :=
  let w := arc p
  (∀ A C A' C', OddSystem w A C → OddSystem w A' C' →
    EqOn A A' (Icc 0 1) ∧ EqOn C C' (Icc 0 1)) ∧
  ∀ h k A C U V, OddSystem w A C → EvenSystem w h k A C U V →
    (∀ U' V', EvenSystem w h k A C U' V' →
      EqOn U U' (Ico 0 1) ∧ EqOn V V' (Ico 0 1)) ∧
    Tendsto (fun ξ : ℝ => (Real.rpow (1 - ξ) (1 / 3) : ℂ) * U ξ 0)
      (𝓝[<] (1 : ℝ)) (𝓝 (h * ell₁ p + k * ell₂ p))

/-- Existence and uniqueness of the response value for every input on the closed arc,
the rational bound (5.18), and finiteness in Proposition 5.8. -/
def ArcLaw : Prop :=
  (∀ p ∈ Icc (0 : ℝ) 1,
    ArcSolutions p ∧ (∀ h k z : ℂ, Response (arc p) h k z ↔ z = h * ell₁ p + k * ell₂ p) ∧
    (ell₁ p).re < -(2 / 25)) ∧
  exceptional.Finite

/-- (5.15), Lemma 5.7 and the noncancellation criterion of Proposition 5.8.
Inputs of the limiting system have h ≠ 0 and |k/h| = exp(πp). -/
theorem diffusionArc :
    ArcLaw ∧ ∀ p ∈ Ioo (0 : ℝ) 1, p ∉ exceptional →
      ∀ h k : ℂ, h ≠ 0 → ‖k / h‖ = Real.exp (π * p) → h * ell₁ p + k * ell₂ p ≠ 0 := by
  sorry

end DelayedHopf

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Saturated carriers and their complex singularities

Sections 2.2 and 3. The slit continuation locates the first pair of cuts.
Source is Haibo Lu, *First exit in delayed Hopf bifurcation with weak complex diffusion*.
Statement only. The theorem remains open pending independent semantic review.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

/-! ### Fixed data, the physical circle and the incident bands -/

/-- Fixed real parameters in (1.1)–(1.3). The phase χ is quantified separately. -/
structure Data where
  D : ℝ
  R : ℝ
  σ : ℝ
  μ : ℝ
  q : ℝ
  T : ℝ

/-- Fixed diffusion ratio. -/
def Data.p (a : Data) : ℝ := a.R / a.D

/-- The complete source, diffusion and entry restrictions, including the strict margin (1.3). -/
def Data.Valid (a : Data) : Prop :=
  0 < a.R ∧ a.R < a.D ∧ 0 < a.μ ∧ 0 < a.σ ∧
  a.p < a.q ∧ a.q < 1 ∧ 1 < a.T ∧
  a.q * (a.p + 1) / (a.T - 1) <
    min (a.p / 2) (1 / (2 * (1 + a.q * (a.p + 1))))

/-- Complex diffusion in units of D. -/
def Data.Λ (a : Data) : ℂ := a.p - Complex.I

/-- The dissipative cubic coefficient in the equation is minus this number. -/
def beta (χ : ℝ) : ℂ := 1 + Complex.I * χ

/-- Physical space, with positive period 2π. -/
abbrev Space := AddCircle (2 * π)

/-- The period used by Mathlib's Haar and Fourier API is positive. -/
scoped instance periodPositive : Fact (0 < 2 * π) := ⟨mul_pos zero_lt_two Real.pi_pos⟩

/-- Probability Haar measure, i.e. spatial length divided by 2π. -/
def dx : Measure Space := AddCircle.haarAddCircle

/-- We let η tend to zero from above. Its fourth power is the sweep rate. -/
def eps (η : ℝ) : ℝ := η ^ 4

/-- The logarithmic factor in (1.5). -/
def L (η : ℝ) : ℝ := Real.log (1 / η)

/-- Auxiliary diffusion factor in (1.5). -/
def Data.c (a : Data) : ℝ := 1 - a.p ^ 2

/-- Source cost scale in (1.5). -/
def Data.H (a : Data) : ℝ := Real.sqrt (2 * a.σ / Real.sqrt a.D)

/-- Leading carrier growth rate. -/
def Data.M (a : Data) : ℝ := a.H / Real.sqrt a.c

/-- Coefficient of η in the slow clock. -/
def Data.B (a : Data) : ℝ := a.c * a.M

/-- Height of the first pair of complex singularities. -/
def Data.Y (a : Data) : ℝ := π / (2 * a.M)

/-- Reference slow time (1.5). -/
def s₀ (a : Data) (η : ℝ) : ℝ :=
  a.p + a.B * η - a.p * a.H ^ 2 * η ^ 2 / 4 + 15 / (2 * a.M) * η ^ 3 * L η

/-- Slow time corresponding to real carrier time t. -/
def slow (a : Data) (η t : ℝ) : ℝ := s₀ a η + η ^ 3 * t

/-- The prescribed real Fourier coefficient in (1.1). -/
def fhat (a : Data) (j : ℤ) : ℝ :=
  a.μ * Real.exp (-a.σ * |(j : ℝ)|) / (1 + |(j : ℝ)|) ^ 4

/-- Frequency detuning on mode j. -/
def omega (a : Data) (η : ℝ) (j : ℤ) : ℝ := 1 - a.D * eps η * (j : ℝ) ^ 2

/-- The linear slow-time multiplier is s minus this number, as in (1.4). -/
def zeta (a : Data) (η : ℝ) (j : ℤ) : ℂ :=
  let w := omega a η j
  (a.p * (1 - w) : ℝ) + Complex.I * w

/-- Continuous center in (1.6), with δ = η². -/
def k₀ (a : Data) (η : ℝ) : ℝ :=
  Real.sqrt (1 - a.p * a.M * η) / (Real.sqrt a.D * η ^ 2)

/-- Nearest odd integer. At an even integer the lower odd neighbor is selected. -/
def oddNear (x : ℝ) : ℤ := 2 * ⌈x / 2⌉ - 1

/-- Positive carrier index for small η. -/
def N (a : Data) (η : ℝ) : ℤ := oddNear (k₀ a η)

/-- Slow offsets |m| ≤ J in every band, with J = (N − 1)/2. -/
def offsets (a : Data) (η : ℝ) : Finset ℤ :=
  let J := (N a η - 1) / 2
  Finset.Icc (-J) J

/-- (1.6) evaluated at slow time s. The complex square retains its phase. -/
def incidentCoeff (a : Data) (η s : ℝ) (j : ℤ) : ℂ :=
  (Real.sqrt (2 * π / η) * fhat a j : ℝ) *
    Complex.exp (((s : ℂ) - zeta a η j) ^ 2 / (2 * eps η))

/-- Carrier direction. -/
inductive Side where
  | plus
  | minus

/-- Signed unit frequency. -/
def Side.sign : Side → ℤ
  | .plus => 1
  | .minus => -1

/-- Opposite direction. -/
def Side.other : Side → Side
  | .plus => .minus
  | .minus => .plus

/-- The polynomial 𝒟±(t,X) of §2, with the fast carrier phase removed. -/
def incident (a : Data) (η t : ℝ) (i : Side) (X : Space) : ℂ :=
  ∑ m ∈ offsets a η, incidentCoeff a η (slow a η t) (i.sign * N a η + m) * fourier m X

/-- The two incident waves C± evaluated at the reference time. -/
def Cwave (a : Data) (η : ℝ) : Side → Space → ℂ := incident a η 0

/-! ### Singularity time, minimum and normalized sublevel sets -/

/-- Integral 𝒯(P,Q) from (1.7). A removable value at v=0 does not affect the integral. -/
def blowup (P Q : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..1, Real.sqrt v / Real.sqrt ((P - Q) ^ 2 * v + 4 * P * Q)) / 2

/-- Real part of the first singularity at X. A common zero means infinite time. -/
def arrival (a : Data) (η : ℝ) (X : Space) : WithTop ℝ :=
  let P := ‖Cwave a η .plus X‖ ^ 2
  let Q := ‖Cwave a η .minus X‖ ^ 2
  if P + Q = 0 then ⊤ else
    ↑(Real.log (2 * a.M * blowup P Q) / (2 * a.M))

/-- Finite values of t_X, over which the minimum is taken. -/
def times (a : Data) (η : ℝ) : Set ℝ :=
  {t | ∃ X, arrival a η X = ↑t}

/-- The minimum t∗. Attainment and boundedness are obligations. -/
def tStar (a : Data) (η : ℝ) : ℝ := sInf (times a η)

/-- The real coordinate t_X, used only on a finite sublevel of t_X. -/
def tx (a : Data) (η : ℝ) (X : Space) : ℝ := (arrival a η X).untopD 0

/-- The real gap on finite sublevels. Infinite arrivals are excluded by sublevel itself. -/
def gap (a : Data) (η : ℝ) (X : Space) : ℝ := tx a η X - tStar a η

/-- {g ≤ h}. Comparing in WithTop excludes common zeros for every finite h. -/
def sublevel (a : Data) (η h : ℝ) : Set Space :=
  {X | arrival a η X ≤ ↑(tStar a η + h)}

/-- Bounded, attained minimum and measurable sublevel sets for small η. -/
def ClockExists (a : Data) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    0 < N a η ∧ IsLeast (times a η) (tStar a η) ∧ |tStar a η| ≤ K ∧
    ∀ h, MeasurableSet (sublevel a η h)

/-! ### Lattice geometry (Lemma 2.1) -/

/-- A uniform analytic neighborhood, both incident waves nonzero near the minimum,
a finite derivative bound on g, and the moving-level estimate (2.4) in length units. -/
def Lattice (a : Data) (g₀ : ℝ) : Prop :=
  0 < g₀ ∧ ClockExists a ∧
  ∃ (d : ℕ) (c r K : ℝ), 0 < d ∧ 0 < c ∧ 0 < r ∧ 0 < K ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ x : ℝ, (x : Space) ∈ sublevel a η (3 * g₀) →
        (∀ i, c ≤ ‖Cwave a η i x‖) ∧
        (∃ j ∈ Icc 1 d, c ≤ |iteratedDeriv j (fun y : ℝ => gap a η y) x|) ∧
        ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (x : ℂ) r) ∧
          (∀ z ∈ Metric.ball (x : ℂ) r, ‖G z‖ ≤ K) ∧
          ∀ y : ℝ, |y - x| < r → arrival a η y ≠ ⊤ ∧ G y = gap a η y) ∧
      ∀ h ∈ Icc 0 (2 * g₀), ∀ v ∈ Ioc 0 g₀,
        2 * π * dx.real {X | arrival a η X ≠ ⊤ ∧ |gap a η X - h| ≤ v} ≤
          K * Real.rpow v (d : ℝ)⁻¹

/-! ### The carrier pair with its prescribed past -/

/-- Linear carrier exponent in (1.15). -/
def Data.lam (a : Data) : ℂ := a.M * (1 - Complex.I * a.p)

/-- Carrier amplitudes, with arguments direction, real carrier time and position. -/
abbrev Waves := Side → ℝ → Space → ℂ

/-- The full real-axis two-wave law with the prescribed incoming data, (1.15). -/
def CarrierPair (a : Data) (η χ : ℝ) (A : Waves) : Prop :=
  ∀ i, (∀ t, Continuous (A i t)) ∧ ∀ X,
    Tendsto (fun t : ℝ => Complex.exp (-a.lam * t) * A i t X)
      atBot (𝓝 (Cwave a η i X)) ∧
    ∀ t, HasDerivAt (fun r => A i r X)
      (a.lam * A i t X - beta χ * A i t X *
        ((‖A i t X‖ ^ 2 + 2 * ‖A i.other t X‖ ^ 2 : ℝ) : ℂ)) t

/-- Saturation of each carrier at amplitude at most √M in the scaled variables. -/
def BoundedPair (a : Data) (η χ : ℝ) : Prop :=
  (∃! A, CarrierPair a η χ A) ∧
  ∀ A, CarrierPair a η χ A → ∀ i t X, ‖A i t X‖ ^ 2 ≤ a.M

/-! ### Third-harmonic shift -/

/-- Shift Γ from (1.13), including the cubic phase. -/
def gammaShift (a : Data) (χ : ℝ) : ℝ :=
  (3 * a.p - 4 * χ - a.p * χ ^ 2) / (144 * (1 + a.p ^ 2))

/-! ### Why the singularity clock enters, §§2.2 and 3.1 -/

/-- Real or complex t mapped to the independent variable of (2.5). -/
def productTime (a : Data) (t : ℂ) : ℂ :=
  -Complex.exp (2 * a.M * t) / (2 * a.M)

/-- The v-plane cut from the first positive singularity to the right. -/
def slit (T : ℝ) : Set ℂ := {v | v.im ≠ 0 ∨ v.re < T}

/-- The incoming factor e^(-λt) aᵢ as a function of v, with its independent starred
partner given by Schwarz reflection. -/
abbrev Factors := Side → ℂ → ℂ

/-- The two products P and Q of §2.2 in a single notation. -/
def prodWave (W : Factors) (i : Side) (v : ℂ) : ℂ := W i v * conj (W i (conj v))

/-- The continued factors from the specified past and the product equations (2.5).
The growth at T is a limit from the left on the real v-axis. -/
def Continued (a : Data) (η χ : ℝ) (A : Waves) (X : Space) (T : ℝ) (W : Factors) : Prop :=
  (∀ i, AnalyticOnNhd ℂ (W i) (slit T) ∧ W i 0 = Cwave a η i X ∧
    (∀ t : ℝ, W i (productTime a t) = Complex.exp (-a.lam * t) * A i t X) ∧
    ∀ v ∈ slit T,
      let P := prodWave W i v
      let Q := prodWave W i.other v
      HasDerivAt (W i) (beta χ * W i v * (P + 2 * Q)) v ∧
      HasDerivAt (prodWave W i) (2 * P * (P + 2 * Q)) v) ∧
  Tendsto (fun v : ℝ => ‖prodWave W .plus v + prodWave W .minus v‖)
    (𝓝[<] T) atTop

/-- The continuation is a conclusion for every nonzero input pair. -/
def SlitSolution (a : Data) (η χ : ℝ) (A : Waves) (X : Space) (T : ℝ) : Prop :=
  ∃ W : Factors, Continued a η χ A X T W

/-- Common zeros produce the zero solution. Otherwise the closest cuts start at
t_X ± iY. This includes one vanishing input and two equal positive products. -/
def SingularityLaw (a : Data) (η χ : ℝ) : Prop :=
  BoundedPair a η χ ∧ ∀ A, CarrierPair a η χ A → ∀ X,
    let P := ‖Cwave a η .plus X‖ ^ 2
    let Q := ‖Cwave a η .minus X‖ ^ 2
    let T := blowup P Q
    if P + Q = 0 then arrival a η X = ⊤ ∧ ∀ i t, A i t X = 0
    else 0 < T ∧ arrival a η X ≠ ⊤ ∧ SlitSolution a η χ A X T ∧
      productTime a (tx a η X + Complex.I * a.Y) = T ∧
      productTime a (tx a η X - Complex.I * a.Y) = T

/-- Coefficient of the leading third harmonic, (3.3). -/
def third (a : Data) (χ : ℝ) : ℂ := -beta χ / (8 * a.Λ)

/-- The unstarred entry of the third-harmonic forcing in §3.3. -/
def resonant (a : Data) (χ : ℝ) : ℂ :=
  -beta χ * (2 * third a χ + conj (third a χ)) / 36

/-! ### Direct and reflected fields -/

/-- Field of (4.4), direct or analytically reflected. -/
inductive Channel where
  | direct
  | reflected

/-- The other field in the complexified cubic. -/
def Channel.other : Channel → Channel
  | .direct => .reflected
  | .reflected => .direct

/-- Conjugate a constant in the reflected equation, leaving the time variable alone. -/
def Channel.coeff : Channel → ℂ → ℂ
  | .direct => id
  | .reflected => conj

/-! ### Interference and finite cancellation order -/

/-- Real spatial phase Φ± in (3.1). Only used where both inputs are nonzero. -/
def polar (a : Data) (η χ : ℝ) (X : Space) (i : Side) : ℂ :=
  let z := Cwave a η i X
  Complex.exp (-Complex.I * ((a.p + χ) * a.M * tx a η X : ℝ)) *
    (z / (‖z‖ : ℂ)) * Complex.exp (-Complex.I * χ * Real.log ‖z‖)

/-! ### Local singular terms and the four-component correction -/

/-- Two starred and two unstarred entries, in the sign convention of §3.2. -/
abbrev Quad := Channel → Side → ℂ

/-- Factors of the prescribed pair, chosen over the whole real circle. -/
def ContinuedFamily (a : Data) (η χ : ℝ) (A : Waves) (W : Space → Factors) : Prop :=
  ∀ X, let P := ‖Cwave a η .plus X‖ ^ 2
       let Q := ‖Cwave a η .minus X‖ ^ 2
       if P + Q = 0 then W X = fun _ _ => 0
       else Continued a η χ A X (blowup P Q) (W X)

/-- The real pair extends to all times mapped into the slit. A common zero
has the identically zero continuation, so no cut is needed there. -/
def onBranch (a : Data) (η : ℝ) (X : Space) (t : ℂ) : Prop :=
  let P := ‖Cwave a η .plus X‖ ^ 2
  let Q := ‖Cwave a η .minus X‖ ^ 2
  P + Q = 0 ∨ productTime a t ∈ slit (blowup P Q)

/-- The factors with their exponentials restored. The starred amplitude indexed
by j sits at frequency −j in the second physical field. -/
def extended (a : Data) (W : Space → Factors) (X : Space) (t : ℂ) : Quad :=
  fun i j => i.coeff (Complex.exp (a.lam * i.coeff t) * W X j (productTime a (i.coeff t)))

/-- Diagonal of ℋ(d) from (3.2). The power uses the principal logarithm. -/
def diagonal (a : Data) (η χ : ℝ) (X : Space) (d : ℂ) : Quad :=
  fun i j =>
    let P := a.p * π / 2
    let x := match i with | .direct => P | .reflected => -P
    Complex.I * Real.exp x * i.coeff (polar a η χ X j) *
      (6 * d) ^ (-i.coeff (beta χ) / 2)

/-- Uniform sectorial expansion at real centers (3.2). Both positive inputs are
guaranteed by Lattice. The lower expansion is recovered by reflection. -/
def PolarLaw (a : Data) (χ₀ g₀ : ℝ) : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) π, ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
      ∀ A, CarrierPair a η χ A → ∃ W, ContinuedFamily a η χ A W ∧
        ∀ X ∈ sublevel a η (3 * g₀), ∀ d : ℂ,
          0 < ‖d‖ → ‖d‖ ≤ r → |Complex.arg d| ≤ π - θ →
          let t := tx a η X + Complex.I * a.Y - d
          onBranch a η X t ∧ ∀ i j,
            let H := diagonal a η χ X d i j
            H ≠ 0 ∧ ‖extended a W X t i j / H - 1‖ ≤ K * Real.rpow ‖d‖ (1 / 3)

/-- The relative linearization (3.5), including both reflected rows. -/
def relativeJ (χ : ℝ) (v : Quad) : Quad :=
  fun i j => i.coeff (beta χ) / 6 *
    (v i j + v i.other j + 2 * (v i j.other + v i.other j.other))

/-- The normalized vector v₀ used in (3.6). Vanishing sum means vanishing mean. -/
def Corrector (a : Data) (χ : ℝ) (v : Quad) : Prop :=
  v .direct .plus + v .direct .minus + v .reflected .plus + v .reflected .minus = 0 ∧
  ∀ i j, v i j - relativeJ χ v i j =
    i.coeff (resonant a χ - gammaShift a χ / 2 * beta χ)

/-- The incoming carriers saturate on the real axis. The product time locates
the complex singularities, (3.2) gives both leading singular terms and the third
harmonics give the coefficient in (1.13) and the corrector used in (3.6). -/
theorem carrierSingularity (a : Data) (ha : a.Valid) :
    ∃ χ₀ g₀ : ℝ, 0 < χ₀ ∧ Lattice a g₀ ∧ PolarLaw a χ₀ g₀ ∧
      (∀ χ : ℝ, |χ| ≤ χ₀ →
        2 * (resonant a χ).re = gammaShift a χ ∧ ∃! v, Corrector a χ v) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → SingularityLaw a η χ := by
  sorry

end DelayedHopf

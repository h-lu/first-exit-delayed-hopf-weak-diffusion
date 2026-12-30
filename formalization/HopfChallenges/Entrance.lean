module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Incident bands and complex entrance

Equation (2.3), Lemma 2.1 and Proposition 2.2. The zero band is forced.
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

/-! ### The actual initial value problem and first contact -/

/-- Real slow time with continuous complex spatial profiles. Values outside the observation
interval are immaterial. -/
abbrev Trajectory := ℝ → C(Space, ℂ)

/-- Interval of the physical comparison, Lemma 7.1. -/
def Data.window (a : Data) : Set ℝ := Icc (-a.T) (a.p + 1)

/-- Diagonal propagator for the swept linear equation from r to s. -/
def kernel (a : Data) (η : ℝ) (j : ℤ) (s r : ℝ) : ℂ :=
  let z := zeta a η j
  Complex.exp ((((s : ℂ) - z) ^ 2 - ((r : ℂ) - z) ^ 2) / (2 * eps η))

/-- Fourier integrand of the full Duhamel equation (1.1), with √ε = η². -/
def drive (a : Data) (η : ℝ) (b : ℂ) (u : Trajectory) (j : ℤ) (s r : ℝ) : ℂ :=
  kernel a η j s r *
    (b * fourierCoeff (fun X => (‖u r X‖ ^ 2 : ℝ) • u r X) j +
      (η ^ 2 * fhat a j : ℝ)) / eps η

/-- Continuous mild solution with zero initial data. Every signed Fourier mode satisfies
variation of constants with the Fourier coefficient of the pointwise cubic. -/
def Mild (a : Data) (η : ℝ) (b : ℂ) (u : Trajectory) : Prop :=
  ContinuousOn u a.window ∧ u (-a.T) = 0 ∧
  ∀ s ∈ a.window, ∀ j : ℤ,
    IntervalIntegrable (drive a η b u j s) volume (-a.T) s ∧
    fourierCoeff (u s) j = ∫ r in (-a.T)..s, drive a η b u j s r

/-! ### The differential equation in the original spatial coordinate -/

/-- The full periodic source of (1.1). Convergence is part of WellPosed. -/
def forcing (a : Data) (X : Space) : ℂ :=
  ∑' j : ℤ, (fhat a j : ℂ) * fourier j X

/-- Physical equation (1.1) on the interior of the observation window. The time
derivative is in the continuous-map norm. Space derivatives use the 2π-periodic
lift to ℝ. The continuous trace fixes the initial and final values. -/
def Physical (a : Data) (η : ℝ) (b : ℂ) (u : Trajectory) : Prop :=
  ContinuousOn u a.window ∧ u (-a.T) = 0 ∧
    ∀ s ∈ Ioo (-a.T) (a.p + 1),
      let U := fun x : ℝ => u s x
      ContDiff ℝ 2 U ∧ ∃ v : C(Space, ℂ), HasDerivAt u v s ∧
        ∀ x : ℝ, (eps η : ℂ) * v x =
          (s - Complex.I) * U x +
          eps η * (a.R - Complex.I * a.D) * iteratedDeriv 2 U x +
          b * (‖U x‖ ^ 2 : ℝ) * U x + η ^ 2 * forcing a x

/-- Well-posedness includes the identification with the physical PDE, so a mode
solution has to be the true field. Only values on the window are unique. -/
def WellPosed (a : Data) (η : ℝ) (b : ℂ) : Prop :=
  (∀ X : Space, HasSum (fun j : ℤ => (fhat a j : ℂ) * fourier j X) (forcing a X)) ∧
  (∀ u, Mild a η b u ↔ Physical a η b u) ∧
  ∃ u, Mild a η b u ∧ ∀ v, Mild a η b v → EqOn u v a.window

/-- Uniform solvability and boundedness of the dissipative solution through p+1. -/
def NonlinearFlow (a : Data) (χ₀ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
    WellPosed a η (-beta χ) ∧ ∀ u, Mild a η (-beta χ) u → ∀ s ∈ a.window, ‖u s‖ ≤ K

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

/-! ### Concentration of the source-weighted incident waves -/

/-- Leading squared modulus at a lattice site j in (2.3). -/
def gaussian (a : Data) (η : ℝ) (j : ℤ) : ℝ :=
  let Q₀ := 4 * a.D * a.c
  let κ₀ := k₀ a η - a.H ^ 2 / (8 * Real.sqrt a.D)
  let C₀ := a.H ^ 4 * (1 + a.p ^ 2) / (16 * a.c)
  2 * π * a.μ ^ 2 * a.D ^ 4 * Real.exp (C₀ - Q₀ * ((j : ℝ) - κ₀) ^ 2)

/-- Uniform bounds over all offsets in both bands, with the squared expansion
in the positive band. The error keeps its Gaussian weight. -/
def GaussianBands (a : Data) : Prop :=
  ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ),
    let D := incidentCoeff a η (s₀ a η)
    k ≤ ‖D (N a η)‖ ∧ ∀ m ∈ offsets a η,
      let w := Real.exp (-k * (m : ℝ) ^ 2)
      let j := N a η + m
      (∀ i : Side, ‖D (i.sign * N a η + m)‖ ≤ K * w) ∧
      |‖D j‖ ^ 2 - gaussian a η j| ≤ K * η * L η * w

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

/-! ### From the physical solution to a complex initial section -/

/-- Fourier coefficients of u at complex carrier time, in physical mode indexing. -/
abbrev Trace := ℂ → ℤ → ℂ

/-- Open neighborhood of a vertical segment, symmetric in imaginary time. -/
def strip (x Y₀ r : ℝ) : Set ℂ := {z | |z.re - x| < r ∧ |z.im| < Y₀ + r}

/-- Agreement on the real axis fixes each continuation on this connected set. -/
def Extension (a : Data) (η : ℝ) (u : Trajectory) (x Y₀ r : ℝ) (F : Trace) : Prop :=
  0 < r ∧ (∀ j, AnalyticOnNhd ℂ (fun z => F z j) (strip x Y₀ r)) ∧
  ∀ t : ℝ, |t - x| < r → slow a η t ∈ a.window ∧
    ∀ j, F t j = fourierCoeff (u (slow a η t)) j

/-! ### The complex entrance estimates of Proposition 2.2 -/

/-- Linear carrier pair. Multiplication by the real time t takes place in ℂ. -/
def freeWaves (a : Data) (η : ℝ) : Waves :=
  fun i t X => Complex.exp (a.lam * t) * Cwave a η i X

/-- A single-band estimate with all integer offsets, including those outside ±J. -/
def StripBound (r B : ℝ) (h : ℤ → ℂ) : Prop :=
  let w := fun m : ℤ => Real.exp (r * |(m : ℝ)|) * ‖h m‖
  Summable w ∧ (∑' m, w m) ≤ B

/-- Fourier coefficients of Uₙ extended by zero. -/
def band (a : Data) (η : ℝ) (F : Trace) (z : ℂ) (n m : ℤ) : ℂ :=
  if m ∈ offsets a η then F z (n * N a η + m) else 0

/-- Strip estimate for a set of bands, with the full factor 1 + |n| of §2.3. -/
def TailBound (a : Data) (η : ℝ) (F : Trace) (z : ℂ) (r B : ℝ) (S : Set ℤ) : Prop :=
  let w := fun n : ℤ => if n ∈ S then
      (1 + |(n : ℝ)|) * ∑ m ∈ offsets a η,
        Real.exp (r * |(m : ℝ)|) * ‖band a η F z n m‖
    else 0
  Summable w ∧ (∑' n, w n) ≤ B

/-- A holomorphic continuation of both physical and carrier data on one neighborhood.
Each summand in the two strip estimates has its own upper bound with a common constant.
The symmetric neighborhood also determines the reflected field. -/
def EntranceAt (a : Data) (η : ℝ) (u : Trajectory) (A : Waves) (x Y₀ r K : ℝ) : Prop :=
  (∀ s ∈ Icc (-a.T) (slow a η x), ‖u s‖ ≤ K * Real.sqrt η) ∧
  ∃ (F : Trace) (W : Side → ℂ → C(Space, ℂ)) (w : ℝ), Extension a η u x Y₀ w F ∧
    (∀ i, AnalyticOnNhd ℂ (W i) (strip x Y₀ w) ∧
      ∀ t : ℝ, |t - x| < w → ∀ X, W i t X = A i t X) ∧
    ∀ z ∈ strip x Y₀ w,
      (∀ i : Side, StripBound r (K * η) fun m =>
        band a η F z i.sign m / (Real.sqrt η : ℂ) - fourierCoeff (W i z) m) ∧
      TailBound a η F z r (K * η * Real.sqrt η) {n | Odd n ∧ |n| ≠ 1} ∧
      (StripBound r (K * η) fun m =>
        band a η F z 0 m / (η : ℂ) ^ 2 + (fhat a m : ℂ) / a.Λ) ∧
      TailBound a η F z r (K * η ^ 3) {n | Even n ∧ n ≠ 0}

/-- The time center can vary in any fixed bounded set. Only nonlinear sections
need a fixed positive margin below the first singularity. -/
def EntranceLaw (a : Data) (χ₀ : ℝ) : Prop :=
  ∀ B > (0 : ℝ), ∀ Y₀ ≥ (0 : ℝ), ∀ h₀ > (0 : ℝ),
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (WellPosed a η 0 ∧ ∀ u, Mild a η 0 u → ∀ x : ℝ, |x| ≤ B →
        EntranceAt a η u (freeWaves a η) x Y₀ r K) ∧
      ∀ χ : ℝ, |χ| ≤ χ₀ → BoundedPair a η χ ∧
        ∀ u, Mild a η (-beta χ) u → ∀ A, CarrierPair a η χ A →
          ∀ x : ℝ, |x| ≤ B → x ≤ tStar a η - h₀ → EntranceAt a η u A x Y₀ r K

/-- Lattice concentration (2.3), Lemma 2.1 and the complex entrance in both
experiments, Proposition 2.2. One phase range works for every fixed section margin. -/
theorem incidentBands (a : Data) (ha : a.Valid) :
    GaussianBands a ∧ ∃ χ₀ g₀ : ℝ, 0 < χ₀ ∧ Lattice a g₀ ∧
      NonlinearFlow a χ₀ ∧ EntranceLaw a χ₀ := by
  sorry

end DelayedHopf

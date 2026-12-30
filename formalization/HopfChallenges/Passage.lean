module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Passage near the first pair of complex singularities

Proposition 4.1. The Taylor system and its reconstruction have controlled defects.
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

/-- Uniform eventual quantifier. The smallness threshold is independent of χ and u. -/
def Uniform (a : Data) (χ₀ : ℝ) (P : ℝ → ℝ → Trajectory → Prop) : Prop :=
  ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → ∀ u, Mild a η (-beta χ) u → P η χ u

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

/-- Existence of a neighborhood of the whole section. -/
def SectionOf (a : Data) (η : ℝ) (u : Trajectory) (x Y₀ : ℝ) (F : Trace) : Prop :=
  ∃ r, Extension a η u x Y₀ r F

/-- Spatial Taylor coefficient of the character exp(i m (X+Z)). -/
def charTaylor (X : Space) (m : ℤ) (d : ℕ) : ℂ :=
  fourier m X * (Complex.I * (m : ℂ)) ^ d / (d.factorial : ℂ)

/-- Exact Taylor coefficient of the prescribed source, with no slow-band cutoff. -/
def sourceTaylor (a : Data) (X : Space) (d : ℕ) : ℂ :=
  ∑' m : ℤ, (fhat a m : ℂ) * charTaylor X m d

/-- Taylor coefficient of the physical band n. Only here are the offsets cut to ±J. -/
def bandTaylor (a : Data) (η : ℝ) (F : Trace) (z : ℂ) (X : Space) (n : ℤ) (d : ℕ) : ℂ :=
  ∑ m ∈ offsets a η, F z (n * N a η + m) * charTaylor X m d

/-! ### Third-harmonic shift -/

/-- Shift Γ from (1.13), including the cubic phase. -/
def gammaShift (a : Data) (χ : ℝ) : ℝ :=
  (3 * a.p - 4 * χ - a.p * χ ^ 2) / (144 * (1 + a.p ^ 2))

/-! ### The shifted clock and the moving triangle -/

/-- Parameters for (4.1), (4.3) and the small solution of (6.3).
They are chosen before χ, the observed level, η, and the spatial center. -/
structure Setup where
  h₀ : ℝ
  g₀ : ℝ
  Cstar : ℝ
  Rstar : ℝ
  κ : ℝ
  Kstar : ℝ
  ball : ℝ

/-- Initial section of the moving triangle at a finite center time t_X. -/
def xi (b : Setup) (tX : ℝ) : ℝ := tX - (b.h₀ + 2 * b.g₀)

/-- Shifted singularity abscissa T_X, (3.4). -/
def shifted (a : Data) (η χ tX : ℝ) : ℝ :=
  tX - η * gammaShift a χ * L η

/-- Real vertex x_f of (4.1), in carrier time. -/
def xf (a : Data) (b : Setup) (η χ tX : ℝ) : ℝ :=
  shifted a η χ tX + (a.Y - b.Kstar * η) / a.p

/-- Closed triangle in carrier time, with initial section x and real vertex y. -/
def triangle (a : Data) (x y : ℝ) : Set ℂ :=
  {z | x ≤ z.re ∧ z.re ≤ y ∧ |z.im| ≤ a.p * (y - z.re)}

/-- Projection degree of (4.3). -/
def bigDegree (b : Setup) (η : ℝ) : ℕ := ⌈b.Cstar / η⌉₊

/-- Radius a(x) of (4.3) at the indicated real part. -/
def radius (a : Data) (b : Setup) (η χ tX x : ℝ) : ℝ :=
  b.Rstar * η * (1 + xf a b η χ tX - x) +
    b.κ * Real.rpow (max (shifted a η χ tX - x) 0) (5 / 4)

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

/-- Angular convolution. Mathlib sums over all integer pairs with j + k = n. -/
def conv (f g : ℤ → ℂ) (n : ℤ) : ℂ :=
  DiscreteConvolution.addRingConvolution f g n

/-! ### Taylor system with all integer harmonics -/

/-- Taylor coefficients U(field, harmonic n, power d), zero above the specified degree. -/
abbrev Jet := Channel → ℤ → ℕ → ℂ

/-- Truncation in the slow coordinate, for both fields. -/
def truncate (m : ℕ) (U : Jet) : Jet :=
  fun i n d => if d ≤ m then U i n d else 0

/-- Combined contribution of mode n to the polynomial sum norm of §§4 and 6. -/
def jetMass (m : ℕ) (r : ℝ) (U : Jet) (n : ℤ) : ℝ :=
  (1 + |(n : ℝ)|) * ∑ d ∈ Finset.range (m + 1),
    (‖U .direct n d‖ + ‖U .reflected n d‖) * r ^ d

/-- Both degree and summability are required before bounding the sum. -/
def JetBound (m : ℕ) (r B : ℝ) (U : Jet) : Prop :=
  truncate m U = U ∧ Summable (jetMass m r U) ∧ (∑' n, jetMass m r U n) ≤ B

/-- Initial values at the complex section. Reflection reverses n and conjugates the
coefficient at conjugate time, including the displacement monomial. -/
def initialJet (a : Data) (η : ℝ) (F : Trace) (z : ℂ) (X : Space) : Jet
  | .direct, n, d => bandTaylor a η F z X n d
  | .reflected, n, d => conj (bandTaylor a η F (conj z) X (-n) d)

/-- Taylor coefficient d of [U²V]ₙ or [V²U]ₙ. No modular reduction in n. -/
def cubic (U : Jet) (i : Channel) (n : ℤ) (d : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d - j + 1),
    conv (conv (fun l => U i l j) (fun l => U i l k))
      (fun l => U i.other l (d - j - k)) n

/-- Fast-time equation (6.1) on a coefficient d within the projection.
For (4.4) evaluate at complex slow time and divide by η. The sign of 2i nN is
unchanged in the reflected field. -/
def fastRhs (a : Data) (η χ : ℝ) (X : Space) (s : ℂ) (U : Jet)
    (i : Channel) (n : ℤ) (d : ℕ) : ℂ :=
  let q := i.coeff (a.D * a.Λ) * eps η
  let w : ℂ := (n : ℂ) * N a η
  let l : ℂ := (d : ℂ) + 1
  (s - i.coeff Complex.I - q * w ^ 2) * U i n d +
    q * (2 * Complex.I * w * l * U i n (d + 1) + l * (l + 1) * U i n (d + 2)) -
    i.coeff (beta χ) * cubic U i n d +
    if n = 0 then (η : ℂ) ^ 2 * i.coeff (sourceTaylor a X d) else 0

/-- Characteristic velocity for (4.4). Only harmonic zero is tilted. -/
def velocity (a : Data) (i : Channel) (n : ℤ) : ℂ :=
  if n = 0 then i.coeff (1 - Complex.I * a.p) else 1

/-- Point on the characteristic through z having real coordinate r. -/
def along (z v : ℂ) (r : ℝ) : ℂ := z + ((r - z.re : ℝ) : ℂ) * v

/-- Solution of (4.4) in characteristic integral form. No exact holomorphy of
the projected solution is imposed. All mode indices and all powers through m∗ occur. -/
def TransportOn (a : Data) (b : Setup) (η χ : ℝ) (X : Space)
    (u : Trajectory) (x y : ℝ) (rad : ℝ → ℝ) (F : Trace) (U : ℂ → Jet) : Prop :=
  let m := bigDegree b η
  let Δ := triangle a x y
  x < y ∧ SectionOf a η u x (a.p * (y - x)) F ∧
  (∃ B > (0 : ℝ), ∀ z ∈ Δ, JetBound m (rad z.re) B (U z)) ∧
  ∀ i n d, d ≤ m →
    ContinuousOn (fun z => U z i n d) Δ ∧
    ∀ z ∈ Δ,
      let v := velocity a i n
      let w := along z v
      let f := fun r => v / (η : ℂ) *
        fastRhs a η χ X (s₀ a η + (η : ℂ) ^ 3 * w r) (U (w r)) i n d
      IntervalIntegrable f volume x z.re ∧
      U z i n d = initialJet a η F (w x) X i n d + ∫ r in x..z.re, f r

/-- The moving triangle for a finite arrival, used in the definition of both amplitudes. -/
def Transport (a : Data) (b : Setup) (η χ : ℝ) (X : Space)
    (u : Trajectory) (F : Trace) (U : ℂ → Jet) : Prop :=
  let tX := tx a η X
  TransportOn a b η χ X u (xi b tX) (xf a b η χ tX) (radius a b η χ tX) F U

/-! ### The two triangles and the choice of comparison in Proposition 4.1 -/

/-- A near or regular triangle. The last field records the shifted real center
only in the near case. -/
structure Frame where
  left : ℝ
  right : ℝ
  center : Option ℝ

/-- The actual distinction is g ≤ g₀ versus g > g₀, including infinite arrival
in the regular case. -/
def frame (a : Data) (b : Setup) (η χ : ℝ) (X : Space) : Frame :=
  if X ∈ sublevel a η b.g₀ then
    let x := tx a η X
    ⟨xi b x, xf a b η χ x, some (shifted a η χ x)⟩
  else
    ⟨tStar a η - b.h₀, tStar a η + b.g₀ / 2 + (a.Y - b.Kstar * η) / a.p, none⟩

/-- The comparison radius (4.3), dropping the last term on the regular triangle. -/
def Frame.rad (F : Frame) (b : Setup) (η x : ℝ) : ℝ :=
  b.Rstar * η * (1 + F.right - x) +
    match F.center with
    | some T => b.κ * Real.rpow (max (T - x) 0) (5 / 4)
    | none => 0

/-- The distance r(t) of (4.2), identically one in the regular case. -/
def Frame.dist (F : Frame) (a : Data) (t : ℂ) : ℝ :=
  match F.center with
  | some T => min 1 (min ‖T + Complex.I * a.Y - t‖ ‖T - Complex.I * a.Y - t‖)
  | none => 1

/-- Choice of the comparison a, A⁰ or its reflection. The choice is held fixed
when taking spatial Taylor coefficients. -/
inductive Patch where
  | outer
  | upper
  | lower

/-- The two comparison disks have the same fixed radius, strictly below h₀/4. -/
def Frame.patch (F : Frame) (a : Data) (r : ℝ) (t : ℂ) : Patch :=
  match F.center with
  | none => .outer
  | some T =>
    if ‖T + Complex.I * a.Y - t‖ ≤ r then .upper
    else if ‖T - Complex.I * a.Y - t‖ ≤ r then .lower else .outer

/-- Displacement from the upper shifted singularity of (3.4). -/
def shiftedGap (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) : ℂ :=
  shifted a η χ (tx a η X) + Complex.I * a.Y - t

/-- Argument t' of the original pair in the upper comparison. -/
def shiftedArg (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) : ℂ :=
  t + η * gammaShift a χ * Complex.log (1 / shiftedGap a η χ X t)

/-- Formula (3.6) uses the local value of t_X in both terms. -/
def upperModel (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (t : ℂ) : Quad :=
  let z := shiftedGap a η χ X t
  fun i j => extended a W X (shiftedArg a η χ X t) i j +
    η / z * diagonal a η χ X z i j * v i j

/-- Reflection acts on both time and field. The upper and lower amplitudes
use the same sign j in the amplitude ordering of §3.2. -/
def model (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (t : ℂ) : Patch → Quad
  | .outer => extended a W X t
  | .upper => upperModel a η χ W v X t
  | .lower => fun i j => conj (upperModel a η χ W v X (conj t) i.other j)

/-- For either inner disk the evaluation of the logarithm and of the original
pair must be in their domains on a real neighborhood of the center. -/
def modelDomain (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) : Patch → Prop
  | .outer => onBranch a η X t
  | .upper =>
    arrival a η X ≠ ⊤ ∧ shiftedGap a η χ X t ∈ Complex.slitPlane ∧
      onBranch a η X (shiftedArg a η χ X t)
  | .lower =>
    arrival a η X ≠ ⊤ ∧ shiftedGap a η χ X (conj t) ∈ Complex.slitPlane ∧
      onBranch a η X (shiftedArg a η χ X (conj t))

/-- Analyticity on the real lift and the Taylor coefficients at displacement zero.
These derivatives are taken with t and the patch fixed, before any projection. -/
def ModelAt (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (t : ℂ) (p : Patch) (A : Channel → Side → ℕ → ℂ) : Prop :=
  (∀ᶠ z : ℝ in 𝓝 0, modelDomain a η χ (X + (z : Space)) t p) ∧
  ∀ i j, let f := fun z : ℝ => model a η χ W v (X + (z : Space)) t p i j
         AnalyticAt ℝ f 0 ∧ ∀ d, A i j d = iteratedDeriv d f 0 / (d.factorial : ℂ)

/-! ### Uniform bounds and the Cauchy–Riemann defect -/

/-- Which fundamental amplitude occurs at frequency n = ±1. -/
def signAt (i : Channel) (n : ℤ) : Side :=
  match i with
  | .direct => if n = 1 then .plus else .minus
  | .reflected => if n = -1 then .plus else .minus

/-- The carrier errors and the remaining high odd modes together. -/
def oddDifference (m : ℕ) (η : ℝ) (U : Jet) (A : Channel → Side → ℕ → ℂ) : Jet :=
  truncate m fun i n d =>
    if Odd n then U i n d / (Real.sqrt η : ℂ) -
      (if |n| = 1 then A i (signAt i n) d else 0)
    else 0

/-- The two fields of E away from the zero harmonic. -/
def highEven (η : ℝ) (U : Jet) : Jet :=
  fun i n d => if Even n ∧ n ≠ 0 then U i n d / (η : ℂ) ^ 2 else 0

/-- Norm of the difference of the zero polynomial and the leading forced term.
The norm uses all powers, including the constant term. -/
def forcedError (a : Data) (η : ℝ) (X : Space) (m : ℕ) (r : ℝ) (U : Jet)
    (i : Channel) : ℝ :=
  ∑ d ∈ Finset.range (m + 1),
    ‖U i 0 d / (η : ℂ) ^ 2 + i.coeff (sourceTaylor a X d / a.Λ)‖ * r ^ d

/-- All three estimates of (4.6) and both estimates of (4.7). The underlying
Taylor system need only be approximately holomorphic. -/
def LocalBounds (a : Data) (b : Setup) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (F : Frame) (U : ℂ → Jet) (r₀ K : ℝ) : Prop :=
  ∀ t ∈ triangle a F.left F.right,
    let r := F.dist a t
    let R := F.rad b η t.re
    let m := bigDegree b η
    let p := F.patch a r₀ t
    let E := forcedError a η X m R (U t)
    η ≤ r ∧ 0 < R ∧
    (∃ A, ModelAt a η χ W v X t p A ∧
      JetBound m R (K * η / Real.rpow r (3 / 2)) (oddDifference m η (U t) A)) ∧
    JetBound m R (K * η / r) (highEven η (U t)) ∧
    E .direct + E .reflected ≤ K * Real.rpow (η / r) (2 / 3) ∧
    (p = .upper →
      E .reflected ≤ K * η / r ∧
      ((a.Λ * shiftedGap a η χ X t / η).im ≤ 0 →
        E .direct ≤ K * η * (1 + Real.log (r / η)) / r))

/-- Derivatives on the closed triangle use one-sided limits at its edges.
The error is measured in the double sum norm with the full radius a(x). -/
def SmallDefect (a : Data) (b : Setup) (η B : ℝ) (F : Frame) (U : ℂ → Jet) : Prop :=
  let Δ := triangle a F.left F.right
  (∀ x ∈ Icc F.left F.right, ∀ n d, U x .reflected n d = conj (U x .direct (-n) d)) ∧
  ∀ t ∈ Δ, ∃ D : Channel → ℤ → ℕ → ℂ →L[ℝ] ℂ,
    (∀ i n d, HasFDerivWithinAt (fun z => U z i n d) (D i n d) Δ t) ∧
    JetBound (bigDegree b η) (F.rad b η t.re) (Real.exp (-B / η))
      (fun i n d => D i n d Complex.I - Complex.I * D i n d 1)

/-! ### Reconstruction in the actual equation -/

/-- One term of (4.8) in the real displacement Z, at physical slow time s.
The oscillations retain the full phase nN(X+Z). -/
def reconstructedMode (a : Data) (b : Setup) (η : ℝ) (X : Space) (U : ℂ → Jet)
    (s Z : ℝ) (n : ℤ) : ℂ :=
  let x := (s - s₀ a η) / η ^ 3
  fourier (n * N a η) (X + (Z : Space)) *
    ∑ d ∈ Finset.range (bigDegree b η + 1), U x .direct n d * (Z : ℂ) ^ d

/-- The sum over all signed harmonics in the physical reconstruction. -/
def reconstructed (a : Data) (b : Setup) (η : ℝ) (X : Space) (U : ℂ → Jet)
    (s Z : ℝ) : ℂ :=
  ∑' n, reconstructedMode a b η X U s Z n

/-- Initial error, residual in (1.1), and real size in Proposition 4.1. The residual
uses real Z derivatives, the full source at X+Z and the actual cubic of the sum. -/
def Reconstruction (a : Data) (b : Setup) (η χ B K : ℝ) (u : Trajectory) (X : Space)
    (F : Frame) (U : ℂ → Jet) : Prop :=
  let w := reconstructed a b η X U
  let sᵢ := slow a η F.left
  let I := Icc sᵢ (slow a η F.right)
  let tol := Real.exp (-B / η)
  I ⊆ a.window ∧ ∀ Z : ℝ, |Z| ≤ b.Rstar * η / 2 →
    ‖w sᵢ Z - u sᵢ (X + (Z : Space))‖ ≤ tol ∧
    ∀ s ∈ I,
      Summable (reconstructedMode a b η X U s Z) ∧ ‖w s Z‖ ≤ K * Real.sqrt η ∧
      ContDiffAt ℝ 2 (w s) Z ∧ ∃ dt, HasDerivWithinAt (fun r => w r Z) dt I s ∧
        ‖(eps η : ℂ) * dt - ((s - Complex.I) * w s Z +
          eps η * (a.R - Complex.I * a.D) * iteratedDeriv 2 (w s) Z -
          beta χ * (‖w s Z‖ ^ 2 : ℝ) * w s Z + η ^ 2 * forcing a (X + (Z : Space)))‖ ≤ tol

/-- All pointwise conclusions use the very same transported solution. In particular,
at a near center TransportOn specializes to the Transport used later at the vertex. -/
def PassageAt (a : Data) (b : Setup) (η χ B r₀ K : ℝ) (u : Trajectory)
    (W : Space → Factors) (v : Quad) (X : Space) : Prop :=
  let F := frame a b η χ X
  ∃ G U, TransportOn a b η χ X u F.left F.right (F.rad b η) G U ∧
    (X ∈ sublevel a η b.g₀ → Transport a b η χ X u G U) ∧
    LocalBounds a b η χ W v X F U r₀ K ∧ SmallDefect a b η B F U ∧
    Reconstruction a b η χ B K u X F U

/-- The order of parameter choices in Proposition 4.1. The prescribed exponent B
comes first. There is no terminal-value problem in this proposition, so the unused
mixed-problem ball in Setup is set to 1. -/
def PassageLaw (a : Data) (χ₀ h₀ g₀ : ℝ) : Prop :=
  ∀ B > (0 : ℝ), ∃ C₀ > (1 : ℝ), ∀ C ≥ C₀, ∃ R₀ > (1 : ℝ), ∀ R ≥ R₀,
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ K₀ > (1 : ℝ), ∀ Kstar ≥ K₀,
      let b : Setup := ⟨h₀, g₀, C, R, κ, Kstar, 1⟩
      ∃ r₀ K : ℝ, 0 < r₀ ∧ r₀ < min (h₀ / 4) (min 1 (a.Y / 2)) ∧ 0 < K ∧
        Uniform a χ₀ fun η χ u =>
          BoundedPair a η χ ∧
          ∃ A W v, CarrierPair a η χ A ∧ ContinuedFamily a η χ A W ∧
            Corrector a χ v ∧ ∀ X, PassageAt a b η χ B r₀ K u W v X

/-- Proposition 4.1. Both triangles, all integer harmonics, the corrected carrier,
the defect of holomorphy and the exponentially accurate physical reconstruction.
The bounded phase interval is arbitrary here, as stated at the end of §4. -/
theorem complexPassage (a : Data) (ha : a.Valid) :
    (∀ X d, Summable (fun j : ℤ => (fhat a j : ℂ) * charTaylor X j d)) ∧
    ∀ χ₀ > (0 : ℝ), ∃ h₀ g₀ : ℝ, 0 < h₀ ∧ Lattice a g₀ ∧
      a.p * (h₀ + 2 * g₀) < a.Y / 2 ∧ NonlinearFlow a χ₀ ∧
      PolarLaw a χ₀ g₀ ∧ PassageLaw a χ₀ h₀ g₀ := by
  sorry

end DelayedHopf

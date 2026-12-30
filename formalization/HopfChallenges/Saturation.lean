module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Real amplification and saturation

Sections 6–8. Pointwise and spatial errors use the same deleted intervals.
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

/-- Squared RMS, with the normalized Haar measure. -/
def energy (u : Trajectory) (s : ℝ) : ℝ := ∫ X, ‖u s X‖ ^ 2 ∂dx

/-- The two experimental observables in §1. -/
inductive Observer where
  | peak
  | rms

/-- The continuous-map norm is the actual spatial supremum. -/
def observe (j : Observer) (u : Trajectory) (s : ℝ) : ℝ :=
  match j with
  | .peak => ‖u s‖
  | .rms => Real.sqrt (energy u s)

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

/-- First nominal slow time s_a, equation (1.8). -/
def sa (a : Data) (η : ℝ) : ℝ := slow a η (tStar a η + a.Y / a.p)

/-- Bounded, attained minimum and measurable sublevel sets for small η. -/
def ClockExists (a : Data) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    0 < N a η ∧ IsLeast (times a η) (tStar a η) ∧ |tStar a η| ≤ K ∧
    ∀ h, MeasurableSet (sublevel a η h)

/-- Common small-parameter ranges for (1.9)–(1.11) and (7.1). -/
def Ranges (a : Data) (χ₀ h₁ ρ₀ : ℝ) : Prop :=
  0 < χ₀ ∧ 0 < h₁ ∧ 0 < ρ₀ ∧ ρ₀ < Real.sqrt a.p ∧
  ∀ χ : ℝ, |χ| ≤ χ₀ → 0 < a.p - |χ| ∧ a.p ^ 2 + 2 * a.p * χ < 1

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

/-- The shifted slow clock s_c from (1.13). -/
def sc (a : Data) (η χ : ℝ) : ℝ :=
  sa a η + eps η * (8 / (3 * a.p) - gammaShift a χ) * L η

/-- Saturation plateau in (7.2), including the term Bη needed at ρ = √p. -/
def plateau (a : Data) (η : ℝ) : ℝ := a.p + a.B * η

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

/-- Geometric margins of §§4 and 8, and signs of the fixed constants. -/
def Setup.Valid (b : Setup) (a : Data) (h₁ : ℝ) : Prop :=
  0 < b.h₀ ∧ 0 < b.g₀ ∧ h₁ < b.g₀ / 4 ∧ a.p * (b.h₀ + 2 * b.g₀) < a.Y / 2 ∧
  1 < b.Cstar ∧ 1 < b.Rstar ∧ 0 < b.κ ∧ 1 < b.Kstar ∧ 0 < b.ball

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

/-- Smaller degree for (6.1)–(6.4). The terminal time itself is not rounded. -/
def smallDegree (η : ℝ) : ℕ := ⌈L η ^ 2⌉₊

/-- Radius a(x) of (4.3) at the indicated real part. -/
def radius (a : Data) (b : Setup) (η χ tX x : ℝ) : ℝ :=
  b.Rstar * η * (1 + xf a b η χ tX - x) +
    b.κ * Real.rpow (max (shifted a η χ tX - x) 0) (5 / 4)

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

/-- Mixed problem (6.3) on the smaller projection. In both fields the zero harmonic
has terminal value zero and all other harmonics start from P. -/
def Mixed (a : Data) (b : Setup) (η χ : ℝ) (X : Space)
    (P : Jet) (B : ℝ) (S : ℝ → Jet) : Prop :=
  let m := smallDegree η
  let I := Icc 0 (L η ^ 2)
  let sf := slow a η (xf a b η χ (tx a η X))
  (∀ r ∈ I, JetBound m (Real.rpow η (5 / 4)) (B * Real.sqrt η) (S r)) ∧
  ∀ i n d, d ≤ m →
    (if n = 0 then S (L η ^ 2) i n d = 0 else S 0 i n d = P i n d) ∧
    ∀ r ∈ I, HasDerivWithinAt (fun τ => S τ i n d)
      (fastRhs a η χ X (↑(sf + eps η * r) : ℂ) (S r) i n d) I r

/-! ### Vertex amplitudes, (5.1) and Definition 6.2 -/

/-- A pair (dη,Qη) from the SAME moving triangle and the mixed problem in the ball
of radius B√η. These are equalities for exact solutions, not asymptotic prescriptions. -/
def Produces (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (X : Space) (B : ℝ) (out : ℂ × ℂ) : Prop :=
  ∃ F U, Transport a b η χ X u F U ∧
    let y := xf a b η χ (tx a η X)
    let P := truncate (smallDegree η) (U y)
    ∃ S, Mixed a b η χ X P B S ∧
      out.1 = (P .direct 0 0 - S 0 .direct 0 0) / (Real.rpow η (8 / 3) : ℂ) ∧
      out.2 = (P .direct 0 0 / (η : ℂ) ^ 2 + sourceTaylor a X 0 / a.Λ) /
        (Real.rpow η (2 / 3) : ℂ)

/-- Selected output. The graph and uniqueness, even in larger fixed balls, are
part of Prepared. Only values on its specified sublevels are used. -/
def signal (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) : ℂ × ℂ :=
  Classical.epsilon (Produces a b η χ u X b.ball)

/-- Existence of the exact construction, independent of any larger fixed bound on the
small solution. The extra half of g₀ is the margin used in §6.1 for moving the center. -/
def Prepared (a : Data) (b : Setup) (χ₀ : ℝ) : Prop :=
  (∀ X d, Summable (fun j : ℤ => (fhat a j : ℂ) * charTaylor X j d)) ∧
  ∀ B ≥ b.ball, Uniform a χ₀ fun η χ u =>
    smallDegree η ≤ bigDegree b η ∧ BoundedPair a η χ ∧
    ∀ X ∈ sublevel a η (3 * b.g₀ / 2),
      let out := signal a b η χ u X
      Produces a b η χ u X b.ball out ∧
      ∀ other, Produces a b η χ u X B other → other = out

/-- The first choice uses the mixed subtraction. The second uses just the forced
term and is admitted in the exit formulas only off the exceptional set. -/
inductive Extraction where
  | mixed
  | forced

/-- The two possible coefficients qη, both with the exponential vertex factor. -/
def amplitude (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (e : Extraction) (X : Space) : ℝ :=
  let z := signal a b η χ u X
  Real.exp b.Kstar * ‖match e with | .mixed => z.1 | .forced => z.2‖

/-- Values in the maximization in (6.11), restricted to the stated sublevel. -/
def weightedValues (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (e : Extraction) : Set ℝ :=
  (fun X => Real.exp (-a.p * gap a η X / η) * amplitude a b η χ u e X) ''
    sublevel a η b.g₀

/-- Weighted maximum q∗. Its positive attainment is a conclusion. -/
def qStar (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction) : ℝ :=
  sSup (weightedValues a b η χ u e)

/-- mη of (8.1). -/
def mEta (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction) : ℝ :=
  -Real.log (qStar a b η χ u e) / a.p

/-- Pointwise and maximal estimates of §§5–6 and §8.1. The error dη−Qη is absolute.
The positive lower bound for |Qη| is conditional only on the diffusion ratio. -/
def SignalBounds (a : Data) (b : Setup) (χ₀ : ℝ) (d : ℕ) : Prop :=
  ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
    (∀ X ∈ sublevel a η b.g₀,
      let z := signal a b η χ u X
      ‖z.1‖ ≤ K ∧ ‖z.2‖ ≤ K ∧ ‖z.1 - z.2‖ ≤ K * Real.rpow η (1 / 3) ∧
      (a.p ∉ exceptional → k ≤ ‖z.2‖ ∧ k ≤ ‖z.1‖)) ∧
    let q := qStar a b η χ u .mixed
    let m := mEta a b η χ u .mixed
    IsGreatest (weightedValues a b η χ u .mixed) q ∧
    k * Real.rpow η ((d : ℝ) / 2) ≤ q ∧ q ≤ K ∧ -K ≤ m ∧ m ≤ K * L η ∧
    (a.p ∉ exceptional →
      |m| ≤ K ∧ IsGreatest (weightedValues a b η χ u .forced) (qStar a b η χ u .forced) ∧
      k ≤ qStar a b η χ u .forced ∧ qStar a b η χ u .forced ≤ K)

/-! ### Analytic factorization and the exceptional intervals of §6.3 -/

/-- One real center x, radius R and list of complex zeros with multiplicities. -/
structure ZeroDisk where
  x : ℝ
  R : ℝ
  k : ℕ
  Z : Fin k → ℂ

/-- All zeros in the doubled disk are included in (6.10). -/
def FactorDisk (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (d : ℕ) (K : ℝ) (c : ZeroDisk) : Prop :=
  let D := Metric.ball (c.x : ℂ) (2 * c.R)
  c.k ≤ d ∧ (∀ i, c.Z i ∈ D) ∧ ∃ f G : ℂ → ℂ,
    AnalyticOnNhd ℂ f D ∧ AnalyticOnNhd ℂ G D ∧
    (∀ y : ℝ, |y - c.x| < 2 * c.R → (y : Space) ∈ sublevel a η (3 * b.g₀ / 2) ∧
      f y = (signal a b η χ u y).1) ∧
    ∀ z ∈ D, f z = G z * ∏ i, (z - c.Z i) ∧ G z ≠ 0 ∧
      ‖G z‖ + ‖G z‖⁻¹ + ‖deriv G z‖ ≤ K

/-- A finite list of disks. -/
structure Cover where
  m : ℕ
  disk : Fin m → ZeroDisk

/-- The disk choices can depend on η, χ and the trajectory, and are shared by the
pointwise, exceptional-length and integral estimates. -/
abbrev Covers := ℝ → ℝ → Trajectory → Cover

/-- 𝓑η is the union of the open intervals of radius 2η about real parts of the zeros,
including all their translates on the circle. -/
def omitted (η : ℝ) (D : Cover) : Set Space :=
  {X | ∃ i, ∃ j, ∃ y : ℝ, (y : Space) = X ∧ |y - ((D.disk i).Z j).re| < 2 * η}

/-- Proposition 6.6 and the length estimate after (6.11). The real derivative test
includes j = 0, and the same integer d bounds the number of zeros in each disk. -/
def OrderWith (a : Data) (b : Setup) (χ₀ : ℝ) (d : ℕ) (C : Covers) : Prop :=
  ∃ (c r K : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < r ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
    let D := C η χ u
    (∀ x : ℝ, (x : Space) ∈ sublevel a η b.g₀ → ∃ j ≤ d,
      c ≤ ‖iteratedDeriv j (fun y : ℝ => (signal a b η χ u y).1) x‖) ∧
    D.m ≤ N₀ ∧ (∀ i, r ≤ (D.disk i).R ∧ FactorDisk a b η χ u d K (D.disk i)) ∧
    (∀ y ∈ Icc 0 (2 * π), (y : Space) ∈ sublevel a η b.g₀ →
      ∃ i, |y - (D.disk i).x| < (D.disk i).R) ∧
    MeasurableSet (omitted η D) ∧ 2 * π * dx.real (omitted η D) ≤ K * η ∧
    (a.p ∉ exceptional → omitted η D = ∅)

/-! ### The size of the nonconstant polynomial at a real center -/

/-- Values indexed by scale, phase, physical solution and point. -/
abbrev Variations := ℝ → ℝ → Trajectory → Space → ℝ

/-- B_X of Lemma 6.7. Both polynomials in (6.4) enter the sum. Only the constant
terms are removed, and the radius is a = η^(5/4). -/
def variation (η : ℝ) (P : Jet) (S : ℝ → Jet) : ℝ :=
  let D := fun i j => (P i 0 j - S 0 i 0 j) / (Real.rpow η (8 / 3) : ℂ)
  ∑ j ∈ Finset.Icc 1 (smallDegree η),
    (‖D .direct j‖ + ‖D .reflected j‖) * Real.rpow η (5 / 4) ^ j

/-- The variation is the same for every realization of the exact construction.
Prepared supplies an actual solution in the ball b.ball. -/
def VariationLaw (a : Data) (b : Setup) (χ₀ : ℝ) (V : Variations) : Prop :=
  ∀ B ≥ b.ball, Uniform a χ₀ fun η χ u =>
    ∀ X ∈ sublevel a η (3 * b.g₀ / 2), ∀ F U, Transport a b η χ X u F U →
      let P := truncate (smallDegree η) (U (xf a b η χ (tx a η X)))
      ∀ S, Mixed a b η χ X P B S → V η χ u X = variation η P S

/-- Upper bound A_X from (6.11). -/
def localUpper (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) : ℝ :=
  Real.exp (-b.Kstar + a.p * gap a η X / η) * qStar a b η χ u .mixed

/-- Lemma 6.7, near the minimum and away from the possible complex zeros. The latter
bound extends a distance η/2 inside the real domain, with comparable modulus. -/
def TwoScales (a : Data) (b : Setup) (χ₀ : ℝ) (d : ℕ) (C : Covers) (V : Variations) : Prop :=
  (∀ C₀ : ℝ, ∃ K > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    ∀ X ∈ sublevel a η (C₀ * η * L η),
      let A := localUpper a b η χ u X
      ‖(signal a b η χ u X).1‖ ≤ A ∧ V η χ u X ≤ K * Real.rpow η (3 / 4) * L η * A) ∧
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
    let D := fun X => ‖(signal a b η χ u X).1‖
    ∀ x : ℝ, (x : Space) ∈ sublevel a η b.g₀ → (x : Space) ∉ omitted η (C η χ u) →
      ∀ y : ℝ, |y - x| ≤ η / 2 → (y : Space) ∈ sublevel a η (3 * b.g₀ / 2) →
        c * η ^ d ≤ D y ∧ V η χ u y ≤ K * Real.rpow η (1 / 4) * D y ∧
          c * D x ≤ D y ∧ D y ≤ K * D x

/-- The precise test (7.9) for applicability of scalar growth. -/
def Usable (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (V : Variations)
    (X : Space) (c K D₀ : ℝ) : Prop :=
  let d := ‖(signal a b η χ u X).1‖
  c * Real.rpow η D₀ ≤ d ∧ V η χ u X ≤ K * Real.rpow η (1 / 10) * d

/-- Actual real-axis comparison (7.5), using the two exact real amplitudes,
including the regular triangle away from the minimum. -/
def RealWaves (a : Data) (b : Setup) (χ₀ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    ∀ A, CarrierPair a η χ A → ∀ X : Space,
      let near := X ∈ sublevel a η b.g₀
      let left := if near then xi b (tx a η X) else tStar a η - b.h₀
      let right := if near then xf a b η χ (tx a η X)
        else tStar a η + b.g₀ / 2 + (a.Y - b.Kstar * η) / a.p
      left < right ∧ ∀ t ∈ Icc left right,
        let sum := fourier (N a η) X * A .plus t X + fourier (-N a η) X * A .minus t X
        slow a η t ∈ a.window ∧
          ‖u (slow a η t) X - Real.sqrt η • sum‖ ≤ K * Real.rpow η (3 / 2)

/-- The physical time since the vertex and the amplification identity of (7.6)
and §8.2. The factor exp(K∗) in qη is essential. This is the linear growth factor
of the free component before saturation. -/
def GrowthClock (a : Data) (b : Setup) (χ₀ : ℝ) : Prop :=
  Uniform a χ₀ fun η χ u =>
    ∀ X ∈ sublevel a η b.g₀, ∀ h : ℝ,
      let s := sc a η χ + η ^ 3 * h
      let τ := (s - slow a η (xf a b η χ (tx a η X))) / eps η
      let Δ := (h - gap a η X) / η
      τ = 8 * L η / (3 * a.p) + b.Kstar / a.p + Δ ∧
      Real.rpow η (8 / 3) * ‖(signal a b η χ u X).1‖ * Real.exp (a.p * τ) =
        amplitude a b η χ u .mixed X * Real.exp (a.p * Δ)

/-! ### Corrected peak and mass, §8.1 -/

/-- Squared logistic profile (8.2), zero outside the cut or when the coefficient vanishes. -/
def profile (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (e : Extraction) (h : ℝ) (X : Space) : ℝ :=
  let q := amplitude a b η χ u e X
  if X ∈ sublevel a η b.g₀ ∧ q ≠ 0 then
    ((plateau a η)⁻¹ + (q ^ 2)⁻¹ * Real.exp (-2 * a.p * (h - gap a η X) / η))⁻¹
  else 0

/-- The full integrand in (8.3). The incomplete wave energy also contributes outside
the cut, where W = 0. -/
def corrected (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction)
    (A : Waves) (h : ℝ) (X : Space) : ℝ :=
  let W := profile a b η χ u e h X
  let t := (sc a η χ + η ^ 3 * h - s₀ a η) / η ^ 3
  W + η * (1 - W / plateau a η) * (‖A .plus t X‖ ^ 2 + ‖A .minus t X‖ ^ 2)

/-- Corrected spatial mass Iη(h) at slow time s_c + η³ h. -/
def mass (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction)
    (A : Waves) (h : ℝ) : ℝ :=
  ∫ X, corrected a b η χ u e A h X ∂dx

/-! ### Quantitative comparisons for the spatial average -/

/-- The sensitivity W(1−W/Pη) of §8.2. -/
def sensitivity (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (h : ℝ) (X : Space) : ℝ :=
  let W := profile a b η χ u .mixed h X
  W * (1 - W / plateau a η)

/-! ### From physical amplification to saturation and the spatial integral -/

/-- Physical time from the vertex defined by (7.10), used only at points with
the polynomial lower bound (7.9). -/
def thresholdTime (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (X : Space) (v : ℝ) : ℝ :=
  Real.log (v / (Real.rpow η (8 / 3) * ‖(signal a b η χ u X).1‖)) / a.p

/-- Slow time measured τ physical units after the vertex. -/
def fromVertex (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (τ : ℝ) : ℝ :=
  slow a η (xf a b η χ (tx a η X)) + eps η * τ

/-- The two different errors (8.6)–(8.7). The small-level and logarithmic comparisons
start at τ=0 and τ=τ_b respectively. Beyond them the small error is required up to
h=h₁ only at points outside the deleted intervals. -/
def PointComparison (a : Data) (b : Setup) (χ₀ h₁ v : ℝ) (C : Covers) (V : Variations) : Prop :=
  ∀ c K D₀ : ℝ, 0 < c → 0 < K → 0 < D₀ →
    ∃ C₀ > (0 : ℝ), ∀ C₅ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ M > (0 : ℝ),
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀, Usable a b η χ u V X c K D₀ →
      let t := thresholdTime a b η χ u X v
      0 < t ∧ t ≤ C₀ * L η ∧
      Real.rpow η (8 / 3) * ‖(signal a b η χ u X).1‖ * Real.exp (a.p * t) = v ∧
      ∀ τ ≥ (0 : ℝ),
        let s := fromVertex a b η χ X τ
        let h := (s - sc a η χ) / η ^ 3
        let E := |‖u s X‖ ^ 2 - profile a b η χ u .mixed h X|
        let D := sensitivity a b η χ u h X
        (τ ≤ t → s ∈ a.window ∧ E ≤ δ * D + M * η) ∧
        (t ≤ τ → τ - t ≤ C₅ * L η ∨ (X ∉ omitted η (C η χ u) ∧ h ≤ h₁) →
          s ∈ a.window ∧ E ≤ δ * (D + η))

/-- Lemma 7.4. The upper time bound is h₂/η in physical time after τ_b.
The parameter h₁ used in the exit formulas lies below h₂/2. -/
def Persistence (a : Data) (b : Setup) (χ₀ h₁ v : ℝ) (C : Covers) : Prop :=
  ∃ h₂ C₅ K : ℝ, 2 * h₁ < h₂ ∧ 0 < C₅ ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
    ∀ X ∈ sublevel a η (b.g₀ / 2), X ∉ omitted η (C η χ u) →
      ∀ l ∈ Icc (C₅ * L η) (h₂ / η),
        let s := fromVertex a b η χ X (thresholdTime a b η χ u X v + l)
        s ∈ a.window ∧ |‖u s X‖ ^ 2 - plateau a η| ≤ K * Real.rpow η (3 / 2) * (1 + L η)

/-- Equation (8.9) with the original length 2π·dx(𝓑η). The tolerance on the o(η)
term is independent of the fixed coefficient δ on the average sensitivity. -/
def IntegralComparison (a : Data) (b : Setup) (χ₀ h₁ : ℝ) (C : Covers) : Prop :=
  ∃ K > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    ∀ A, CarrierPair a η χ A → ∀ h ∈ Icc 0 h₁,
      let s := sc a η χ + η ^ 3 * h
      let D := ∫ X, sensitivity a b η χ u h X ∂dx
      s ∈ a.window ∧ Integrable (corrected a b η χ u .mixed A h) dx ∧
      Integrable (sensitivity a b η χ u h) dx ∧
      |energy u s - mass a b η χ u .mixed A h| ≤
        δ * D + r * η + K * (2 * π * dx.real (omitted η (C η χ u)))

/-- Lemma 8.2(a), the maximum of (8.2), and the upper bound through (8.8).
The observation bound concerns the genuine PDE on the entire preceding interval. -/
def PeakWindow (a : Data) (b : Setup) (χ₀ : ℝ) : Prop :=
  (∃ K > (0 : ℝ), Uniform a χ₀ fun η χ u => ∀ h : ℝ,
    let W := profile a b η χ u .mixed h
    let s := sc a η χ + η ^ 3 * h
    let m := mEta a b η χ u .mixed
    IsGreatest (Set.range W)
      ((plateau a η)⁻¹ + Real.exp (-2 * a.p * (h / η - m)))⁻¹ ∧
    ∀ X ∈ sublevel a η b.g₀, s ≤ fromVertex a b η χ X 0 →
      W X ≤ K * Real.rpow η (16 / 3)) ∧
  ∀ C₁ : ℝ, ∀ δ > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    let m := mEta a b η χ u .mixed
    let last := sc a η χ + eps η * (m + L η / (2 * a.p) + C₁)
    last ∈ a.window ∧ ∀ s ∈ Icc 0 last, observe .peak u s ≤ Real.sqrt a.p + δ

/-- The same polynomial and disk data govern the usable points, amplification of
the free component, persistence on the real axis and the full integral error.
All estimates concern the given initial value problem. -/
theorem saturation (a : Data) (ha : a.Valid) :
    ArcLaw ∧ ∃ (b : Setup) (χ₀ h₁ ρ₀ v : ℝ) (d : ℕ) (C : Covers) (V : Variations),
      Ranges a χ₀ h₁ ρ₀ ∧ b.Valid a h₁ ∧ 0 < d ∧ 0 < v ∧ v < Real.sqrt a.p / 10 ∧
      Lattice a b.g₀ ∧ NonlinearFlow a χ₀ ∧ Prepared a b χ₀ ∧ SignalBounds a b χ₀ d ∧
      OrderWith a b χ₀ d C ∧ VariationLaw a b χ₀ V ∧ TwoScales a b χ₀ d C V ∧
      RealWaves a b χ₀ ∧ GrowthClock a b χ₀ ∧ PointComparison a b χ₀ h₁ v C V ∧
      Persistence a b χ₀ h₁ v C ∧ PeakWindow a b χ₀ ∧ IntegralComparison a b χ₀ h₁ C := by
  sorry

end DelayedHopf

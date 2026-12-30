module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.Process.HittingTime

/-!
# Nonlinear first exits and advance over the linear solution

Theorem 1.1. First hit means equality at the earliest nonnegative slow time.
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

/-- First equality at or after s = 0. Mathlib uses ⊤ on a miss. -/
def hitTime (j : Observer) (u : Trajectory) (ρ : ℝ) : WithTop ℝ :=
  hittingAfter (fun s (_ : Unit) => observe j u s) {ρ} 0 ()

/-- The infimum is attained in the physical interval. All earlier nonnegative times
are strictly below the level. This also rules out a spurious hit from an extension. -/
def First (a : Data) (j : Observer) (u : Trajectory) (ρ s : ℝ) : Prop :=
  0 ≤ s ∧ s ∈ a.window ∧ hitTime j u ρ = (s : WithTop ℝ) ∧
  observe j u s = ρ ∧ ∀ r ∈ Ico 0 s, observe j u r < ρ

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

/-- {g ≤ h}. Comparing in WithTop excludes common zeros for every finite h. -/
def sublevel (a : Data) (η h : ℝ) : Set Space :=
  {X | arrival a η X ≤ ↑(tStar a η + h)}

/-- Spatial distribution Fη(h) in (1.7). -/
def cdf (a : Data) (η h : ℝ) : ℝ := dx.real (sublevel a η h)

/-- First nominal slow time s_a, equation (1.8). -/
def sa (a : Data) (η : ℝ) : ℝ := slow a η (tStar a η + a.Y / a.p)

/-- Bounded, attained minimum and measurable sublevel sets for small η. -/
def ClockExists (a : Data) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    0 < N a η ∧ IsLeast (times a η) (tStar a η) ∧ |tStar a η| ≤ K ∧
    ∀ h, MeasurableSet (sublevel a η h)

/-- Generalized inverse hη(r) in §1 for 0 < r < 1. -/
def quantile (a : Data) (η r : ℝ) : ℝ := sInf {h | r ≤ cdf a η h}

/-- Spatial delay at the prescribed squared level, divided by the plateau p. -/
def delay (a : Data) (ρ η : ℝ) : ℝ := quantile a η (ρ ^ 2 / a.p)

/-- The quantile is attained and stays strictly inside the short interval, as in (1.11).
The positive margins also guard the real liminf/limsup against unbounded inputs. -/
def QuantileBounds (a : Data) (h₁ ρ : ℝ) : Prop :=
  let q := delay a ρ
  let F := 𝓝[>] (0 : ℝ)
  (∃ l u : ℝ, 0 < l ∧ u < h₁ ∧ ∀ᶠ η in F,
    q η ∈ Icc l u ∧ IsLeast {h | ρ ^ 2 / a.p ≤ cdf a η h} (q η) ∧
    cdf a η (q η) = ρ ^ 2 / a.p) ∧
  0 < liminf q F ∧ liminf q F ≤ limsup q F ∧ limsup q F < h₁

/-- Spatial distribution used to invert (8.11). There are no atoms in the range of
the theorem, and a fixed margin remains above the largest requested squared level. -/
def DistributionBounds (a : Data) (h₁ ρ₀ : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ρ₀ ^ 2 + c ≤ a.p * cdf a η (h₁ / 2) ∧
    (∀ h ∈ Icc 0 h₁, dx {X | arrival a η X = ↑(tStar a η + h)} = 0) ∧
    ∀ h ∈ Icc 0 h₁, ∀ k ∈ Icc h h₁, c * (k - h) ≤ cdf a η k - cdf a η h

/-- Common small-parameter ranges for (1.9)–(1.11) and (7.1). -/
def Ranges (a : Data) (χ₀ h₁ ρ₀ : ℝ) : Prop :=
  0 < χ₀ ∧ 0 < h₁ ∧ 0 < ρ₀ ∧ ρ₀ < Real.sqrt a.p ∧
  ∀ χ : ℝ, |χ| ≤ χ₀ → 0 < a.p - |χ| ∧ a.p ^ 2 + 2 * a.p * χ < 1

/-! ### The two true nonlinear exits -/

/-- Peak exit including the endpoint, vanishing RMS over the entire history, and
the limit of the peak time. C is allowed to depend on the fixed level. -/
def PeakLaw (a : Data) (χ₀ ρ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ δ > (0 : ℝ), Uniform a χ₀ fun η _ u =>
    ∃ s, First a .peak u ρ s ∧ |s - sa a η| ≤ K * eps η * L η ∧
      |s - a.p| < δ ∧ ∀ r ∈ Icc (-a.T) s, observe .rms u r < δ

/-- Distribution law, uniform on the entire closed interval and in χ. -/
def DistributionLaw (a : Data) (χ₀ h₁ : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), Uniform a χ₀ fun η _ u =>
    ∀ h ∈ Icc 0 h₁, let s := sa a η + η ^ 3 * h
    s ∈ a.window ∧ |energy u s - a.p * cdf a η h| < δ

/-- Bulk exit (1.11), its limit, and a two-sided time separation on the η³ scale. -/
def BulkLaw (a : Data) (χ₀ h₁ ρ : ℝ) : Prop :=
  QuantileBounds a h₁ ρ ∧
  ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ δ > (0 : ℝ), Uniform a χ₀ fun η _ u =>
    ∃ s r, First a .peak u ρ s ∧ First a .rms u ρ r ∧
      |r - (sa a η + η ^ 3 * delay a ρ η)| ≤ K * eps η * L η ∧ |r - a.p| < δ ∧
      k * η ^ 3 ≤ r - s ∧ r - s ≤ K * η ^ 3

/-- All conclusions of Theorem 1.1 for the same constants. -/
def LeadingLaws (a : Data) (χ₀ h₁ ρ₀ : ℝ) : Prop :=
  Ranges a χ₀ h₁ ρ₀ ∧ ClockExists a ∧ NonlinearFlow a χ₀ ∧
  (∀ ρ ∈ Ioc 0 (Real.sqrt a.p), PeakLaw a χ₀ ρ) ∧
  DistributionBounds a h₁ ρ₀ ∧ DistributionLaw a χ₀ h₁ ∧
  (∀ ρ ∈ Ioc 0 ρ₀, BulkLaw a χ₀ h₁ ρ)

/-- The same prescribed source, entry, observable and level in both experiments.
The nonlinear hit is strictly earlier with the stated leading coefficient. -/
def Advance (a : Data) (χ₀ : ℝ) (j : Observer) (ρ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), Uniform a χ₀ fun η _ u =>
    WellPosed a η 0 ∧ ∀ v, Mild a η 0 v →
      ∃ s r, First a j u ρ s ∧ First a j v ρ r ∧ s < r ∧
        |(r - s) - η ^ 3 * L η / (2 * a.M)| ≤ K * η ^ 3

/-! ### Meaning of the level in the original units -/

/-- Normalization following (1.2). The same scale multiplies the field, source strength
and measured level. The stated hit times include the possibility of no hit. -/
def Rescaling (a : Data) : Prop :=
  ∀ b : ℂ, b.re < 0 →
    let r := Real.sqrt (-b.re)
    let χ := b.im / b.re
    let a' := {a with μ := r * a.μ}
    0 < r ∧ a'.Valid ∧ a'.p = a.p ∧
      Real.sqrt a'.p / r = Real.sqrt (a.p / (-b.re)) ∧
      ∀ η > (0 : ℝ), ∀ u : Trajectory,
        let v := fun s => r • u s
        (Physical a η b u ↔ Physical a' η (-beta χ) v) ∧
        (Mild a η b u ↔ Mild a' η (-beta χ) v) ∧
        (Mild a η 0 u ↔ Mild a' η 0 v) ∧
        ∀ j, ∀ ρ > (0 : ℝ), hitTime j u ρ = hitTime j v (r * ρ)

/-- Theorem 1.1, the normalization of (1.2), and the comparison on each common range
of levels (pp. 1–3). Positive thresholds are fixed before the sweep rate tends to zero. -/
theorem nonlinearExits (a : Data) (ha : a.Valid) :
    Rescaling a ∧ ∃ χ₀ h₁ ρ₀, LeadingLaws a χ₀ h₁ ρ₀ ∧
      (∀ ρ ∈ Ioc 0 (Real.sqrt a.p), Advance a χ₀ .peak ρ) ∧
      (∀ ρ ∈ Ioc 0 ρ₀, Advance a χ₀ .rms ρ) := by
  sorry

end DelayedHopf

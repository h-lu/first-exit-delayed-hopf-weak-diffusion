module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.Process.HittingTime

/-!
# Linear first exits

Proposition 2.4. The two-band crossing and the PDE crossing are distinguished.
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

/-! ### The matching linear experiment -/

/-- Linear two-band envelope. Peak uses a maximum of a sum of moduli, not a modulus
of a sum. RMS uses disjoint-band energies. -/
def envelope (j : Observer) (A : Side → Space → ℂ) : ℝ :=
  match j with
  | .peak => ⨆ X, ‖A .plus X‖ + ‖A .minus X‖
  | .rms => Real.sqrt (∫ X, ‖A .plus X‖ ^ 2 + ‖A .minus X‖ ^ 2 ∂dx)

/-- Center of the linear crossing in carrier time. -/
def linCenter (a : Data) (η : ℝ) : ℝ := L η / (2 * a.M)

/-- The two-band root equation, restricted to a fixed-radius window. -/
def BandRoot (a : Data) (η : ℝ) (j : Observer) (ρ R t : ℝ) : Prop :=
  |t - linCenter a η| ≤ R ∧ Real.sqrt η * envelope j (incident a η t) = ρ

/-- Proposition 2.4. The same expansion holds in every sufficiently large fixed window.
All constants are chosen before η. The actual hit is for the linear PDE from −T. -/
def LinearLaw (a : Data) (j : Observer) (ρ : ℝ) : Prop :=
  ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      let A := envelope j (Cwave a η)
      k ≤ A ∧ A ≤ K ∧ WellPosed a η 0 ∧
      ∃ t, BandRoot a η j ρ R t ∧ (∀ z, BandRoot a η j ρ R z → z = t) ∧
        |t - (linCenter a η + Real.log (ρ / A) / a.M)| ≤ K * η * L η ∧
        ∀ u, Mild a η 0 u → ∃ s, First a j u ρ s ∧
          |s - slow a η t| ≤ K * η ^ 5 ∧
          |s - slow a η (linCenter a η)| ≤ K * η ^ 3

/-- Exact representation (2.1) and the uniform two-band approximation in the proof
of Proposition 2.4. The real field comparison runs beyond the center of the crossing. -/
def LinearModes (a : Data) : Prop :=
  ∀ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    WellPosed a η 0 ∧ ∀ u, Mild a η 0 u →
      (∀ s ∈ a.window, ∀ j : ℤ,
        let phase := fun z : ℝ => ((z : ℂ) - zeta a η j) ^ 2 / (2 * eps η)
        fourierCoeff (u s) j = (fhat a j / η ^ 2 : ℝ) * Complex.exp (phase s) *
          ∫ z in (-a.T)..s, Complex.exp (-phase z)) ∧
      ∀ t ∈ Icc 0 (linCenter a η + C), slow a η t ∈ a.window ∧
        ∀ X : Space,
          let A := incident a η t
          let U := fourier (N a η) X * A .plus X + fourier (-N a η) X * A .minus X
          ‖u (slow a η t) X - Real.sqrt η • U‖ ≤ K * η ^ 2

/-- Proposition 2.4, including the unique envelope root, (2.10) and (1.12). -/
theorem linearExits (a : Data) (ha : a.Valid) (j : Observer) (ρ : ℝ) (hρ : 0 < ρ) :
    LinearModes a ∧ LinearLaw a j ρ := by
  sorry

end DelayedHopf

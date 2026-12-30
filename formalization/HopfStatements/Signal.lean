module

public import HopfStatements.Core

/-! The Volterra response in the presence of the physical data and lattice, and the
statements depending on it. Share the existing witnesses for the numerals 2 and 3
locally. The factor 6 is first used in the even system in these statements. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

attribute [local instance] Data.Valid._proof_1 Lattice._proof_1

/-- Dirichlet(1/2,1/2,1/2) average of the three odd inputs. -/
def triple (A C : Spectrum) (ξ : ℝ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..(1 - t),
    conv (conv (A (t * ξ)) (A (r * ξ))) (C ((1 - t - r) * ξ)) n /
      ((2 * π * Real.sqrt (t * r * (1 - t - r)) : ℝ) : ℂ)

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

/-- Leading odd term e/√(6z) with the principal branch. -/
def firstOdd (z : ℂ) (n : ℤ) : ℂ := fundamentals n / (6 * z) ^ (1 / 2 : ℂ)

/-- Both sides of the half-plane in (5.6)–(5.7). H₀ has a sharper bound below. -/
def InnerBounds (a : Data) (b : Setup) (V : Inner) : Prop :=
  let h := V.input a .direct
  let k := V.input a .reflected
  ∃ B > (0 : ℝ), ∀ z : ℂ, b.Kstar ≤ z.re →
    let r := ‖z‖
    let D := B * (1 + Real.log r) / Real.rpow r (3 / 2)
    Moment (fun n => V.A z n - firstOdd z n) D ∧
    Moment (fun n => V.C z n - firstOdd z n) D ∧
    Moment (fun n => if n = 0 then 0 else V.H z n) (B / r) ∧
    Moment (fun n => V.K z n - if n = 0 then k else 0) (B / r) ∧
    ‖V.H z 0 - h‖ ≤ B / Real.rpow r (2 / 3) ∧
    (z.im ≤ 0 → ‖V.H z 0 - h‖ ≤ B * (1 + Real.log r) / r)

/-- Transform of the odd remainder. The leading term has its own exact inverse.
The factor exp(κξ) restores the translation removed in the normalized OddSystem. -/
def Unnormalized (F : ℂ → Modes) (A : Spectrum) (γ : ℝ) (κ : ℂ) : Prop :=
  ∀ n : ℤ, ∀ ξ ∈ Ioc (0 : ℝ) 1,
    let f := fun v : ℝ =>
      let z := vertical γ v
      Complex.exp (Complex.I * v * ξ) * (F z n - firstOdd z n)
    Integrable f volume ∧
      Complex.exp (κ * ξ) * A ξ n = fundamentals n +
        (Real.sqrt (6 * π * ξ) * Real.exp (γ * ξ) / (2 * π) : ℝ) * ∫ v, f v

/-- Recover the translation from the actual limiting odd fields on vertical lines,
using both fields together and the same origin. -/
def Translation (a : Data) (b : Setup) (V : Inner) (κ : ℂ) : Prop :=
  ∃ A C, OddSystem (arc a.p) A C ∧
    ∀ γ > b.Kstar, Unnormalized V.A A γ κ ∧ Unnormalized V.C C γ κ

/-- Lemma 5.3 and Propositions 5.6 and 5.8 for any convergent sequence of fields. -/
def SentSignal (a : Data) (b : Setup) (w : ℕ → Sample) (V : Inner) : Prop :=
  let h := V.input a .direct
  let k := V.input a .reflected
  h ≠ 0 ∧ ‖k / h‖ = Real.exp (π * a.p) ∧
    ∃ S κ : ℂ, Outgoing a b V S ∧ Translation a b V κ ∧
      (∀ t, Translation a b V t → t = κ) ∧
      (Tendsto (fun j => (w j).Q a b) atTop (𝓝 0) ↔ S = 0) ∧
      Complex.exp κ * (h * ell₁ a.p + k * ell₂ a.p) =
        -Complex.I * Complex.Gamma (1 / 3) / (2 * π) * S ∧
      (a.p ∉ exceptional → S ≠ 0)

/-- Extraction from the actual moving triangles. The existence of the input
samples and of a convergent subsequence are conclusions. The conclusions about
the limit apply to every convergent subsequence, with varying X and χ. -/
def RadiationLaw (a : Data) (b : Setup) (χ₀ : ℝ) : Prop :=
  (∀ X, (forcing a X).im = 0 ∧ 0 < (forcing a X).re) ∧
  (Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
    ∃ F U r t, Transport a b η χ X u F U ∧ MatchPhase a η χ X r t) ∧
  ∀ w : ℕ → Sample, Tendsto (fun j => (w j).η) atTop (𝓝[>] (0 : ℝ)) →
    Tendsto (fun j => (w j).χ) atTop (𝓝 0) → (∀ᶠ j in atTop, (w j).Valid a b) →
    (∃ (φ : ℕ → ℕ) (V : Inner), StrictMono φ ∧ Converges a b (w ∘ φ) V) ∧
    ∀ V, Converges a b w V →
      InnerSystem a b V ∧ InnerBounds a b V ∧ SentSignal a b w V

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

/-- The full complex combination (6.8), retaining η^(-iχ) in a joint limit. -/
def interference (a : Data) (η χ : ℝ) (X : Space) : ℂ :=
  ell₁ a.p + arc a.p * Real.exp (π * a.p) * Complex.exp (-Complex.I * χ * Real.log η) *
    polar a η χ X .plus * polar a η χ X .minus * ell₂ a.p

/-- Corollary 6.5 with a moving spatial point, along every positive sequence tending
to zero and every phase sequence tending to zero. This is an equivalence of limits. -/
def PhaseTest (a : Data) (b : Setup) : Prop :=
  ∀ (η χ : ℕ → ℝ) (X : ℕ → Space) (u : ℕ → Trajectory),
    Tendsto η atTop (𝓝[>] (0 : ℝ)) → Tendsto χ atTop (𝓝 0) →
    (∀ᶠ n in atTop, X n ∈ sublevel a (η n) b.g₀ ∧ Mild a (η n) (-beta (χ n)) (u n)) →
    (Tendsto (fun n => (signal a b (η n) (χ n) (u n) (X n)).1) atTop (𝓝 0) ↔
      Tendsto (fun n => interference a (η n) (χ n) (X n)) atTop (𝓝 0))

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

/-- Uniformly finite order of spatial cancellation. -/
def FiniteOrder (a : Data) (b : Setup) (χ₀ : ℝ) (d : ℕ) : Prop :=
  ∃ C : Covers, OrderWith a b χ₀ d C

/-- Corrected RMS estimate (8.5). K controls the general error, arbitrary δ controls
the little-o error off (5.19). The same root is within Oρ(η L) of the spatial quantile. -/
def RefinedBulk (a : Data) (b : Setup) (χ₀ h₁ ρ₀ : ℝ) (e : Extraction) : Prop :=
  ∀ ρ ∈ Ioc 0 ρ₀, ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ δ > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    ∀ A, CarrierPair a η χ A →
      ∃ H s, MassRoot a b η χ u e A h₁ ρ H ∧ H ∈ Ioo r (h₁ / 2) ∧ First a .rms u ρ s ∧
        |H - delay a ρ η| ≤ K * η * L η ∧
        let err := |s - (sc a η χ + η ^ 3 * H)|
        err ≤ K * eps η ∧ (a.p ∉ exceptional → err ≤ δ * eps η)

/-- Exclusion for every fixed level above the endpoint, through the indicated
inclusive horizons. The longer horizon applies off (5.19). -/
def NoEarlyLargePeak (a : Data) (χ₀ h₁ : ℝ) : Prop :=
  ∀ ρ > Real.sqrt a.p, ∀ K > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    let below := fun r => r ∈ a.window ∧ ∀ s ∈ Icc 0 r, observe .peak u s < ρ
    below (sc a η χ + eps η * (L η / (2 * a.p) + K)) ∧
    (a.p ∉ exceptional → below (sc a η χ + h₁ * η ^ 3))

/-- (8.9) after bounding the omitted length by O(η), zero off the exceptional set,
and (8.10)–(8.13). The slope lower bound is away from h = 0. -/
def MassComparison (a : Data) (b : Setup) (χ₀ h₁ : ℝ) : Prop :=
  (∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ δ > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    ∀ A, CarrierPair a η χ A → ∀ h ∈ Icc 0 h₁,
      let s := sc a η χ + η ^ 3 * h
      let I := mass a b η χ u .mixed A
      let D := ∫ X, sensitivity a b η χ u h X ∂dx
      let cut := C * η * L η
      let loss := if a.p ∈ exceptional then K * η else 0
      s ∈ a.window ∧ Integrable (corrected a b η χ u .mixed A h) dx ∧
      Integrable (sensitivity a b η χ u h) dx ∧
      |energy u s - I h| ≤ δ * D + δ * η + loss ∧
      |I h - a.p * cdf a η h| < δ ∧
      a.p * cdf a η (h - cut) - K * η ≤ I h ∧
      I h ≤ a.p * cdf a η (h + cut) + K * η ∧
      ∃ v, HasDerivAt I v h ∧ |v - massSlope a b η χ u A h| ≤ K * η) ∧
  ∀ h' ∈ Ioo 0 h₁, ∃ k > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    ∀ h ∈ Icc h' h₁, k * η ≤ ∫ X, sensitivity a b η χ u h X ∂dx

/-- Final paragraph of the proof of (8.5). This implication is used only off 𝓟.
The two mass functions use the same waves, h and triangle parameters. -/
def Replacement (a : Data) (b : Setup) (χ₀ h₁ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ δ > (0 : ℝ), Uniform a χ₀ fun η χ u =>
    (∀ X ∈ sublevel a η b.g₀,
      let z := signal a b η χ u X
      z.1 ≠ 0 ∧ |‖z.2‖ / ‖z.1‖ - 1| ≤ K * Real.rpow η (1 / 3)) ∧
    |mEta a b η χ u .forced - mEta a b η χ u .mixed| ≤ δ ∧
    ∀ h ∈ Icc 0 h₁,
      let D := sensitivity a b η χ u h
      (∀ X, |profile a b η χ u .forced h X - profile a b η χ u .mixed h X| ≤ δ * D X) ∧
      ∀ A, CarrierPair a η χ A → ∃ v w : ℝ,
        HasDerivAt (mass a b η χ u .mixed A) v h ∧
        HasDerivAt (mass a b η χ u .forced A) w h ∧
        |v - w| ≤ δ * (∫ X, D X ∂dx) / η

end DelayedHopf

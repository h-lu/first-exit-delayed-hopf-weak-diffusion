module

public import HopfSolutions.Proof.PatchDefect

/-! Joint continuity of the finite derivative and boundedness on compact cylinders. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

local notation "s₁" => (fromVertex a b η χ X)
local notation "N₁" => (N a η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "R₁" => (Band.force a b η χ X)
local notation "t₁" => (tick a b η χ X)
local notation "p₁'" => (path a b η χ X m U)
local notation "p₂'" => (velocity a b η χ X S m U)
local notation "I₁" => (Icc (s₁ 0) (s₁ T))

lemma cubic_cont (g₁ : Run a b η χ X S m P T U) (i n d) :
    ContinuousOn (fun t => cubic (U t) i n d) (Icc 0 T) := by
  simp only [finite_cubic (g₁.kept _)]
  exact continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
    (continuousOn_finsetSum _ fun _ _ => (g₁.cont _ _ _).mul (g₁.cont _ _ _)).mul (g₁.cont _ _ _)

lemma force_cont (g₁ : Run a b η χ X S m P T U) (i n d) :
    ContinuousOn (fun t => R₁ t (U t) i n d) (Icc 0 T) := by
  have hv : ContinuousOn (fun t => (s₁ t:ℂ)) (Icc 0 T) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  simp only [force,fastRhs]
  exact (((((hv.sub continuousOn_const).sub continuousOn_const).mul (g₁.cont _ _ _)).add
    (continuousOn_const.mul ((continuousOn_const.mul (g₁.cont _ _ _)).add
    (continuousOn_const.mul (g₁.cont _ _ _))))).sub
    (continuousOn_const.mul (cubic_cont g₁ _ _ _))).add continuousOn_const

lemma partial_cont (S m N₀ X P) : Continuous (partialSum S m N₀ X P) := by
  apply continuous_finsetSum
  intro n _
  exact (continuous_iff_continuousAt.mpr
    (fun Z => (phase_d N₀ X Z n).continuousAt)).mul
      (continuous_finsetSum _ (fun d _ =>
        continuous_const.mul (Complex.continuous_ofReal.pow d)))

lemma joint (g₁ : Run a b η χ X S m P T U) (r) :
    ContinuousOn (fun z : ℝ × ℝ => partialSum S m N₁ X (R₁ z.1 (U z.1)) z.2)
      (Icc 0 T ×ˢ Icc (-r) r) := by
  apply continuousOn_finsetSum
  intro n _
  have hc : Continuous (fun Z => Rebuild.phase N₁ X Z n) :=
    continuous_iff_continuousAt.mpr fun Z => (phase_d N₁ X Z n).continuousAt
  apply (hc.comp continuous_snd).continuousOn.mul
  apply continuousOn_finsetSum
  intro d _
  exact ((force_cont g₁ .direct n d).comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (Icc (0:ℝ) T ×ˢ Icc (-r) r) (Icc 0 T) from fun _ hz => hz.1)).mul (((Complex.continuous_ofReal.comp continuous_snd).pow d).continuousOn)

lemma finite_slope (he : 0 < η) (g₁ : Run a b η χ X S m P T U) (r) :
    ∃ A, ∀ s ∈ Ioo (s₁ 0) (s₁ T), ∀ Z ∈ Icc (-r) r, ‖p₂' s Z‖ ≤ A := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (joint g₁ r)
  refine ⟨‖1/eps η‖*A,fun s hs Z hz => ?_⟩
  rw [velocity,norm_smul]
  exact mul_le_mul_of_nonneg_left (hA (t₁ s,Z) ⟨tick_in he (mem_Icc_of_Ioo hs),hz⟩)
    (norm_nonneg _)


lemma physical_path (he : 0 < η) (hr : 0 < r) (g₁ : Run a b η χ X S m P T U)
    (hb : ∀ t ∈ Icc 0 T, Budget m r A (U t)) (hz : R ≤ r) :
    LocalPDE.Path (s₁ 0) (s₁ T) R A p₁' p₂' := by
  refine ⟨fun s _ => (smooth (g₁.kept (t₁ s)) N₁ X).1.continuous,
    fun z _ s hs => (path_deriv he g₁ hs z).continuousAt.continuousWithinAt,
    fun s _ => (smooth (g₁.kept (t₁ s)) N₁ X).1,
    fun s _ => (partial_cont S m N₁ X (R₁ (t₁ s) (U (t₁ s)))).const_smul (1/eps η:ℝ),
    fun _ hs z _ => path_deriv he g₁ (mem_Icc_of_Ioo hs) z,?_,finite_slope he g₁ R⟩
  intro s hs z hZ
  exact draw_bound hr ((abs_le.mpr hZ).trans hz) (hb _ (tick_in he hs)) _ _

end Patch
end DelayedHopf

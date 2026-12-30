module

public import HopfSolutions.Proof.ScaledSlaveBounds

/-! Horizontal relaxation, keeping the entry transient as an additive uniformly small term. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}
variable {f₀ g₀ : ℂ → Field.Series} {P₀ : ℂ → Field.Packet}

variable {Q₀ : ℂ → Field.Packet} {M : ℝ}

def slaveCost (a : Data) (K M : ℝ) := M + (slaveFee K * ratioBound a ^ 6)/a.p

def slaveSize (η r : ℝ) := η + fraction η r ^ 7 * amp r

lemma Range.slave (h : Range η r) :
    slaveSize η r = η + η*(fraction η r^3*amp r^3) := by
  unfold slaveSize
  rw [show fraction η r^7 = fraction η r^4 * fraction η r^3 by ring,← h.ratio]
  ring

lemma Earlier.cost (h : Earlier a η r R) (hk : 0 ≤ K) :
    slaveFee K * (fraction η R ^ 3 * amp R ^ 3) ≤
      slaveFee K * ratioBound a ^ 6 * (fraction η r ^ 3 * amp r ^ 3) := by
  have h₁ := h.prev.fp
  have h₂ := h.prev.ap
  have h₃ := slaveFee_nn hk
  calc
    _ ≤ slaveFee K * ((ratioBound a*fraction η r)^3 * (ratioBound a*amp r)^3) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_left₀ h₁.le h.frac _) (pow_le_pow_left₀ h₂.le h.height _)
        (pow_pos h₂ _).le (pow_pos (h₁.trans_le h.frac) _).le) h₃
    _ = _ := by ring

lemma damp_cost {c D : ℝ} (he : 0 < η) (hp : 0 < c) (hm : 0 ≤ M) (hk : 0 ≤ K) (hd : 0 ≤ D) :
    M*η ≤ (M+K/c)*(η+η*D) ∧ K*D ≤ c/η*((M+K/c)*(η+η*D)) := by
  have hv : 0 ≤ M+K/c := by positivity
  constructor
  · exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
      (by positivity)) he.le hv
  apply (amplify he hm hp _ hd).trans
  rw [mul_assoc (M+K/c)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left he.le) hv) (by positivity)

def AlongStage (a : Data) (b : Setup) (η χ : ℝ) (F : Frame) (U₀ : ℂ → Jet)
    (z : ℂ) (I : Set ℝ) (κ K : ℝ) (P₀ Q₀ : ℂ → Field.Packet) : Prop :=
  ∀ s ∈ I, let t := along z 1 s
    Stage a b η χ t κ (F.rad b η s) (F.dist a t) K (P₀ t) (Q₀ t) (U₀ t) ∧
    PacketD P₀ (Q₀ t) t ∧
    Each (bigDegree b η) (F.rad b η s) (carriers η (U₀ t) - P₀ t)
      (provisional η (F.dist a t))

theorem Route.slaved (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 (Icc x y))
    (hh : Shape a b η H F) (hk : 2 ≤ b.Kstar) (hxy : x ≤ y)
    (hb : AlongStage a b η χ F U₀ z (Icc x y) κ K P₀ Q₀)
    (hm : 0 ≤ M) (hx : Mass (bigDegree b η) (F.rad b η x)
      (deviation a η χ (P₀ (along z 1 x)) (U₀ (along z 1 x))) (M*η)) :
    Mass (bigDegree b η) (F.rad b η y)
      (deviation a η χ (P₀ (along z 1 y)) (U₀ (along z 1 y)))
      (slaveCost a K M * slaveSize η (F.dist a (along z 1 y))) := by
  have hy : y ∈ Icc x y := ⟨hxy,le_rfl⟩
  have hu := (hb y hy).1
  have hr := hu.range
  have hK := hu.toBudget.Kpos
  have hL := slaveFee_nn hK.le
  have hc := damp_cost hr.ep hh.valid.p_pos hm (mul_nonneg hL (pow_nonneg
    (zero_le_one.trans (ratio_one hh.valid)) 6))
    (mul_nonneg (pow_nonneg hr.fp.le 3) (pow_nonneg hr.ap.le 3))
  rw [hr.slave,slaveCost]
  have hd := h.slaving (P₀ := P₀) (Q₀ := Q₀) (fun s hs => (hb s hs).2.1)
  apply mass_unproject ((tail_lines (h.lines hy) _ _).sub (slave_lines _ _ _ _))
  apply h.damp hxy hd hx.cut _ hc.1 hc.2
  intro s hs
  have he := (h.earlier hh hk hs hy hs.2).cost hK.le
  exact (((hb s hs).1.load (hb s hs).2.2 X).mono he).bound

end Scaled
end DelayedHopf

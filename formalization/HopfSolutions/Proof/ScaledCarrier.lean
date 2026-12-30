module

public import HopfSolutions.Proof.ScaledForcing

/-! Exact projected carrier equation with a uniform bound on the inhomogeneity. -/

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


variable {E : Field.Packet} {M : ℝ}

def driftError (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (t : ℂ)
    (P E : Field.Packet) (J : Jet) : Field.Packet := fun i j =>
  let n := lane i j
  (Growth.principal a η χ X m t i n - i.coeff a.lam) • carriers η J i j +
    spaceTerm a η i n (project m (P i j)) +
      nonlinear a η χ P J i n - E i j

def react (χ : ℝ) (P Q : Field.Packet) : Field.Packet := fun i j =>
  (-i.coeff (beta χ)) • tangent (duo 1 P) (duo 1 Q) i (lane i j)

def error (η : ℝ) (P : Field.Packet) (J : Jet) := carriers η J - P

def projected (m : ℕ) (P : Field.Packet) : Field.Packet := fun i j => project m (P i j)

lemma projected_error (hs : Short m J) (η : ℝ) (P : Field.Packet) (i : Channel) (j : Side) :
    projected m (error η P J) i j = carriers η J i j - project m (P i j) := by
  funext d
  by_cases hd : d ≤ m
  · simp [error,projected,project_at hd]
  simp [projected,project,hd,carriers,hs _ _ d (not_le.mp hd)]

lemma carrier_split (hJ : Lines J) (hs : Short m J) (hd : d ≤ m)
    (hQ : Q i j = Field.Fp a χ P i j + (η:ℂ) • Field.Gp a χ P i j + E i j)
    (X : Space) (t : ℂ) :
    let n := lane i j
    let D := error η P J
    let f := projected m D i j
    Growth.principal a η χ X m t i n * carriers η J i j d +
      (spaceTerm a η i n (carriers η J i j) d + loadPart η χ true J i n d) - Q i j d =
        i.coeff a.lam * f d + (spaceTerm a η i n f d +
          (react χ P D i j d + driftError a η χ X m t P E J i j d)) := by
  have hh := nonlinear_eq hJ a η χ P i j d
  dsimp only
  rw [hQ,← carrier_law,hh,projected_error hs]
  simp only [spaceTerm,spatial_sub,driftError,react,error,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,project_at hd]
  ring

def carrierCost (K M : ℝ) := K^2 + K^2 + nonlinearCost K M + K

lemma Stage.inhomogeneous (h : Stage a b η χ t κ w r K P Q J)
    (hp : Each (bigDegree b η) w (carriers η J - P) (provisional η r))
    (hm : 0 ≤ M) (hd : Mass (bigDegree b η) w
      (deviation a η χ P J) (M * slaveSize η r))
    (hE : Each (bigDegree b η) w E (K*price η r)) (X : Space) :
    Each (bigDegree b η) w (driftError a η χ X (bigDegree b η) t P E J)
      (carrierCost K M * price η r) := by
  intro i j
  have hw := h.radius.le
  have ha := h.range.ap
  have he := h.range.ep
  have hK := h.toBudget.Kpos
  have hu : pnorm (bigDegree b η) w (carriers η J i j) ≤ K*amp r := by
    rw [carriers_at]
    exact h.odd.single hw _ _
  have hs := analytic_cost h.room h.scale h.range.small hw h.spare
    ((lane_abs i j).le.trans (by decide : (1:ℤ) ≤ 3)) i (h.main i j)
  have ht := h.slope.one χ X (bigDegree b η) i _ (lane_abs i j)
  have hv := (h.nonlinear_bound hp hm hd).single hw i (lane i j)
  have hp₁ := mul_le_mul ht hu (pnorm_nn hw _ _) (by positivity)
  have hp₂ := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.cost
    (div_nonneg he.le h.range.rp.le)) (mul_pos hK ha).le)
  rw [← h.range.f4,← h.range.ratio] at hp₂
  apply (pnorm_diff hw ..).trans
  apply (add_le_add (pnorm_add hw ..) (hE i j)).trans
  apply (add_le_add (add_le_add (pnorm_add hw ..) hv) le_rfl).trans
  rw [pnorm_scale,spaceTerm]
  unfold carrierCost
  linarith only [hp₁,hp₂,mul_le_mul_of_nonneg_left h.range.three_le (sq_nonneg K),
    mul_le_mul_of_nonneg_left h.range.one_le (sq_nonneg K)]


variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}
variable {f₀ g₀ : ℂ → Field.Series} {P₀ : ℂ → Field.Packet}

variable {Y₀ : ℝ → Field.Packet}

def passageError (η : ℝ) (P₀ : ℂ → Field.Packet) (U₀ : ℂ → Jet) (z : ℂ) (s : ℝ) :=
  error η (P₀ (along z 1 s)) (U₀ (along z 1 s))

def Evolution (a : Data) (η χ : ℝ) (m : ℕ) (P E : Field.Packet)
    (Y₀ : ℝ → Field.Packet) (I : Set ℝ) (s : ℝ) :=
  ∀ i j d, d ≤ m → HasDerivWithinAt (fun y => Y₀ y i j d)
    (i.coeff a.lam * Y₀ s i j d + (spaceTerm a η i (lane i j) (project m (Y₀ s i j)) d +
      (react χ P (Y₀ s) i j d + E i j d))) I s

theorem Route.carrier_law (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 I) (hs : s ∈ I)
    (hd : PacketD P₀ Q (along z 1 s))
    (hQ : ∀ i j, Q i j = Field.Fp a χ (P₀ (along z 1 s)) i j +
      (η:ℂ) • Field.Gp a χ (P₀ (along z 1 s)) i j + E i j) :
    let t := along z 1 s
    Evolution a η χ (bigDegree b η) (P₀ t)
      (driftError a η χ X (bigDegree b η) t (P₀ t) E (U₀ t))
      (passageError η P₀ U₀ z) I s := by
  dsimp only
  intro i j d hw
  have hh := (hd i j).on_line d
  rw [one_mul] at hh
  have hc := (h.carrier_D hs hw i j).fun_sub hh.hasDerivWithinAt
  rw [carrier_split (h.lines hs) (h.short hs) hw (hQ i j)] at hc
  simpa only [projected,project_at hw,passageError,error,Pi.sub_apply] using hc
end Scaled
end DelayedHopf

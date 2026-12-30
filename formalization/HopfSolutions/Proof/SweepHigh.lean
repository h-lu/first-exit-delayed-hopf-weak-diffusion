module

public import HopfSolutions.Proof.SweepDamping

/-! Common bounds for the even and odd tails on every moving horizontal segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z ξ : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}
variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}
variable {T D : ℝ → Jet} {L M A₀ : ℝ}
variable {P₀ Q₀ : ℂ → Field.Packet} {E : Field.Packet}

lemma Route.earlier (h : Route a b η χ χ₀ B X ξ F G U₀ V₀ u z 1 I)
    (hs : Shape a b η H F) (hk : 2 ≤ b.Kstar) (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) : Earlier a η (F.dist a (along z 1 y)) (F.dist a (along z 1 x)) :=
  ⟨hs.valid,⟨hs.pos,hs.dist_eta hk (h.triangle_at hy),dist_cap ..⟩,
    ⟨hs.pos,hs.dist_eta hk (h.triangle_at hx),dist_cap ..⟩,
    horizontal_dist hs (h.triangle_at hy) (h.triangle_at hx)
      (by rwa [(one_slope hs.valid).re,(one_slope hs.valid).re]) (by simp [along])⟩

set_option maxHeartbeats 440000 in
theorem Route.high_bound (h : Route a b η χ χ₀ B X ξ F G U₀ V₀ u z 1 (Icc x y))
    (hh : Shape a b η H F) (hk : 2 ≤ b.Kstar) (hxy : x ≤ y)
    (hb : OnRoute a b η F U₀ z 1 (Icc x y) K)
    (hx : Control (bigDegree b η) (F.rad b η x) freq (tail q η (U₀ (along z 1 x))) (K*η)) :
    Mass (bigDegree b η) (F.rad b η y) (tail q η (U₀ (along z 1 y)))
      (highCost a χ₀ K * η * amp (F.dist a (along z 1 y))^(order q)) := by
  have hy : y ∈ Icc x y := ⟨hxy,le_rfl⟩
  have hg := hb y hy
  let A := amp (F.dist a (along z 1 y))
  have hA : 1 ≤ A := hg.range.a1
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hp := hh.valid.p_pos
  have he := hh.pos
  have hc := (abs_nonneg χ).trans h.slice.phase
  have hK := hg.Kpos
  have hQ := ratio_one hh.valid
  let L := (1+χ₀)*(4*K^3*ratioBound a ^ 3)
  refine ⟨tail_lines (h.lines hy) _ _,h.damp (T := fun s => tail q η (U₀ (along z 1 s))) (D := fun s => loadPart η χ q (U₀ (along z 1 s))) (q := q) (K := K*η) (H := highCost a χ₀ K * η * A^(order q)) hxy (h.tails q) hx (M := L*A^(order q)) ?_ ?_ ?_⟩
  · intro s hs i
    have ht := (h.earlier hh hk hs hy hs.2).height
    apply (((hb s hs).loads h.slice.phase q).bound i).le
    have hp₀ := (hb s hs).range.ap
    change (1+χ₀)*(4*K^3*amp (F.dist a (along z 1 s))^order q) ≤ L*A^order q
    calc
      _ ≤ (1+χ₀)*(4*K^3*(ratioBound a*A)^order q) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp₀.le ht _) (by positivity)) (by positivity)
      _ = (1+χ₀)*(4*K^3*ratioBound a ^ order q)*A^order q := by rw [mul_pow]; ring
      _ ≤ _ := by
        dsimp only [L]
        have ho : order q ≤ 3 := by cases q <;> decide
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ ho) (by positivity))
          (by positivity)) (by positivity)
  · apply (mul_le_mul_of_nonneg_right (high_ge hh.valid hc hK.le) he.le).trans
    exact le_mul_of_one_le_right (mul_nonneg (hK.le.trans (high_ge hh.valid hc hK.le)) he.le)
      (one_le_pow₀ hA)
  change L*A^order q ≤ a.p/η*((K+L/a.p)*η*A^order q)
  exact amplify he hK.le hp _ (pow_nonneg hA'.le _)

end Sweep
end DelayedHopf

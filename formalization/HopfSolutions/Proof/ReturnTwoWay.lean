module

public import HopfSolutions.Proof.ReturnFlip

/-! Two-sided comparison for the scalar mode on the upper patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

open Radial
variable {Z f : ℝ → ℂ}

lemma Flow.flip (h : Flow η χ χ₀ K M c Z f (Icc x y)) :
    Flow η (-χ) χ₀ K M (-conj c) (reflected Z) (fun s => f (-s)) (Icc (-y) (-x)) := by
  refine ⟨by simpa using h.lower,by simpa using h.cap,h.rate,h.fee,
    by simpa using h.phase,fun _ hs => reflected_D (h.deriv _ (reverse_mem hs)),
    ?_,?_,?_,?_⟩
  · intro s hs
    simpa [reflected,Complex.mem_slitPlane_iff] using h.slit _ (reverse_mem hs)
  · intro s hs
    simpa [reflected] using h.range _ (reverse_mem hs)
  · intro s hs
    rw [reflected,reverse_turn]
    exact h.sign _ (reverse_mem hs)
  intro s hs
  obtain ⟨u,e,hd,hr,he⟩ := h.steps _ (reverse_mem hs)
  refine ⟨-u,-e,?_,?_,?_⟩
  · rw [neg_mul,← neg_add]
    exact reverse_D hd
  · rw [Complex.neg_re,hr,reflected,reverse_real]
  · simpa [reflected] using he

lemma Flow.ineq (h : Flow η χ χ₀ K M c Z f I) :
    Inequality η χ χ₀ K M c Z (fun x => ‖f x‖) I := by
  refine ⟨h.lower,h.cap,h.rate,h.fee,h.phase,h.deriv,h.slit,h.range,h.sign,
    fun _ _ => norm_nonneg _,?_,?_⟩
  · intro s hs
    obtain ⟨_,_,hd,_⟩ := h.steps s hs
    exact hd.continuousWithinAt.norm
  intro s hs
  obtain ⟨u,e,hd,hr,he⟩ := h.steps s hs
  exact (modulus hd).le (by rw [hr]; exact add_le_add le_rfl he)

lemma Flow.two (h : Flow η χ χ₀ K M c Z f (Icc x y)) (hxy : x ≤ y)
    (hδ : 0 < δ) (hl : ∀ s ∈ Icc x y, δ ≤ ‖Z s‖) :
    ‖f y‖*power ‖Z y‖ ≤ (‖f x‖*power ‖Z x‖ + M*η*(16*scale3 δ))*expand χ₀ K ∧
    ‖f x‖*power ‖Z x‖ ≤ (‖f y‖*power ‖Z y‖ + M*η*(16*scale3 δ))*expand χ₀ K := by
  refine ⟨propagate h.ineq hxy hδ hl,?_⟩
  have ht : ∀ s ∈ Icc (-y) (-x), δ ≤ ‖reflected Z s‖ :=
    fun s hs => by simpa [reflected] using hl _ (reverse_mem hs)
  simpa only [reflected,Complex.norm_conj,neg_neg] using
    propagate h.flip.ineq (neg_le_neg hxy) hδ ht

end ReturnMap
end DelayedHopf

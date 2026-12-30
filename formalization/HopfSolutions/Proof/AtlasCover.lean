module

public import HopfSolutions.Proof.AtlasRegion

/-! Analytic data for each closed patch and the change of coefficients on overlaps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Atlas

open Passage Branch DelayedHopf.Field Taylor

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y : ℝ}
variable {t z w : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}

def Joined (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) (R K : ℝ) :=
  ∀ i j, Disk R (K*η) (fun x => model a η χ W v (X+(x:Space)) t p i j -
    model a η χ W v (X+(x:Space)) t .outer i j)

structure Cover (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (F : Frame) (ρ κ K : ℝ) : Prop where
  outer : ∀ t ∈ triangle a F.left F.right, ρ ≤ F.dist a t →
    ∀ᶠ w in 𝓝 t, PatchData a η χ W v X .outer w (κ*F.dist a t) (F.dist a t) K
  inner : ∀ t ∈ triangle a F.left F.right, ∀ p, p ≠ .outer → Region a F ρ t p →
    Interior a η χ W v X p t (κ*F.dist a t) (F.dist a t) K
  transition : ∀ t ∈ triangle a F.left F.right, ρ ≤ F.dist a t →
    ∀ p, p ≠ .outer → Region a F ρ t p → Joined a η χ W v X p t (κ*F.dist a t) K

lemma Joined.flip (h : Joined a η χ W v X .upper (conj t) R K) :
    Joined a η χ W v X .lower t R K := by
  intro i j
  apply (h i.other j).mirror.congr
  intro x _
  simp only [model,map_sub,extended_flip,starRingEnd_self_apply]

lemma Cover.patch (h : Cover a η χ W v X F₀ ρ κ K)
    (ht : t ∈ triangle a F₀.left F₀.right) (hp : Region a F₀ ρ t p) :
    ∀ᶠ w in 𝓝 t, PatchData a η χ W v X p w (κ*F₀.dist a t) (F₀.dist a t) K := by
  by_cases he : p = .outer
  · subst p; exact h.outer t ht hp
  exact (h.inner t ht p he hp).localData

lemma cover (hout : ∀ t ∈ triangle a F₀.left F₀.right, ρ ≤ F₀.dist a t →
      ∀ᶠ w in 𝓝 t, PatchData a η χ W v X .outer w (κ*F₀.dist a t) (F₀.dist a t) K)
    (hin : ∀ t ∈ triangle a F₀.left F₀.right, Region a F₀ ρ t .upper →
      Interior a η χ W v X .upper t (κ*F₀.dist a t) (F₀.dist a t) K)
    (hj : ∀ t ∈ triangle a F₀.left F₀.right, ρ ≤ F₀.dist a t → Region a F₀ ρ t .upper →
      Joined a η χ W v X .upper t (κ*F₀.dist a t) K) : Cover a η χ W v X F₀ ρ κ K := by
  refine ⟨hout,?_,?_⟩
  · rintro t ht (_|_|_) hp hu
    · contradiction
    · exact hin _ ht hu
    have he := (hin _ (mirror ht) hu).flip
    rwa [dist_conj] at he
  rintro t ht hr (_|_|_) hp hu
  · contradiction
  · exact hj _ ht hr hu
  have he := (hj _ (mirror ht) (by rwa [dist_conj]) hu).flip
  rwa [dist_conj] at he

lemma select {h : ℝ} (ha : a.Valid) (hh : 0 < h) (he : 0 < ε) :
    ∃ ρ > (0:ℝ), Size a h ρ ∧ reach a ρ ≤ ε := by
  have hm : 0 < min (h/4) (min 1 (a.Y/2)) := by have := ha.Y_pos; positivity
  have ht : Tendsto (reach a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_div] using! (eta_tendsto.const_mul 3).div_const a.p
  have hp := lt_min (lt_min zero_lt_one (half_pos ha.Y_pos)) he
  obtain ⟨ρ,hρ,h₁,h₂⟩ := (eta_small.and
    ((eta_tendsto.eventually (gt_mem_nhds hm)).and (ht.eventually (gt_mem_nhds hp)))).exists
  exact ⟨ρ,hρ.1,⟨hρ.1,h₁,(lt_min_iff.mp h₂).1⟩,(lt_min_iff.mp h₂).2.le⟩

end Atlas
end DelayedHopf

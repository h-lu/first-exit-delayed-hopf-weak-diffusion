module

public import HopfSolutions.Proof.MovingDifference

/-! A uniform interface for the polynomial estimates at one center of the family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Moving

open Mobile Taylor Metric Passage Atlas Branch Carrier DelayedHopf.Field
variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s r R x y ε δ κ ρ σ J L : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g T : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {W₀ : Waves} {W : Space → Factors} {V : Quad} {F₀ : Frame}
variable {U : ℝ → Quad} {P Q E : Packet}
open Mobile.Bend
variable {D : ℝ}
def Point (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) (s r K : ℝ) : Prop :=
  ∃ R J σ, View a η χ W V X z p t R J σ s r K

namespace Point
variable (q : Point a η χ W V X z p t s r K)
include q

lemma size (i j) : Disk s (K/Real.sqrt r) (fun y => profile a η χ W V X z p t y i j) := by
  obtain ⟨_,_,_,h⟩ := q
  exact h.values i j

lemma residual (i j) : Disk s (K*η/r^2/Real.sqrt r * weight η r)
    (fun y => remainder a η χ W V X z p t y i j) := by
  obtain ⟨_,_,_,h⟩ := q
  exact h.costs i j

lemma system (i j) :
    let b := Moving.field a η χ W V X z p t
    Moving.velocity a η χ W V X z p t i j =
      Fp a χ b i j + (η:ℂ) • Gp a χ b i j + Moving.residual a η χ W V X z p t i j := by
  obtain ⟨_,_,_,h⟩ := q
  exact h.system i j

lemma differentiate (i j d) :
    HasDerivAt (fun w => Moving.field a η χ W V X z p w i j d)
      (Moving.velocity a η χ W V X z p t i j d) t := by
  obtain ⟨_,_,_,h⟩ := q
  exact h.differentiate i j d

lemma analytic (i j d) : AnalyticAt ℂ (fun w => Moving.field a η χ W V X w p t i j d) z := by
  obtain ⟨_,_,_,h⟩ := q
  exact h.analytic i j d

end Point

structure Interior (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) (s r K : ℝ) : Prop where
  localData : Point a η χ W V X z p t s r K
  side : p ≠ .outer
  slit : distance a η χ X t p ∈ Complex.slitPlane
  norm : ‖distance a η χ X t p‖ = r
  diag : Diag (axis a η χ X z t p) (distance a η χ X t p)
  cost : ∀ i j, ‖axis a η χ X z t p i j‖ ≤ K/Real.sqrt r
  lead : ∀ i j, ‖profile a η χ W V X z p t 0 i j - axis a η χ X z t p i j‖ ≤
    K/Real.sqrt r * weight η r
  deriv : ∀ i j, HasDerivAt (fun w => axis a η χ X z w p i j)
    (axis a η χ X z t p i j * (i.coeff (beta χ)/2)/distance a η χ X t p) t

structure Cover (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad)
    (X : Space) (z : ℂ) (F : Frame) (ρ κ K : ℝ) : Prop where
  patch : ∀ {t p}, t ∈ triangle a F.left F.right → Region a F ρ t p →
    Point a η χ W V X z p t (κ*F.dist a t) (F.dist a t) K
  inner : ∀ t ∈ triangle a F.left F.right, ∀ p, p ≠ .outer → Region a F ρ t p →
    Interior a η χ W V X z p t (κ*F.dist a t) (F.dist a t) K
  transition : ∀ t ∈ triangle a F.left F.right, ρ ≤ F.dist a t →
    ∀ p, p ≠ .outer → Region a F ρ t p → ∀ i j, Disk (κ*F.dist a t) (K*η)
      (fun y => profile a η χ W V X z p t y i j - profile a η χ W V X z .outer t y i j)

lemma cover (ha : a.Valid) (hW : ContinuedFamily a η χ W₀ W)
    (hs : Sheets a η χ W V X F₀ ρ R δ K) (hh : Shift (clock a η X) R J)
    (hκ : 0 < κ) (hc : κ ≤ R/4) (hd : J*κ < δ)
    (hr : ∀ t ∈ triangle a F₀.left F₀.right, 0 < F₀.dist a t) (hz : ‖z‖ < R/2) :
    Cover a η χ W V X z F₀ ρ κ K := by
  have hv (t) (ht : t ∈ triangle a F₀.left F₀.right) (p) (hp : Region a F₀ ρ t p) :
      View a η χ W V X z p t R J (δ*F₀.dist a t) (κ*F₀.dist a t) (F₀.dist a t) K := by
    have h := hr t ht
    exact ⟨⟨ha,⟨_,hW⟩,hh.pos,fun w hw => hs.patch ht hp w
      (by simpa only [dist_eq_norm] using (mem_ball.mp hw).le)⟩,
      ⟨hh,mul_pos hκ h,(mul_le_of_le_one_right hκ.le (dist_cap ..)).trans hc,
        by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hd h⟩,hz⟩
  have hz' := hz.trans (half_lt_self hh.pos)
  refine ⟨fun ht hp => ⟨_,_,_,hv _ ht _ hp⟩,?_,?_⟩
  · intro t ht p hi hp
    have h := hs.inner t ht p hi hp
    exact ⟨⟨_,_,_,hv _ ht _ hp⟩,hi,h.slit,h.norm,axis_diag h hz',
      fun i j => (ext_data (h.cost i j) hz').2,centered (hv _ ht _ hp) h,axis_D h hh.pos z⟩
  intro t ht hu p hi hp
  exact joined (hv _ ht _ hp) (hv _ ht .outer hu) (hs.transition t ht hu p hi hp)

end Moving
end DelayedHopf

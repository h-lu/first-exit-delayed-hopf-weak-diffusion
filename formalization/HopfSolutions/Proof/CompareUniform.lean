module

public import HopfSolutions.Proof.CompareTolerance

/-! Uniform physical stability on moving subintervals, including both time traces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

structure Domain (a : Data) (χ₀ η B K l h r : ℝ) : Prop where
  valid : a.Valid
  upper : 1 ≤ K
  reserve : LocalPDE.reserve a χ₀ K ≤ B
  width : r ∈ Icc 0 period
  narrow : 4*r ≤ 1
  wide : (B+1)*η ≤ r
  ordered : l < h
  window : Icc l h ⊆ a.window
  duration : h-l ≤ η^3*Passage.span a

lemma central (p : Approx a η χ X l h r 1 (Real.exp (-B/η)) u₀ U V)
    (d : Domain a χ₀ η B K l h r) (hc : |χ| ≤ χ₀) (q : Solution a η χ K H u₀)
    (f : Tolerance η B K H D)
    (hg : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r, ‖grad (η^2) (U s) x‖ ≤ D)
    (ht : t ∈ Icc l h) :
    ‖u₀ t X - U t 0‖ ≤ Real.exp (-1/η) := by
  have hr := d.width.1
  have hd := f.edge r d.wide
  have hw := hd.trans (exp_half f.pos f.small ((reserve_large d.valid _ _).trans d.reserve))
  have g := p.error d.valid f.pos hc d.window hr hd d.upper q
  have ht' : t ∈ closure (Ioo l h) := by rw [closure_Ioo d.ordered.ne]; exact ht
  have hi := (g.time 0 ⟨neg_nonpos.mpr hr,hr⟩).norm
  rw [← closure_Ioo d.ordered.ne] at hi
  suffices ‖(lift X u₀-U) t 0‖ ≤ Real.exp (-1/η) by simpa [lift] using this
  refine le_on_closure (g := fun _ => Real.exp (-1/η)) ?_ hi continuousOn_const ht'
  intro s hs
  have hs' := mem_Icc_of_Ioo hs
  exact f.trace ⟨hr,by linarith [d.narrow]⟩ hw ((q.path d.window X r).smooth s hs)
    (p.smooth s hs) (g.bound s hs') (energy_small g f.pos d.reserve d.narrow d.duration hs')
    (q.local_grad X s (inner_window d.window hs) r d.width) (hg s hs)

theorem compare (p : Approx a η χ X l h R 1 (Real.exp (-B/η)) u₀ U V)
    (d : Domain a χ₀ η B K l h r) (hc : |χ| ≤ χ₀) (q : Solution a η χ K H u₀)
    (f : Tolerance η B K H D)
    (hg : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-R) R, ‖grad (η^2) (U s) x‖ ≤ D)
    (ht : t ∈ Icc l h) (hy : |y|+r ≤ R) :
    ‖u₀ t (X+(y:Space)) - U t y‖ ≤ Real.exp (-1/η) := by
  have hh : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r, ‖grad (η^2) (move y U s) x‖ ≤ D :=
    fun s hs x hx => by rw [move_grad]; exact hg s hs _ (move_in hy hx)
  simpa only [move,add_zero] using central (p.move hy) d hc q f hh ht

end LocalPDE
end DelayedHopf

module

public import HopfSolutions.Proof.RigidMoving

/-! Nonvanishing of every local limit of the first selected amplitude. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rigidity

open Theta
open Complex (I)

variable {a : Data} {τ b z c w : ℂ} {x y p ξ α : ℝ}
variable {f g P Q C T : ℂ → ℂ} {N : ℕ → ℤ} {Z : ℕ → ℂ} {D : ℕ → ℝ}

variable {e r : ℕ → ℝ} {χ₀ B : ℝ} {d : Setup} {u : ℕ → Trajectory}

lemma Limits.regular (h : Limits a e r ξ α c) (ha : a.Valid) (hl : Lattice a d.g₀)
    (hx : ∀ᶠ k in atTop, (x:Space) ∈ sublevel a (e k) d.g₀) :
    0 < ‖Packet.wave a ξ α x‖^2 ∧ 0 < ‖Packet.wave a ξ α (-x)‖^2 := by
  obtain ⟨_,v,_,_,_,hv,_,_,hh⟩ := hl.2.2
  have hu : ∀ᶠ k in atTop, ∀ i, v ≤ ‖Cwave a (e k) i x‖ := by
    filter_upwards [h.eta.eventually hh,hx] with k hk hy
    exact (hk.1 x (Clock.sublevel_mono _ _ (by linarith [hl.1] : d.g₀ ≤ 3*d.g₀) hy)).1
  exact ⟨pow_pos (hv.trans_le (ge_of_tendsto (h.plus ha x) (hu.mono fun _ hk => hk .plus))) _,
    pow_pos (hv.trans_le (ge_of_tendsto (h.minus ha x) (hu.mono fun _ hk => hk .minus))) _⟩

theorem interference_nonzero (ha : a.Valid) (law : ArcLaw) (hl : Lattice a d.g₀)
    (he : Tendsto e atTop (𝓝[>] 0)) (hr : Tendsto r atTop (𝓝 0))
    (hx : ∀ᶠ y : ℝ in 𝓝 x, (∀ᶠ k in atTop, (y:Space) ∈ sublevel a (e k) d.g₀) ∧
      Tendsto (fun k => interference a (e k) (r k) y) atTop (𝓝 0)) : False := by
  obtain ⟨φ,ξ,α,c,hφ,h⟩ := limits a he hr
  have h₁ : ell₁ a.p ≠ 0 := by
    intro hz
    have hs := (law.1 a.p ⟨ha.p_pos.le,ha.p_lt_one.le⟩).2.2
    rw [hz,Complex.zero_re] at hs
    norm_num at hs
  apply nonconstant (ξ := ξ) (α := α) ha x (-ell₁ a.p / gain a c)
  filter_upwards [hx] with y hy
  obtain ⟨hz,hw⟩ := h.regular (d := d) ha hl (hφ.tendsto_atTop.eventually hy.1)
  have hu := tendsto_nhds_unique (h.limit ha hz hw) (hy.2.comp hφ.tendsto_atTop)
  have hn : gain a c ≠ 0 := fun h0 => h₁ (by simpa only [h0,zero_mul,add_zero] using hu)
  refine ⟨hz,hw,(eq_div_iff hn).mpr ?_⟩
  linear_combination hu

theorem nonflat (q : Transfer.Choice a χ₀ B d) (law : ArcLaw)
    (he : Tendsto e atTop (𝓝[>] 0)) (hr : Tendsto r atTop (𝓝 0))
    (hu : ∀ᶠ k in atTop, Mild a (e k) (-beta (r k)) (u k))
    (hx : ∀ᶠ y : ℝ in 𝓝 x, (∀ᶠ k in atTop, (y:Space) ∈ sublevel a (e k) (3*d.g₀/2)) ∧
      Tendsto (fun k => (signal a d (e k) (r k) (u k) y).1) atTop (𝓝 0)) : False := by
  apply interference_nonzero (d := Transfer.enlarge d) (x := x)
    q.inner.margins.valid law q.wide_lattice he hr
  filter_upwards [hx] with y hy
  refine ⟨hy.1,(q.wide_test law e r (fun _ => y) u he hr (hy.1.and hu)).mp ?_⟩
  simpa only [Transfer.signal_enlarge] using hy.2

end Rigidity
end DelayedHopf

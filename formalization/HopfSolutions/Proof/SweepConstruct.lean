module

public import HopfSolutions.Proof.SweepSlice

/-! Uniform construction on each fixed disk satisfying the section and time bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
open Growth

theorem construct (ha : a.Valid) (hr : r ∈ Ioc 0 a.σ) (hR : 2*r ≤ R) (hk : 0 < K)
    (hc : degreeFloor (reserve a χ₀ B) ≤ b.Cstar)
    (hb : radiusFloor a b.Cstar ≤ b.Rstar)
    (hκ : b.κ ∈ Ioc 0 (spatialRoom a r)) (D : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
      ∀ {F₀ w u A₀ F P}, Shape a b η D F₀ →
      Section.Record a η χ F₀.left (3*a.Y/2) w R K u A₀ F P →
      ∀ X ξ, ‖ξ‖ ≤ r/8 → ‖delta a η X ξ‖ ≤ w/2 → ‖delta a η X ξ‖ ≤ 1 →
      ∃ U V, Construction a b η χ χ₀ B X ξ F₀ F U V ∧
        Starts a b η F₀ U (4*(Real.sqrt η*K*momentSum r)) := by
  have hp := zero_lt_one.trans ((radiusFloor_gt ..).trans_le hb)
  filter_upwards [eta_small,Band.N_bound ha,Late.normal_range ha,
    eta_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    time_small ha (D+(2+a.Y/a.p)+3*a.Y/2+1),entry_radius ha hr.1 hp hκ D,
    initial_exponent ha hr.1 (reserve a χ₀ B) χ₀ K (K*Initial.mass r)] with η he hn ho ht ht' hE hW χ hχ
  intro F₀ w u A₀ F P hs q X ξ hξ hδ hd
  have hm : Room a b η := ⟨ha,⟨he.1,he.2.1⟩,hn.2.1,ho,(degreeFloor_gt _).trans_le hc,hb,hκ.1.le⟩
  have hu : ‖ξ‖ ≤ r := by linarith [hr.1]
  have h₀ := data q he.1 hr.1 hR hk hs.height.le hu hδ (bigDegree b η)
  obtain ⟨U,V,hj⟩ := run ha he.1 hn.2.1 h₀ zero_le_one (mul_pos hp he.1)
  have hi := hE F₀ hs
  rw [initialRoom,min_eq_left hr.2] at hi
  refine ⟨U,V,⟨hm,ht,hχ,fun z hz => ht' _ ((norm_add_le ..).trans
    (add_le_add (hs.bounded hz) hd)),?_,?_,hj⟩,?_⟩
  · unfold span; linarith [hs.width.2]
  · intro z hz
    exact jet_le (initial_error q ha hn.2.1 ho ⟨he.1,he.2.1⟩ hr hR hk hχ hξ hδ hj
      hs.height.le hz ⟨hi.1.le,hi.2⟩) (hW b hc)
  intro z hz
  rw [hj.solution.start hz]
  exact start_size q (Section.wall_strip (half_pos q.extension.1) hs.height.le hz)
    hr.1 hR hk hn.2.1 hu hδ ⟨hi.1.le,by linarith [hr.1,hi.2]⟩ _

end Sweep
end DelayedHopf

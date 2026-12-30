module

public import HopfSolutions.Proof.SendReading

/-! Every fixed point of the closed half-plane eventually uses the upper disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

lemma Family.reading (h : Family a b ω l) (cfg : Configuration d₀ b B) :
    ∃ C > (0:ℝ), ∀ z ∈ half b, ∀ᶠ j in l, Reading a b (ω j) z (d₀.bound b) C := by
  obtain ⟨C,r₀,hC,hr,hs⟩ := cfg.sharp
  have ha := d₀.margins.valid
  have hc : Tendsto (fun j => |(ω j).χ|) l (𝓝 0) := by simpa using h.phase.abs
  refine ⟨C,hC,fun z hz => ?_⟩
  have hd : Tendsto (fun j => dist₀ a (ω j) z) l (𝓝 0) := by
    simpa only [zero_mul,dist₀] using h.limit.mul_const (depth a z)
  filter_upwards [(h.point cfg.fit cfg.pos ‖z‖).mono (fun _ he => he z (mem_cap.mpr ⟨hz,le_rfl⟩)),h.compare cfg.fit cfg.pos,h.eta.eventually hs,
    hc.eventually (ge_mem_nhds d₀.levels.phase),
    hd.eventually (ge_mem_nhds (lt_min d₀.cutoff.pos hr))] with j hp hj hs' hh hm
  let o := ω j
  let t := o.time a z
  let F := moving a b o
  have hv := hp.valid
  have ht := hp.inside
  obtain ⟨e⟩ := hp.run
  obtain ⟨A,W,v,hA,hW,hv',hl⟩ := hj
  have hg : ‖gapUp a (center a o) t‖ = dist₀ a o z := gap_size hv _
  have hu : Atlas.Region a F d₀.ρ t .upper :=
    ⟨_,center_eq hv,hg.trans_le ((le_min_iff.mp hm).1.trans (d₀.cutoff.le ha))⟩
  have hf : F.dist a t = dist₀ a o z :=
    (Atlas.upper_dist ha d₀.cutoff (center_eq hv)
      (hg.trans_le ((le_min_iff.mp hm).1.trans (d₀.cutoff.le ha)))).trans hg
  have hq : F.patch a d₀.ρ t = .upper := by
    rw [Frame.patch,center_eq hv]
    exact ite_eq_left (hg.trans_le (le_min_iff.mp hm).1)
  have hw := hl t ht
  dsimp only at hw
  rw [show (moving a b (ω j)).patch a d₀.ρ t = _ from hq,
      show (moving a b (ω j)).dist a t = _ from hf] at hw
  obtain ⟨her,hw,⟨P,hP,h₁⟩,h₂,h₃,h₄⟩ := hw
  have h₅ := h₄ rfl
  refine ⟨hv,hw,her,⟨P,h₁,?_⟩,h₂,h₃,h₅.1,fun hi => h₅.2 ?_⟩
  · intro i s
    have hm' := (hP.2 i s).2 0
    simp only [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,AddCircle.coe_zero,
      add_zero,model] at hm'
    rw [hm',← gap_id]
    have ht₁ := (Atlas.cone e.run.shape e.run.size ht hu).2.2
    have ht₂ := e.run.shape.dist_lower ht
    rw [show (frame a b o.η o.χ o.X).dist a t = _ from hf] at ht₁ ht₂
    exact hs' _ hh _ hA _ hW _ hv' _ hv.2.1 t _
      ⟨hv.1.trans_le her,(le_min_iff.mp hm).2⟩ ht₁ ht₂ i s
  · change (a.Λ * gapUp a (center a o) (o.time a z) / o.η).im ≤ 0
    rw [gap_rescale,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hv.1.ne')]
    exact hi

end Emission
end DelayedHopf

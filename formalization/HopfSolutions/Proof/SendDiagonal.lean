module

public import HopfSolutions.Proof.SendLipschitz

/-! A common diagonal subsequence for both phases, the center and the angular coordinates. -/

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

open scoped DelayedHopf.Field

def NetLimit (a : Data) (seq : ℕ → Sample) (D : ℕ → ℂ) :=
  ∀ k i n, CauchySeq (fun j => wave a (seq j) i n (D k))

structure BaseLimit (seq : ℕ → Sample) (X : Space) (r t : ℂ) : Prop where
  center : Tendsto (fun j => (seq j).X) atTop (𝓝 X)
  first : Tendsto (fun j => (seq j).r) atTop (𝓝 r)
  second : Tendsto (fun j => (seq j).t) atTop (𝓝 t)

lemma Family.subseq {φ : ℕ → ℕ} (h : Family a b seq atTop) (hm : StrictMono φ) :
    Family a b (seq ∘ φ) atTop := h.comp hm.tendsto_atTop

lemma Family.net (h : Family a b seq atTop) (fit : d₀.Fits B b) (hb : 0 < B)
    (D : ℕ → ℂ) (hD : ∀ k, D k ∈ half b) :
    ∃ (φ : ℕ → ℕ) (X : Space) (r t : ℂ), StrictMono φ ∧
      BaseLimit (seq ∘ φ) X r t ∧ NetLimit a (seq ∘ φ) D := by
  let E := ℕ × Channel × ℤ
  let f (j : ℕ) (u : E) := wave a (seq j) u.2.1 u.2.2 (D u.1)
  let g (j : ℕ) (u : E) := if ‖f j u‖ ≤ d₀.K then f j u else 0
  let d := fun j => ((seq j).X,(seq j).r,(seq j).t,g j)
  have hc := isCompact_closedBall (0:ℂ) 1
  have hp := isCompact_pi_infinite (fun _ : E => isCompact_closedBall (0:ℂ) d₀.K)
  have h₀ := (isCompact_univ (X := Space)).prod (hc.prod (hc.prod hp))
  have h₁ : ∀ᶠ j in atTop, d j ∈ (univ : Set Space) ×ˢ Metric.closedBall (0:ℂ) 1 ×ˢ
      Metric.closedBall (0:ℂ) 1 ×ˢ {x : E → ℂ | ∀ u, x u ∈ Metric.closedBall 0 d₀.K} := by
    filter_upwards [h.ok] with j hj
    have hh := hj.2.2.2.2
    refine ⟨mem_univ _,by simp [d,hh.1],by simp [d,hh.2.1],fun u => ?_⟩
    simp only [d,Metric.mem_closedBall,dist_zero_right,g]
    split
    · assumption
    rw [norm_zero]; exact d₀.levels.Kpos.le
  obtain ⟨⟨X,r,t,H⟩,_,φ,hφ,ht⟩ := h₀.tendsto_subseq' h₁.frequently
  refine ⟨φ,X,r,t,hφ,⟨ht.fst_nhds,ht.snd_nhds.fst_nhds,ht.snd_nhds.snd_nhds.fst_nhds⟩,?_⟩
  intro k i n
  have hv : Tendsto (fun j => g (φ j) (k,i,n)) atTop (𝓝 (H (k,i,n))) :=
    tendsto_pi_nhds.mp ht.snd_nhds.snd_nhds.snd_nhds _
  refine (hv.congr' ?_).cauchySeq
  filter_upwards [(h.subseq hφ).point fit hb ‖D k‖] with j hj
  exact ite_eq_left ((hj (D k) (mem_cap.mpr ⟨hD k,le_rfl⟩)).size i n)

end Emission
end DelayedHopf

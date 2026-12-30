module

public import HopfSolutions.Proof.SendFields

/-! Construction of all four ℓ¹ fields on one subsequence and identification on any converging sequence. -/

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

variable {r₀ t₀ : ℂ}

lemma WaveLimit.piece_limit (hw : WaveLimit a b seq) (h : Family a b seq atTop)
    (fit : d₀.Fits B b) (hb : 0 < B) (h₀ : BaseLimit seq X r₀ t₀)
    (z : ℂ) (hz : z ∈ half b) (q : Bool) (i : Channel) :
    ∃ P : Modes, ∀ n, Tendsto (fun j => piece a (seq j) z q i n) atTop (𝓝 (P n)) := by
  obtain ⟨hr,ht⟩ := unit_limits h h₀.first h₀.second
  have h₁ (n : ℤ) : ∃ c : ℂ, Tendsto (fun j => piece a (seq j) z q i n) atTop (𝓝 c) := by
    by_cases hn : accepts q n
    · obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (hw i n z hz)
      have hv := rotate_limit h₀.first h₀.second (unit_ne hr) (unit_ne ht) a q i n
      have hu := hc.div hv (rotate_ne (unit_ne hr) (unit_ne ht) a q i n)
      refine ⟨_,hu.congr' (Eventually.of_forall fun j => ?_)⟩
      change wave a (seq j) i n z / rotate a (seq j).r (seq j).t q i n = _
      rw [wave,kind_eq hn]
      exact (piece_eq ..).symm
    exact ⟨0,by simp [piece,hn]⟩
  choose f hf using h₁
  have h₂ := (h.point fit hb ‖z‖).mono fun _ hj =>
    (hj z (mem_cap.mpr ⟨hz,le_rfl⟩)).modes q i
  have h₃ := estimate_limit hf tendsto_const_nhds h₂
  exact ⟨Arc.pack (h₃.summed zero_lt_one),hf⟩

lemma Family.extract (h : Family a b seq atTop) (fit : d₀.Fits B b) (hb : 0 < B) :
    ∃ (φ : ℕ → ℕ) (Y : Inner), StrictMono φ ∧ Settles a b (seq ∘ φ) atTop Y := by
  obtain ⟨φ,X,r,t,hm,h₀,hw⟩ := h.compact fit hb
  have hp := h.subseq hm
  choose! P hP using hw.piece_limit hp fit hb h₀
  refine ⟨φ,⟨X,r,t,fun z => P z true .direct, fun z => P z true .reflected,
    fun z => P z false .direct,fun z => P z false .reflected⟩,hm,
    hp,h₀.center,h₀.first,h₀.second,?_⟩
  intro z hz q i
  cases q <;> cases i <;> exact hP z hz _ _

lemma converging_entry (h : Converges a b seq Y) (hz : z ∈ half b) (i n) :
    Tendsto (fun j => (seq j).enlarge a z i n) atTop (𝓝 (Y.fields z i n)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.2.2.2.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε he]
    with j hj
  obtain ⟨hs,ht⟩ := (hj z (mem_singleton _)).2 i
  rw [dist_eq_norm]
  exact (hs.le_tsum n (fun _ _ => norm_nonneg _)).trans_lt ht

lemma Family.settles (h : Family a b seq atTop) (hy : Converges a b seq Y) :
    Settles a b seq atTop Y := by
  refine ⟨h,hy.1,hy.2.1,hy.2.2.1,?_⟩
  intro z hz q i n
  have hp := hy.2.2.2.1 z hz n
  have ht := converging_entry hy hz i n
  rcases Int.even_or_odd n with hn|hn
  · have h₀ := hp.1 hn
    cases q <;> cases i <;>
      simp [piece,field,accepts,hn,Int.not_odd_iff_even.mpr hn,Inner.fields,h₀.1,h₀.2] at ht ⊢
    all_goals exact ht
  have h₀ := hp.2 hn
  cases q <;> cases i <;>
    simp [piece,field,accepts,hn,Int.not_even_iff_odd.mpr hn,Inner.fields,h₀.1,h₀.2] at ht ⊢
  all_goals exact ht

end Emission
end DelayedHopf

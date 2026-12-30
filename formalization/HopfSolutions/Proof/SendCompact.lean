module

public import HopfSolutions.Proof.SendDiagonal

/-! Extension of convergence from a countable dense subset to moving points of the closed half-plane. -/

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

def WaveLimit (a : Data) (b : Setup) (seq : ℕ → Sample) :=
  ∀ i n, ∀ z ∈ half b, CauchySeq (fun j => wave a (seq j) i n z)

lemma net_wave (h : Family a b seq atTop) (fit : d₀.Fits B b) (hb : 0 < B)
    {D : ℕ → half b} (hd : DenseRange D) (hD : NetLimit a seq (fun j => D j)) :
    WaveLimit a b seq := by
  intro i n z hz
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  let C := lip a χ₀ d₀.K n
  have hp : 0 < |C| + 1 := by positivity
  obtain ⟨k,hk⟩ := hd.exists_dist_lt ⟨z,hz⟩ (show 0 < ε/3/(|C|+1) by positivity)
  let u : ℂ := D k
  have hv : C * ‖z-u‖ < ε/3 := by
    change dist z u < _ at hk
    rw [dist_eq_norm,lt_div_iff₀ hp,mul_comm] at hk
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) hk
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hD k i n) (ε/3) (by positivity)
  have hm := h.lipschitz fit hb (max ‖z‖ ‖u‖) i n
  have hl : ∀ᶠ j in atTop, dist (wave a (seq j) i n z) (wave a (seq j) i n u) < ε/3 := by
    filter_upwards [hm] with j hj
    rw [dist_eq_norm]
    exact (hj z (mem_cap.mpr ⟨hz,le_max_left ..⟩) u
      (mem_cap.mpr ⟨(D k).property,le_max_right ..⟩)).trans_lt hv
  obtain ⟨M,hM⟩ := eventually_atTop.1 hl
  refine ⟨max M N,fun j hj l hl => ?_⟩
  have hj' := hM j (le_max_left _ _ |>.trans hj)
  have hl' := hM l (le_max_left _ _ |>.trans hl)
  rw [dist_comm] at hl'
  have hh := hN j ((le_max_right ..).trans hj) l ((le_max_right ..).trans hl)
  exact (dist_triangle4 _ (wave a (seq j) i n u) (wave a (seq l) i n u) _).trans_lt
    ((add_lt_add (add_lt_add hj' hh) hl').trans_le (by linarith))

lemma Family.compact (h : Family a b seq atTop) (fit : d₀.Fits B b) (hb : 0 < B) :
    ∃ (φ : ℕ → ℕ) (X : Space) (r t : ℂ), StrictMono φ ∧
      BaseLimit (seq ∘ φ) X r t ∧ WaveLimit a b (seq ∘ φ) := by
  haveI : Nonempty (half b) := ⟨⟨(b.Kstar:ℂ),by simp [half]⟩⟩
  obtain ⟨D,hD⟩ := TopologicalSpace.exists_dense_seq (half b)
  obtain ⟨φ,X,r,t,hm,h₀,h₁⟩ := h.net fit hb (fun k => D k) (fun k => (D k).property)
  exact ⟨φ,X,r,t,hm,h₀,net_wave (h.subseq hm) fit hb hD h₁⟩

lemma Family.moving_wave (h : Family a b ω l) (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (ht : Tendsto ζ l (𝓝[half b] z))
    (hw : Tendsto (fun j => wave a (ω j) i n z) l (𝓝 c)) :
    Tendsto (fun j => wave a (ω j) i n (ζ j)) l (𝓝 c) := by
  obtain ⟨ht,hu⟩ := tendsto_nhdsWithin_iff.mp ht
  have hv : Tendsto (fun j => lip a χ₀ d₀.K n * ‖ζ j-z‖) l (𝓝 0) := by
    simpa using ((ht.sub_const z).norm.const_mul (lip a χ₀ d₀.K n))
  have he : Tendsto (fun j => wave a (ω j) i n (ζ j)-wave a (ω j) i n z) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hv
    filter_upwards [h.lipschitz fit hb (‖z‖+1) i n,hu,ht.norm.eventually
      (ge_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))] with j hl hj hh
    exact hl _ (mem_cap.mpr ⟨hj,hh⟩) _ (mem_cap.mpr ⟨hz,by linarith⟩)
  simpa using he.add hw

end Emission
end DelayedHopf

module

public import HopfSolutions.Proof.TransferInterference

/-! Uniform nonvanishing after choosing the phase interval, off the exceptional set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Transfer

open Emission Completion

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s u L₀ M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample}

lemma no_small (hn : a.p ∉ exceptional) (h : Family a b seq atTop)
    (hs : RadiationLaw a b χ₀) : ¬Tendsto (fun j => (seq j).Q a b) atTop (𝓝 0) := by
  intro ht
  obtain ⟨⟨φ,Y,hφ,hy⟩,_⟩ := hs.2.2 _ h.eta h.phase h.ok
  have hf := h.comp hφ.tendsto_atTop
  obtain ⟨_,_,_,_,_,_,_,_,_,he,_,h₁⟩ := (hs.2.2 _ hf.eta hf.phase hf.ok).2 Y hy
  exact h₁ hn (he.mp (ht.comp hφ.tendsto_atTop))

lemma min_test {e p r : ℕ → ℝ} {u : ℕ → Trajectory} {X : ℕ → Space}
    (m : Moving a b e p u X atTop) (hc : 0 < χ₀) (hp : Prepared a b χ₀)
    (hl : Lattice a b.g₀) (hs : RadiationLaw a b χ₀) (hd : PointBounds a b χ₀ K)
    (hr : Tendsto r atTop (𝓝 0)) (hn : a.p ∉ exceptional)
    (hmin : ∀ j, let Z := signal a b (e j) (p j) (u j) (X j)
      min ‖Z.2‖ ‖Z.1‖ < r j) : False := by
  obtain ⟨ω,hf,ho⟩ := m.sample hc hp hl
  apply no_small hn hf hs
  have ht := hr.add (m.error hc hd).norm
  rw [norm_zero,add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [ho] with j hj
  rw [hj.readout]
  generalize he : signal a b (e j) (p j) (u j) (X j) = Z
  have hm := hmin j
  rw [he] at hm
  rcases min_lt_iff.mp hm with h|h
  · exact h.le.trans (le_add_of_nonneg_right (norm_nonneg _))
  linarith only [h,norm_sub_norm_le Z.2 Z.1,norm_sub_rev Z.2 Z.1]

def Lower (a : Data) (b : Setup) (δ : ℝ) :=
  ∀ η ∈ Ioo (0:ℝ) δ, ∀ χ : ℝ, |χ| ≤ δ → ∀ u, Mild a η (-beta χ) u →
  ∀ X ∈ sublevel a η b.g₀, let Z := signal a b η χ u X
    δ ≤ min ‖Z.2‖ ‖Z.1‖

lemma lower_eventually (hc : 0 < χ₀) (hp : Prepared a b χ₀) (hl : Lattice a b.g₀)
    (hs : RadiationLaw a b χ₀) (hd : PointBounds a b χ₀ K) (hn : a.p ∉ exceptional) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Lower a b δ := by
  by_contra hf
  obtain ⟨r,hr,h⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  unfold Lower at h
  push Not at h
  choose e he p hχ u hu X hx hh using h
  have he' : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (Eventually.of_forall fun n => (he n).1.le)
      (Eventually.of_forall fun n => (he n).2.le) (tendsto_nhdsWithin_iff.mp hr).1,
      Eventually.of_forall fun n => (he n).1⟩
  have hχ' : Tendsto p atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact hχ n)
      (tendsto_nhdsWithin_iff.mp hr).1
  exact min_test (e := e) (p := p) (u := u) (X := X)
    ⟨he',hχ',Eventually.of_forall fun n => ⟨hx n,hu n⟩⟩ hc hp hl hs hd
    (tendsto_nhdsWithin_iff.mp hr).1 hn (fun j => lt_of_not_ge (hh j))

end Transfer
end DelayedHopf

module

public import HopfSolutions.Proof.SendMoving

/-! Joint convergence gives continuity up to the edge and uniform ℓ¹ convergence on every compact. -/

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

lemma joint [l.NeBot] {E : Type*} [MetricSpace E] {F : ι → ℂ → E} {f : ℂ → E}
    (h : ∀ z ∈ S, Tendsto (fun p : ι × ℂ => F p.1 p.2) (l ×ˢ 𝓝[S] z) (𝓝 (f z))) :
    ContinuousOn f S ∧ TendstoLocallyUniformlyOn F f l S := by
  have hw (z) (hz : z ∈ S) : Tendsto (fun j => F j z) l (𝓝 (f z)) :=
    (h _ hz).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hz))
  have hu (z) (hz : z ∈ S) (δ : ℝ) (hd : 0 < δ) :
      ∃ t ∈ 𝓝[S] z, (∀ x ∈ t, dist (f x) (f z) ≤ δ) ∧
        ∀ᶠ j in l, ∀ x ∈ t, dist (F j x) (f z) < δ := by
    obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp (h z hz) δ hd)
    refine ⟨{x | q x} ∩ S,inter_mem hq self_mem_nhdsWithin,?_,
      hp.mono fun _ hj _ hx => hh hj hx.1⟩
    intro x hx
    exact le_of_tendsto ((hw _ hx.2).dist tendsto_const_nhds)
      (hp.mono fun _ hj => (hh hj hx.1).le)
  constructor
  · intro z hz
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    obtain ⟨t,ht,hh,_⟩ := hu _ hz _ (half_pos hd)
    exact Filter.mem_of_superset ht fun x hx => (hh x hx).trans_lt (half_lt_self hd)
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun δ hd z hz => ?_
  obtain ⟨t,ht,hh,hp⟩ := hu _ hz _ (half_pos hd)
  refine ⟨t,ht,hp.mono fun j hj x hx => ?_⟩
  exact (dist_triangle _ (f z) _).trans_lt (by rw [dist_comm (f z)]; linarith [hh x hx,hj x hx])

namespace Settles
variable [l.NeBot] (h : Settles a b ω l Y)
include h

lemma uniform (fit : d₀.Fits B b) (hb : 0 < B) (q i) :
    ContinuousOn (field Y q i) (half b) ∧
      TendstoLocallyUniformlyOn (fun j z => vector (piece a (ω j) z q i)) (field Y q i) l (half b) := by
  apply joint
  intro z hz
  haveI := nhdsWithin_neBot_of_mem hz
  exact (h.comp tendsto_fst).move fit hb hz tendsto_snd q i

lemma uniform_full (fit : d₀.Fits B b) (hb : 0 < B) (i : Channel) :
    TendstoLocallyUniformlyOn (fun j z => vector (piece a (ω j) z true i) +
      vector (piece a (ω j) z false i)) (fun z => field Y true i z + field Y false i z)
      l (half b) := by
  apply And.right
    (joint (S := half b) (f := fun z => field Y true i z + field Y false i z)
      (F := fun j z => vector (piece a (ω j) z true i) + vector (piece a (ω j) z false i))
      (l := l) ?_)
  intro z hz
  haveI := nhdsWithin_neBot_of_mem hz
  have hm := (h.comp (tendsto_fst (g := 𝓝[half b] z)))
  exact (hm.move fit hb hz tendsto_snd true i).add (hm.move fit hb hz tendsto_snd false i)
end Settles

end Emission
end DelayedHopf

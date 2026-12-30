module

public import HopfSolutions.Proof.SendUniform

/-! The full frozen subsequence assertion, with eventual membership in the original triangles. -/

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

lemma Point.error (h : Point d₀ b B o z) (Y : Inner) (i : Channel) :
    HasSum (fun n => ‖o.enlarge a z i n - Y.fields z i n‖)
      (dist (field Y true i z + field Y false i z)
        (vector (piece a o z true i) + vector (piece a o z false i))) := by
  rw [dist_comm,dist_eq_norm]
  convert Arc.mass _ using 1
  funext n
  rw [enlarge_eq,fields_eq,Arc.sub_apply,Arc.add_apply,Arc.add_apply,
    vector_eq ((h.modes true i).summed zero_lt_one),
    vector_eq ((h.modes false i).summed zero_lt_one)]

theorem Settles.converges (h : Settles a b seq atTop Y) (fit : d₀.Fits B b) (hb : 0 < B) :
    Converges a b seq Y := by
  refine ⟨h.X,h.r,h.t,fun z hz n => ?_,?_⟩
  · exact ⟨fun hn => ⟨h.none (q := true) hz (Int.not_odd_iff_even.mpr hn) .direct,
                       h.none (q := true) hz (Int.not_odd_iff_even.mpr hn) .reflected⟩,
           fun hn => ⟨h.none (q := false) hz (Int.not_even_iff_odd.mpr hn) .direct,
                       h.none (q := false) hz (Int.not_even_iff_odd.mpr hn) .reflected⟩⟩
  intro D hD hs δ hd
  have hv := fun i => Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hD).mp
      ((h.uniform_full fit hb i).mono hs)) δ hd
  obtain ⟨R,hR⟩ := hD.isBounded.subset_closedBall 0
  filter_upwards [h.toFamily.point fit hb R,eventually_all.mpr hv] with j hj ht z hz
  have hp := hj z ⟨hs hz,hR hz⟩
  refine ⟨?_,fun i => ⟨(hp.error Y i).summable,(hp.error Y i).tsum_eq.trans_lt (ht i z hz)⟩⟩
  have hw := hp.inside
  rw [contains,moving,frame,ite_eq_left hp.valid.2.1] at hw
  exact hw

theorem Family.convergence (h : Family a b seq atTop) (fit : d₀.Fits B b) (hb : 0 < B) :
    ∃ (φ : ℕ → ℕ) (V : Inner), StrictMono φ ∧ Converges a b (seq ∘ φ) V := by
  obtain ⟨φ,V,hφ,hV⟩ := h.extract fit hb
  exact ⟨φ,V,hφ,hV.converges fit hb⟩

end Emission
end DelayedHopf

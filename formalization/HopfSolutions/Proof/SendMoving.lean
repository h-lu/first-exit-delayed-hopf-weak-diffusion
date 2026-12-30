module

public import HopfSolutions.Proof.SendExtract

/-! Convergence of the physical and normalized fields when the evaluation point also varies. -/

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

def actual (Y : Inner) (a : Data) (z : ℂ) (q : Bool) (i : Channel) (n : ℤ) :=
  field Y q i z n * rotate a Y.r Y.t q i n

lemma phys_piece (h : o.Valid a b) (z : ℂ) (q : Bool) (i : Channel) (n : ℤ) :
    physical a o z q i n = piece a o z q i n * rotate a o.r o.t q i n := by
  have hp := h.2.2.2.2
  rw [piece_eq,div_mul_cancel₀ _ (rotate_ne (unit_ne hp.1) (unit_ne hp.2.1) a q i n)]

lemma Family.arrival (h : Family a b ω l) (fit : d₀.Fits B b) (hb : 0 < B)
    (ht : Tendsto ζ l (𝓝[half b] z)) : ∀ᶠ j in l, Point d₀ b B (ω j) (ζ j) := by
  obtain ⟨ht,hu⟩ := tendsto_nhdsWithin_iff.mp ht
  filter_upwards [h.point fit hb (‖z‖+1),hu,ht.norm.eventually
    (ge_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))] with j hl hj hh
  exact hl _ (mem_cap.mpr ⟨hj,hh⟩)

lemma Settles.comp {ι' : Type*} {l' : Filter ι'} {g : ι' → ι}
    (h : Settles a b ω l Y) (hg : Tendsto g l' l) :
    Settles a b (ω ∘ g) l' Y :=
  ⟨h.toFamily.comp hg,h.X.comp hg,h.r.comp hg,h.t.comp hg,
    fun _ hz q i n => (h.at_z _ hz q i n).comp hg⟩

namespace Settles
variable [l.NeBot] (h : Settles a b ω l Y)
include h

lemma rotation (q i n) :
    Tendsto (fun j => rotate a (ω j).r (ω j).t q i n) l (𝓝 (rotate a Y.r Y.t q i n)) :=
  rotate_limit h.r h.t (unit_ne h.units.1) (unit_ne h.units.2) a q i n

lemma at_phys (hz : z ∈ half b) (q i n) :
    Tendsto (fun j => physical a (ω j) z q i n) l (𝓝 (actual Y a z q i n)) :=
  ((h.at_z z hz q i n).mul (h.rotation q i n)).congr'
    (h.ok.mono fun _ hj => (phys_piece hj z q i n).symm)

lemma move_phys (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (ht : Tendsto ζ l (𝓝[half b] z)) (q i n) :
    Tendsto (fun j => physical a (ω j) (ζ j) q i n) l (𝓝 (actual Y a z q i n)) := by
  by_cases hn : accepts q n
  · rw [← kind_eq hn]
    exact h.toFamily.moving_wave fit hb hz ht (h.at_phys hz (kind n) i n)
  simp [physical,raw,hn,actual,h.none hz hn i]

lemma move_piece (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (ht : Tendsto ζ l (𝓝[half b] z)) (q i n) :
    Tendsto (fun j => piece a (ω j) (ζ j) q i n) l (𝓝 (field Y q i z n)) := by
  have hn := rotate_ne (unit_ne h.units.1) (unit_ne h.units.2) a q i n
  have he := (h.move_phys fit hb hz ht q i n).div (h.rotation q i n) hn
  simp only [actual,mul_div_cancel_right₀ _ hn] at he
  simp_rw [piece_eq]
  exact he

lemma move (fit : d₀.Fits B b) (hb : 0 < B)
    (hz : z ∈ half b) (ht : Tendsto ζ l (𝓝[half b] z)) (q i) :
    Tendsto (fun j => vector (piece a (ω j) (ζ j) q i)) l (𝓝 (field Y q i z)) := by
  have he := converge ((h.toFamily.arrival fit hb ht).mono fun _ hj => hj.modes q i)
    (h.move_piece fit hb hz ht q i)
  exact (show vector ⇑(field Y q i z) = field Y q i z from
    Arc.ext (fun n => congrFun (vector_eq (Arc.summed _)) n)) ▸ he
end Settles

end Emission
end DelayedHopf

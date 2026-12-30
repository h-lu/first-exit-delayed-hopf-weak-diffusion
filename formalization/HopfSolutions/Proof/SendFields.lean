module

public import HopfSolutions.Proof.SendCompact

/-! Recovery of the two interlaced sequences from their separate parity limits. -/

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

def field (Y : Inner) (q : Bool) (i : Channel) :=
  match q,i with
  | true,.direct => Y.A
  | true,.reflected => Y.C
  | false,.direct => Y.H
  | false,.reflected => Y.K

lemma fields_eq (Y : Inner) (z : ℂ) (i : Channel) :
    (Y.fields z i) = ⇑(field Y true i z + field Y false i z) := by cases i <;> rfl

lemma enlarge_eq (a : Data) (o : Sample) (z : ℂ) (i : Channel) (n : ℤ) :
    o.enlarge a z i n = piece a o z true i n + piece a o z false i n := by
  rcases Int.even_or_odd n with hn|hn
  · simp [piece,accepts,hn,Int.not_odd_iff_even.mpr hn]
  simp [piece,accepts,hn,Int.not_even_iff_odd.mpr hn]

structure Settles (a : Data) (b : Setup) (ω : ι → Sample) (l : Filter ι) (Y : Inner) : Prop
    extends Family a b ω l where
  X : Tendsto (fun j => (ω j).X) l (𝓝 Y.X)
  r : Tendsto (fun j => (ω j).r) l (𝓝 Y.r)
  t : Tendsto (fun j => (ω j).t) l (𝓝 Y.t)
  at_z : ∀ z ∈ half b, ∀ q i n, Tendsto (fun j => piece a (ω j) z q i n) l
    (𝓝 (field Y q i z n))

lemma rotate_limit {r t : ι → ℂ} (h₁ : Tendsto r l (𝓝 r₀)) (h₂ : Tendsto t l (𝓝 t₀))
    (hr : r₀ ≠ 0) (ht : t₀ ≠ 0) (a : Data) (q : Bool) (i : Channel) (n : ℤ) :
    Tendsto (fun j => rotate a (r j) (t j) q i n) l (𝓝 (rotate a r₀ t₀ q i n)) := by
  unfold rotate factor
  apply Tendsto.mul _ (h₂.zpow₀ n (Or.inl ht))
  apply Tendsto.mul_const
  cases i
  · exact h₁.const_mul _
  · exact tendsto_const_nhds.div h₁ hr

lemma rotate_ne (hr : r₀ ≠ 0) (ht : t₀ ≠ 0) (a : Data) (q : Bool) (i : Channel) (n : ℤ) :
    rotate a r₀ t₀ q i n ≠ 0 := mul_ne_zero (factor_ne hr a q i) (zpow_ne_zero _ ht)

lemma unit_limits [l.NeBot] (h : Family a b ω l)
    (hr : Tendsto (fun j => (ω j).r) l (𝓝 r₀)) (ht : Tendsto (fun j => (ω j).t) l (𝓝 t₀)) :
    ‖r₀‖ = 1 ∧ ‖t₀‖ = 1 := by
  have hp := h.ok.mono (fun j hj => hj.2.2.2.2)
  exact ⟨tendsto_nhds_unique (hr.norm.congr' (hp.mono (fun _ hh => hh.1))) tendsto_const_nhds,
    tendsto_nhds_unique (ht.norm.congr' (hp.mono (fun _ hh => hh.2.1))) tendsto_const_nhds⟩

lemma Settles.units [l.NeBot] (h : Settles a b ω l Y) : ‖Y.r‖ = 1 ∧ ‖Y.t‖ = 1 :=
  unit_limits h.toFamily h.r h.t

lemma Settles.none [l.NeBot] (h : Settles a b ω l Y) (hz : z ∈ half b)
    (hn : ¬accepts q n) (i : Channel) : field Y q i z n = 0 :=
  tendsto_nhds_unique (h.at_z z hz q i n) (by simp [piece,hn])

end Emission
end DelayedHopf

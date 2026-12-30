module

public import HopfSolutions.Proof.TransferEnlarge

/-! Simultaneous choice of the passage and enlarged moving-center constants. -/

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

structure Choice (a : Data) (χ₀ B : ℝ) (b : Setup) where
  h₀ : ℝ
  g₀ : ℝ
  inner : UniformData a χ₀ h₀ g₀
  outer : UniformData a χ₀ (h₀-g₀) (3*g₀/2)
  cfg : Configuration inner b B
  wider : Configuration outer (enlarge b) B
  phase : 0 < χ₀
  pos : 0 < b.ball
  ball : 8*physicalCost inner.ρ inner.K ≤ b.ball
  wide_ball : 8*physicalCost outer.ρ outer.K ≤ b.ball

theorem margins (ha : a.Valid) :
    ∃ h g, Passage.Margins a h g ∧ Passage.Margins a (h-g) (3*g/2) := by
  obtain ⟨h,g,hm⟩ := Passage.margins ha
  let v := min (h/2) (g/2)
  have hv : 0 < v := lt_min (half_pos hm.left) (half_pos hm.pos)
  have hu : v ≤ g/2 := min_le_right ..
  have hl : v ≤ h/2 := min_le_left ..
  have ht : h+2*v < min 1 (a.Y/16) := by linarith [hm.narrow]
  exact ⟨h,v,⟨ha,hm.left,Passage.shrink_lattice hm.lattice hv (by linarith),ht⟩,
    ⟨ha,by linarith,Passage.shrink_lattice hm.lattice (by positivity) (by linarith),
      by linarith⟩⟩

theorem choose (ha : a.Valid) (hc : 0 < χ₀) (hb : 0 < B) :
    ∃ b, Nonempty (Choice a χ₀ B b) := by
  obtain ⟨h,g,hm,hm'⟩ := margins ha
  obtain ⟨d⟩ := uniform_data hm hc
  obtain ⟨e⟩ := uniform_data hm' hc
  obtain ⟨M,hM⟩ := Emission.available ha hm.lattice hc
  obtain ⟨N,hN⟩ := Emission.available ha hm'.lattice hc
  let c := Completion.degree a χ₀ B
  let r := max (Completion.radius a c d.H) (Completion.radius a c e.H)
  let k := min (Completion.slope a d.R d.κ) (Completion.slope a e.R e.κ)
  let K := max (max (d.clearance c r k) M) (max (e.clearance c r k) N)
  let A := max 1 (max (8*physicalCost d.ρ d.K) (8*physicalCost e.ρ e.K))
  let b : Setup := ⟨h,g,c,r,k,K,A⟩
  have hk : 0 < k := lt_min (Completion.slope_pos ha d.radius d.levels.disk)
    (Completion.slope_pos ha e.radius e.levels.disk)
  have h₁ : d.Fits B b := ⟨rfl,rfl,le_rfl,le_max_left ..,⟨hk,min_le_left ..⟩,
    le_max_of_le_left (le_max_left ..)⟩
  have h₂ : e.Fits B (enlarge b) := ⟨rfl,rfl,le_rfl,le_max_right ..,⟨hk,min_le_right ..⟩,
    le_max_of_le_right (le_max_left ..)⟩
  exact ⟨b,⟨h,g,d,e,⟨h₁,hb,hM b rfl (le_max_of_le_left (le_max_right ..))⟩,
    ⟨h₂,hb,hN _ rfl (le_max_of_le_right (le_max_right ..))⟩,hc,lt_max_of_lt_left zero_lt_one,
    le_max_of_le_right (le_max_left ..),le_max_of_le_right (le_max_right ..)⟩⟩

lemma Choice.prepared (q : Choice a χ₀ B b) : Prepared a b χ₀ :=
  Transfer.prepared q.wider.fit q.wider.pos q.phase q.pos q.wide_ball

end Transfer
end DelayedHopf

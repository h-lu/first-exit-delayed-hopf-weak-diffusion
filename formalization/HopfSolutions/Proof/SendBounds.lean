module

public import HopfSolutions.Proof.SendDepth

/-! All moment bounds on the closed half-plane, including the asymmetric incoming estimate. -/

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

lemma even_scale (a : Data) (z : ℂ) (K : ℝ) (i : Channel) :
    K/depth a z/unit a false i = evenK a K i / ‖z‖ := by
  rw [change_cost₁,evenK]
  ring

lemma incoming_scale (hk : 0 < K) (hu : 1 ≤ depth a z) (hb : evenK a K .direct ≤ D) :
    K*(1+Real.log (depth a z))/depth a z/unit a false .direct ≤
    D*(1+Real.log ‖z‖)/‖z‖ := by
  have hl := zero_lt_one.trans_le hu
  have hm := Real.log_le_log hl (depth_le a z)
  rw [change_cost₁,show K*(1+Real.log (depth a z))*‖a.Λ‖ / ‖z‖ / unit a false .direct =
    evenK a K .direct*(1+Real.log (depth a z))/‖z‖ by unfold evenK; ring]
  have := unit_pos a false .direct
  have hd : 0 ≤ D := le_trans (by unfold evenK; positivity) hb
  exact div_le_div_of_nonneg_right (mul_le_mul hb (by linarith)
    (by linarith [Real.log_nonneg hu]) hd) (norm_nonneg _)

theorem Settles.bounds [l.NeBot] (h : Settles a b ω l Y) (cfg : Configuration d₀ b B) :
    InnerBounds a b Y := by
  obtain ⟨C,hC,ht⟩ := h.toFamily.reading cfg
  let K := d₀.bound b
  have hk : 0 < K := d₀.bound_pos b
  let D := max 1 (max (max (oddK a K C .direct) (oddK a K C .reflected))
    (max (evenK a K .direct) (max (2*evenK a K .reflected) (zeroK a K))))
  have hD : 1 ≤ D ∧ (oddK a K C .direct ≤ D ∧ oddK a K C .reflected ≤ D) ∧
      evenK a K .direct ≤ D ∧ 2*evenK a K .reflected ≤ D ∧ zeroK a K ≤ D := by
    simp only [← max_le_iff]
    exact le_rfl
  refine ⟨D,zero_lt_one.trans_le hD.1,?_⟩
  intro z hz
  have hr := ht z hz
  obtain ⟨j,hj⟩ := hr.exists
  have hu := depth_ge hj
  have he := h.traces d₀.margins.valid hz ((zero_lt_one.trans cfg.fit.room).trans_le hz) hr
  have hK := Traces.reflected he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨_,⟨h₁p,h₁m⟩,h₂p,h₂m,h₀⟩ := hD
  refine ⟨moment_iff.mpr ((h₁ .direct).le (odd_scale hk hC hu _ h₁p)),
    moment_iff.mpr ((h₁ .reflected).le (odd_scale hk hC hu _ h₁m)),
    moment_iff.mpr ((h₂ .direct).le ?_),moment_iff.mpr (hK.le ?_),
    h₃.1.trans ?_,fun hi => (h₃.2.2 hi).trans (incoming_scale hk hu h₂p)⟩
  · rw [even_scale]; exact div_le_div_of_nonneg_right h₂p (norm_nonneg _)
  · rw [even_scale,← mul_div_assoc]; exact div_le_div_of_nonneg_right h₂m (norm_nonneg _)
  · rw [change_cost (zero_lt_one.trans_le hu)]; rw [div_right_comm]
    exact div_le_div_of_nonneg_right h₀ (Real.rpow_nonneg (norm_nonneg _) _)

end Emission
end DelayedHopf

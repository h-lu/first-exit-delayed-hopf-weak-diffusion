module

public import HopfSolutions.Proof.FastVariation

/-! Cubic parity and the even initial data in the fast norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

def evenPart (P : Jet) : Jet := fun i n d => if Even n then P i n d else 0
def oddPart (P : Jet) := P-evenPart P

lemma even_sub (P Q : Jet) : evenPart (P-Q) = evenPart P - evenPart Q := by
  funext i n d
  by_cases hn : Even n <;> simp [evenPart,hn]

lemma even_cut (P : Jet) (m : ℕ) : evenPart (truncate m P) = truncate m (evenPart P) := by
  funext i n d
  by_cases hn : Even n <;> simp [evenPart,truncate,hn]

lemma odd_vanish (hn : Even n) (P : Jet) (i d) : oddPart P i n d = 0 := by
  simp [oddPart,evenPart,hn]

lemma cubic_vanish (hn : Even n) (P : Jet) (i d) : cubic (oddPart P) i n d = 0 := by
  refine Scaled.no_cubic (q := false) ?_ (by simpa [Scaled.accepts] using hn) _ _
  intro j k l hk
  exact odd_vanish (by simpa [Scaled.accepts] using hk) _ _ _

lemma Budget.dominate (hp : Budget m r A P) (hr : 0 ≤ r)
    (hq : ∀ i n d, ‖Q i n d‖ ≤ ‖P i n d‖) : Budget m r A Q := by
  refine ⟨fun i n d hd => ?_,fun i S => ?_⟩
  · exact norm_le_zero_iff.mp ((hq i n d).trans_eq (by rw [hp.cut i n d hd,norm_zero]))
  apply le_trans _ (hp.bound i S)
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (pnorm_le hr fun d _ => hq i n d) (freq_pos n).le

lemma Budget.even (hp : Budget m r A P) (hr : 0 ≤ r) : Budget m r A (evenPart P) :=
  hp.dominate hr fun i n d => by by_cases h : Even n <;> simp [evenPart,h]

lemma Budget.odd (hp : Budget m r A P) (hr : 0 ≤ r) : Budget m r A (oddPart P) :=
  hp.dominate hr fun i n d => by by_cases h : Even n <;> simp [oddPart,evenPart,h]

lemma Path.odd (hu : Path I m r A U) (hr : 0 ≤ r) :
    Path I m r A (fun t => oddPart (U t)) := by
  refine ⟨fun i n d => ?_,fun t ht => (hu.budget t ht).odd hr⟩
  by_cases hn : Even n
  · simp only [odd_vanish hn]; exact continuousOn_const
  simpa [oddPart,evenPart,hn] using hu.cont i n d

lemma cubic_even (hr : 0 < r) (hp : Budget m r A P) (he : Budget m r B (evenPart P)) :
    Budget m r (3*A^2*B) (truncate m (evenPart (cubic P))) := by
  have hc := cubic_diff hr hp (hp.odd hr.le) (B := B) (by simpa [oddPart] using he)
  apply (cut_control hr.le hc).dominate hr.le
  intro i n d
  by_cases hn : Even n
  · simp [evenPart,truncate,hn,cubic_vanish hn]
  simp [evenPart,truncate,hn]


open Completion Emission
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {u₀ : Trajectory}

lemma even_scale (he : 0 < η) (P : Jet) :
    (η:ℂ)^2 • Scaled.part false η P = evenPart P := by
  funext i n d
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  by_cases h : Even n <;> simp [Scaled.part,Scaled.accepts,Scaled.scale,evenPart,h]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hv)

lemma projected_even (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀)
    (hm : smallDegree η ≤ bigDegree b η) (hr : r ∈ Icc 0 η) :
    Budget (smallDegree η) r (η^2*d₀.K) (evenPart (projection a b η χ X e.U)) := by
  have ht := contains e hx
  have hd := e.run.data.room
  have hw := hr.2.trans ((le_mul_of_one_le_left hd.ep.le hd.Rgt.le).trans
    (rad_lower _ hd.Rpos hd.ep hd.spare ht.2))
  have hi := axis e.run.shape.valid ht
  have hh := e.run.budget hi (e.run.extended _ ⟨hi,hi.2.1⟩)
  have hf := (hh.even.smul ((η:ℂ)^2)).bound
  rw [even_scale hd.ep,norm_pow,Complex.norm_real,Real.norm_of_nonneg hd.ep.le,
    Complex.ofReal_re] at hf
  rw [projection,even_cut]
  exact cut_control hr.1 (narrow_control hm ⟨hr.1,hw⟩ hf)

end Fast
end DelayedHopf

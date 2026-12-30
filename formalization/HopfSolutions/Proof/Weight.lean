module

public import HopfSolutions.Proof.Basic

/-! Estimates uniform in a moving lattice index. Polynomial losses may consume an arbitrarily small part of the Gaussian weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


namespace Band
open Asymptotics
variable {X : Type*} {l : Filter X} {m δ f g p q : X → ℝ}

def weight (m : X → ℝ) (r : ℝ) (x : X) := Real.exp (r * (m x)^2)

lemma weight_pos (m : X → ℝ) (r : ℝ) (x : X) : 0 < weight m r x := Real.exp_pos _
lemma weight_one (m : X → ℝ) {r : ℝ} (hr : 0 < r) (x : X) : 1 ≤ weight m r x :=
  Real.one_le_exp (by positivity)

lemma weight_mul (m : X → ℝ) (r t : ℝ) (x : X) :
    weight m r x * weight m t x = weight m (r+t) x := by
  simp [weight, add_mul, Real.exp_add]

/-- Sub-Gaussian growth with respect to an index, uniformly along l. -/
def Slow (l : Filter X) (m f : X → ℝ) : Prop :=
  ∀ r > (0 : ℝ), f =O[l] weight m r

lemma Slow.bounded (h : ∃ k : ℝ, ∀ᶠ x in l, |f x| ≤ k) : Slow l m f := by
  intro r hr
  obtain ⟨k,hk⟩ := h
  refine IsBigO.of_bound k ?_
  filter_upwards [hk] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (weight_pos m r x).le]
  exact hx.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hx) (weight_one m hr x))

lemma Slow.const (c : ℝ) : Slow l m (fun _ => c) :=
  .bounded ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩

lemma Slow.index (l : Filter X) (m : X → ℝ) : Slow l m m := by
  intro r hr
  refine isBigO_of_le' (c := 1 + 1/r) l fun x => ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (weight_pos m r x).le]
  have h : |m x| ≤ 1 + (m x)^2 := by nlinarith [sq_abs (m x),sq_nonneg (|m x|-1)]
  have h₁ : 1 ≤ weight m r x := weight_one m hr x
  have h₂ : (m x)^2 ≤ 1/r * weight m r x := by
    rw [one_div, le_inv_mul_iff₀ hr]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  linarith

lemma Slow.add (hf : Slow l m f) (hg : Slow l m g) :
    Slow l m (fun x => f x + g x) := fun _ hr => (hf _ hr).add (hg _ hr)
lemma Slow.sub (hf : Slow l m f) (hg : Slow l m g) :
    Slow l m (fun x => f x - g x) := fun _ hr => (hf _ hr).sub (hg _ hr)
lemma Slow.mul (hf : Slow l m f) (hg : Slow l m g) :
    Slow l m (fun x => f x * g x) := by
  intro r hr
  have hh := half_pos hr
  exact ((hf _ hh).mul (hg _ hh)).congr' .rfl
    (Eventually.of_forall fun x => by dsimp; rw [weight_mul, add_halves])

lemma Slow.pow (hf : Slow l m f) (n : ℕ) : Slow l m (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (Slow.const (l := l) (m := m) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma Slow.neg (hf : Slow l m f) : Slow l m (fun x => -f x) := by
  simpa using (Slow.const (-1)).mul hf
lemma Slow.abs (hf : Slow l m f) : Slow l m (fun x => |f x|) := by
  intro r hr
  simpa [Real.norm_eq_abs] using (hf r hr).norm_left

lemma Slow.mono (hg : Slow l m g) (h : ∀ᶠ x in l, |f x| ≤ g x) : Slow l m f :=
  fun _ hr => (IsBigO.of_norm_eventuallyLE (by simpa only [Real.norm_eq_abs, Filter.EventuallyLE] using h :
    (fun x => ‖f x‖) ≤ᶠ[l] g)).trans (hg _ hr)

lemma Slow.congr (hf : Slow l m f) (h : f =ᶠ[l] g) : Slow l m g :=
  fun _ hr => (hf _ hr).congr' h .rfl

/-- The exact and comparison quantities may both have sub-Gaussian growth.
The difference has an additional factor δ, e.g. η log(1/η). -/
structure Near (l : Filter X) (m δ f p : X → ℝ) : Prop where
  now : Slow l m f
  base : Slow l m p
  error : ∀ r > (0 : ℝ), (fun x => f x - p x) =O[l] fun x => δ x * weight m r x

lemma Slow.same (hf : Slow l m f) : Near l m δ f f :=
  ⟨hf,hf,fun r _ => isBigO_of_le l (fun x => by simp only [sub_self, norm_zero]; exact norm_nonneg _)⟩

lemma Near.const (c : ℝ) : Near l m δ (fun _ => c) (fun _ => c) :=
  (Slow.const c).same

lemma Near.add (hf : Near l m δ f p) (hg : Near l m δ g q) :
    Near l m δ (fun x => f x + g x) (fun x => p x + q x) := by
  refine ⟨hf.now.add hg.now,hf.base.add hg.base,fun r hr => ?_⟩
  exact ((hf.error r hr).add (hg.error r hr)).congr' (Eventually.of_forall fun _ => by ring) .rfl

lemma Near.mul (hf : Near l m δ f p) (hg : Near l m δ g q) :
    Near l m δ (fun x => f x * g x) (fun x => p x * q x) := by
  refine ⟨hf.now.mul hg.now,hf.base.mul hg.base,fun r hr => ?_⟩
  have hr' := half_pos hr
  have e₁ := (hf.error _ hr').mul (hg.now _ hr')
  have e₂ := (hg.error _ hr').mul (hf.base _ hr')
  exact (e₁.add e₂).congr' (Eventually.of_forall fun x => by ring)
    (Eventually.of_forall fun x => by dsimp; rw [mul_assoc, weight_mul, add_halves])

lemma Near.neg (hf : Near l m δ f p) : Near l m δ (fun x => -f x) (fun x => -p x) := by
  simpa using (Near.const (-1)).mul hf

lemma Near.sub (hf : Near l m δ f p) (hg : Near l m δ g q) :
    Near l m δ (fun x => f x - g x) (fun x => p x - q x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Near.pow (hf : Near l m δ f p) (n : ℕ) :
    Near l m δ (fun x => f x ^ n) (fun x => p x ^ n) := by
  induction n with
  | zero => simpa using (Near.const (l := l) (m := m) (δ := δ) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma Near.of_majorant (hf : Slow l m f) (hp : Slow l m p) (hg : Slow l m g)
    (h : ∀ᶠ x in l, |f x - p x| ≤ |δ x| * g x) : Near l m δ f p := by
  refine ⟨hf,hp,fun r hr => ?_⟩
  refine (IsBigO.of_norm_eventuallyLE (by simpa only [Real.norm_eq_abs, Filter.EventuallyLE] using h :
    (fun x => ‖f x - p x‖) ≤ᶠ[l] fun x => |δ x| * g x)).trans ?_
  have hδ : (fun x => |δ x|) =O[l] δ := by
    simpa only [Real.norm_eq_abs] using (isBigO_refl δ l).norm_left
  exact hδ.mul (hg r hr)

/-- Losing half of a Gaussian exponent absorbs every preceding polynomial factor. -/
lemma Slow.damped (hf : Slow l m f) {r : ℝ} (hr : 0 < r) :
    ∃ K > (0 : ℝ), ∀ᶠ x in l, |f x| * weight m (-r) x ≤ K * weight m (-(r/2)) x := by
  obtain ⟨K,hK,h⟩ := isBigO_iff'.mp (hf _ (half_pos hr))
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (weight_pos _ _ _).le] at hx
  apply (mul_le_mul_of_nonneg_right hx (weight_pos m (-r) x).le).trans
  rw [mul_assoc, weight_mul, show r / 2 + -r = -(r/2) by ring]

end Band
end DelayedHopf

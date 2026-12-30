module

public import HopfSolutions.Proof.ArcMultiplier

/-! Reflection and parity of the sequence systems are preserved by convolution and averaging. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open Wiener
variable {u v : Modes} {i k l : ℤ}

def reflectFiber (i : ℤ) : Fiber i ≃ Fiber (-i) where
  toFun p := ⟨(-p.val.1,-p.val.2),by
    change -p.val.1 + -p.val.2 = -i
    rw [← neg_add,fiber_sum p]⟩
  invFun p := ⟨(-p.val.1,-p.val.2),by
    change -p.val.1 + -p.val.2 = i
    rw [← neg_add,fiber_sum p,neg_neg]⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def Mirror (u : Modes) := ∀ n, u (-n) = u n
def Kind (k : ℤ) (u : Modes) := ∀ n, n%2 ≠ k%2 → u n = 0

structure Shape (k : ℤ) (u : Modes) : Prop where
  sym : Mirror u
  parity : Kind k u

lemma Shape.relabel (hu : Shape k u) (h : k%2 = l%2) : Shape l u :=
  ⟨hu.sym,fun i hi => hu.parity i (by rwa [h])⟩

lemma Mirror.conv (hu : Mirror u) (hv : Mirror v) : Mirror (mul u v) := by
  intro n
  rw [mul_apply,mul_apply,conv_fiber,conv_fiber,← (reflectFiber n).tsum_eq]
  apply tsum_congr
  intro p
  change u (-p.val.1)*v (-p.val.2) = _
  rw [hu,hv]

lemma Kind.conv (hu : Kind k u) (hv : Kind l v) : Kind (k+l) (mul u v) := by
  intro n hn
  rw [mul_apply,conv_fiber]
  apply (tsum_congr (g := fun _ : Fiber n => (0:ℂ)) ?_).trans tsum_zero
  intro p
  have := fiber_sum p
  by_cases hi : p.val.1%2 = k%2
  · rw [hv _ (by omega),mul_zero]
  rw [hu _ hi,zero_mul]

lemma Shape.conv (hu : Shape k u) (hv : Shape l v) : Shape (k+l) (mul u v) :=
  ⟨hu.sym.conv hv.sym,hu.parity.conv hv.parity⟩

lemma Shape.add (hu : Shape k u) (hv : Shape k v) : Shape k (u+v) :=
  ⟨fun n => by rw [add_apply,add_apply,hu.sym,hv.sym],
    fun n h => by rw [add_apply,hu.parity n h,hv.parity n h,add_zero]⟩

lemma Shape.sub (hu : Shape k u) (hv : Shape k v) : Shape k (u-v) :=
  ⟨fun n => by rw [sub_apply,sub_apply,hu.sym,hv.sym],
    fun n h => by rw [sub_apply,hu.parity n h,hv.parity n h,sub_zero]⟩

lemma Shape.scale (hu : Shape k u) (c : ℂ) : Shape k (c • u) :=
  ⟨fun n => by rw [smul_apply,smul_apply,hu.sym],
    fun n h => by rw [smul_apply,hu.parity n h,mul_zero]⟩

lemma Shape.P (hu : Shape k u) : Shape k (P u) := by
  constructor
  · intro n
    rw [P_apply,P_apply,abs_neg,hu.sym]
  intro n hn
  simp [P_apply,hu.parity n hn]

lemma Shape.high (hu : Shape k u) : Shape k (high u) := by
  constructor
  · intro n
    rw [high_apply,high_apply,abs_neg,hu.sym]
  intro n hn
  simp [high_apply,hu.parity n hn]

lemma Shape.Q (hu : Shape k u) : Shape k (Q u) := by
  constructor
  · intro n
    simp [Q_apply,invWeight,hu.sym n]
  intro n hn
  simp [Q_apply,hu.parity n hn]

lemma twin_shape (hi : 0 < i) : Shape i (twin i) := by
  constructor
  · intro n
    simp only [twin_apply hi,abs_neg]
  intro n hn
  rw [twin_apply hi,ite_eq_right]
  rcases le_total 0 n with h|h
  · rw [abs_of_nonneg h]; omega
  rw [abs_of_nonpos h]; omega

lemma shape_e : Shape 1 e := twin_shape one_pos
lemma shape_e₃ : Shape 1 e₃ := (twin_shape (by decide : (0:ℤ) < 3)).relabel (by decide)

lemma shape_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Modes}
    (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, Shape k (f x)) : Shape k (∫ x, f x ∂μ) := by
  constructor
  · intro n
    rw [eval_int hf,eval_int hf]
    exact integral_congr_ae (h.mono fun _ hu => hu.sym _)
  intro n hn
  rw [eval_int hf]
  exact integral_eq_zero_of_ae (h.mono fun _ hu => hu.parity _ hn)

lemma shape_limit {X : Type*} {f : X → Modes} {L : Filter X} [L.NeBot]
    (hf : Tendsto f L (𝓝 u)) (hs : ∀ᶠ x in L, Shape k (f x)) : Shape k u := by
  have h (n : ℤ) : Tendsto (fun x => f x n) L (𝓝 (u n)) :=
    ((atMode n).continuous.tendsto u).comp hf
  exact ⟨fun n => tendsto_nhds_unique_of_eventuallyEq (h _) (h _)
    (hs.mono fun _ h => h.sym n),fun n hn =>
    tendsto_nhds_unique_of_eventuallyEq (h _) tendsto_const_nhds
      (hs.mono fun _ h => h.parity n hn)⟩

end Arc
end DelayedHopf

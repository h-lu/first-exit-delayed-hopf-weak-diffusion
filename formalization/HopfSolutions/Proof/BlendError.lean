module

public import HopfSolutions.Proof.SeedError

/-! Bilinear propagation of a pure low-frequency error and a carrier error with different scales. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Cells Wiener
variable {p w : ℤ → ℝ} {f g v u : ℤ → ℂ} {x y z r K M N L : ℝ}

lemma conv_change (hf : Summable f) (hg : Summable g)
    (hv : Summable v) (hu : Summable u) :
    conv f g - conv v u = conv (f-v) g + conv v (g-u) := by
  funext j
  have s {a b : ℤ → ℂ} (ha : Summable a) (hb : Summable b) :
      Summable (fun q : Fiber j => a q.val.1*b q.val.2) := (prod_summable ha hb).subtype _
  rw [Pi.sub_apply,Pi.add_apply,conv_fiber,conv_fiber,conv_fiber,conv_fiber,
    ← (s hf hg).tsum_sub (s hv hu)]
  simp only [Pi.sub_apply]
  rw [← (s (hf.sub hv) hg).tsum_add (s hv (hg.sub hu))]
  apply tsum_congr
  intro q
  ring

lemma blend_add {a b : ℝ} (hf : Blend p w f x y) (hg : Blend p w g a b) :
    Blend p w (f+g) (x+a) (y+b) := by
  intro j
  exact (norm_add_le_of_le (hf j) (hg j)).trans_eq (by ring)

lemma blend_sum (h : Cells.Mixed p w K) (hf : Blend p w f x y) : Summable f :=
  ((h.lo.sum.mul_left x).add (h.hi.sum.mul_left y)).of_norm_bounded hf

structure Contrast (p w : ℤ → ℝ) (x y z M : ℝ) (f v : ℤ → ℂ) : Prop where
  pos : 0 < M
  all : Blend p w f (M*x) (M*y)
  main : Blend p w v 0 (M*y)
  delta : Blend p w (f-v) (M*x) (M*z)

structure Scales (L x y z : ℝ) : Prop where
  one : 1 ≤ L
  low : x ∈ Icc 0 1
  high : y ≤ L
  err : z ∈ Icc 0 y
  link : x*y ≤ L*z

def cost (K L M N : ℝ) := 6*K^2*L*M*N

lemma Scales.pos (h : Scales L x y z) : 0 < L := zero_lt_one.trans_le h.one
lemma Scales.upper (h : Scales L x y z) : 0 ≤ y := h.err.1.trans h.err.2
lemma Scales.mul (h : Scales L x y z) (g : Scales L r y z) : Scales L (x*r) y z :=
  ⟨h.one,⟨mul_nonneg h.low.1 g.low.1,(mul_le_of_le_one_right h.low.1 g.low.2).trans h.low.2⟩,h.high,h.err,
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.low.1 g.low.2) h.upper).trans h.link⟩

lemma Contrast.star (h : Cells.Mixed p w K) (hc : Contrast p w x y z M f v) :
    Contrast p w x y z M (fun j => conj (f (-j))) (fun j => conj (v (-j))) := by
  refine ⟨hc.pos,h.star hc.all,h.star hc.main,?_⟩
  simpa only [Pi.sub_apply,map_sub] using! h.star hc.delta

lemma cost_pos (hk : 0 < K) (hl : 0 < L) (hm : 0 < M) (hn : 0 < N) : 0 < cost K L M N := by
  unfold cost
  positivity

lemma cost_ge (hk : 1 ≤ K) (hl : 1 ≤ L) (hm : 0 < M) (hn : 0 < N)
    (hx : 0 ≤ x) (hr : 0 ≤ r) :
    M*x*(N*r)*K ≤ cost K L M N*(x*r) := by
  have hp := zero_lt_one.trans_le hk
  have h : K ≤ 6*K^2*L := (le_self_pow₀ hk (by decide : 2 ≠ 0)).trans
    ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 6)).trans
      (le_mul_of_one_le_right (by positivity) hl))
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ M*N*x*r)]


lemma Contrast.product (h : Cells.Mixed p w K) (hx : Scales L x y z) (hr : Scales L r y z)
    (hf : Contrast p w x y z M f v) (hg : Contrast p w r y z N g u) :
    Contrast p w (x*r) y z (cost K L M N) (conv f g) (conv v u) := by
  have hk := h.pos
  have hl := hx.pos
  have hm := hf.pos
  have hn := hg.pos
  have h₁ := hx.low.1
  have h₂ := hr.low.1
  have hy := hx.upper
  have hz := hx.err.1
  have hw := cost_ge h.one hx.one hm hn h₁ h₂
  have hA : 0 ≤ K^2*L*M*N*y := by positivity
  have hB : 0 ≤ K^2*L*M*N*z := by positivity
  have hb : y ≤ K*L := hx.high.trans (le_mul_of_one_le_left hl.le h.one)
  have hi : x ≤ L := hx.low.2.trans hx.one
  have hj : r ≤ L := hr.low.2.trans hx.one
  have hxy := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ K^2*M*N*y)
  have hry := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ K^2*M*N*y)
  have hyy := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ K*M*N*y)
  refine ⟨cost_pos hk hl hm hn,?_,?_,?_⟩
  · apply h.increase (h.conv (by positivity) (by positivity) (by positivity) (by positivity)
      hf.all hg.all) hw
    unfold cost
    linarith only [hxy,hry,hyy,hA]
  · apply h.increase (h.conv le_rfl (by positivity) le_rfl (by positivity)
      hf.main hg.main) (by simp)
    unfold cost
    linarith only [hyy,hA]
  rw [conv_change (blend_sum h hf.all) (blend_sum h hg.all)
    (blend_sum h hf.main) (blend_sum h hg.main)]
  have he := h.conv (by positivity) (by positivity) (by positivity) (by positivity)
    hf.delta hg.all
  have hh := h.conv le_rfl (by positivity) (by positivity) (by positivity)
    hf.main hg.delta
  apply h.increase (blend_add he hh) (by simpa using hw)
  have h₃ : 0 ≤ K^2*M*N := by positivity
  have hz₁ := mul_le_mul_of_nonneg_right hx.link h₃
  have hz₂ := mul_le_mul_of_nonneg_right hr.link h₃
  have hz₃ := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ K^2*M*N*z)
  have hz₄ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ K*M*N*z)
  unfold cost
  linarith only [hz₁,hz₂,hz₃,hz₄,hB]


lemma Contrast.final_delta (h : Cells.Mixed p w K) (hx : Scales L x y z) (hr : Scales L r y z)
    (hf : Contrast p w x y z M f v) (hg : Contrast p w r y z N g u)
    {d : ℝ} (hi : x ≤ d) (hj : r ≤ d) (hd : z ≤ d) :
    Blend p w (conv f g - conv v u) (cost K L M N*(x*r)) (cost K L M N*d*y) := by
  have hk := h.pos
  have hl := hx.pos
  have hm := hf.pos
  have hn := hg.pos
  have h₁ := hx.low.1
  have h₂ := hr.low.1
  have hy := hx.upper
  have hz := hx.err.1
  have hw := cost_ge h.one hx.one hm hn h₁ h₂
  rw [conv_change (blend_sum h hf.all) (blend_sum h hg.all)
    (blend_sum h hf.main) (blend_sum h hg.main)]
  have he := h.conv (by positivity) (by positivity) (by positivity) (by positivity)
    hf.delta hg.all
  have hh := h.conv le_rfl (by positivity) (by positivity) (by positivity)
    hf.main hg.delta
  apply h.increase (blend_add he hh) (by simpa using hw)
  have hxy := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ K^2*M*N*y)
  have hry := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ K^2*M*N*y)
  have hrz := mul_le_mul_of_nonneg_right (mul_le_mul hx.err.2 hj h₂ hy) (by positivity : 0 ≤ K^2*M*N)
  have hz' := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ K^2*M*N*y)
  have h₀ := hz.trans hd
  have h₃ := mul_le_mul_of_nonneg_right h.one (by positivity : 0 ≤ K*M*N*z*y)
  have h₄ := mul_le_mul_of_nonneg_right hx.one (by positivity : 0 ≤ K^2*M*N*d*y)
  unfold cost
  linarith only [hxy,hry,hrz,h₃,h₄,hz',show 0 ≤ K^2*M*N*d*y by positivity]

end Late
end DelayedHopf

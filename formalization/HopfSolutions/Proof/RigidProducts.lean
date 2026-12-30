module

public import HopfSolutions.Proof.RigidSlope

/-! The two intensity products and the product of the waves share a logarithmic slope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rigidity

open Theta
open Complex (I)

variable {a : Data} {τ b z c w : ℂ} {x y p ξ α : ℝ}
variable {f g P Q C T : ℂ → ℂ} {N : ℕ → ℤ} {Z : ℕ → ℂ} {D : ℕ → ℝ}

def flip (f : ℂ → ℂ) (z : ℂ) := f (-z)
def mirror (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))
def pair (f : ℂ → ℂ) := f * flip f

lemma flip_diff (hf : Differentiable ℂ f) : Differentiable ℂ (flip f) :=
  hf.comp differentiable_id.neg

lemma mirror_diff (hf : Differentiable ℂ f) : Differentiable ℂ (mirror f) :=
  fun z => differentiableAt_conj_conj_iff.mpr (hf (conj z))

lemma pair_diff (hf : Differentiable ℂ f) : Differentiable ℂ (pair f) := hf.mul (flip_diff hf)

lemma log_flip (hf : Differentiable ℂ f) (z : ℂ) :
    logDeriv (flip f) z = -logDeriv f (-z) := by
  have hd : HasDerivAt (flip f) (deriv f (-z) * -1) z :=
    (hf (-z)).hasDerivAt.comp z (hasDerivAt_id' z).neg
  rw [logDeriv_apply,hd.deriv,logDeriv_apply,flip]
  ring

lemma log_mirror (z : ℂ) : logDeriv (mirror f) z = conj (logDeriv f (conj z)) := by
  rw [logDeriv_apply,logDeriv_apply,map_div₀,show mirror f = conj ∘ f ∘ conj from rfl,
    deriv_conj_conj]
  rfl

lemma Slope.mul (h : Slope Z N f c) (h' : Slope Z N g w) (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) : Slope Z N (f*g) (c+w) := by
  refine ⟨(h.1.and h'.1).mono (fun _ hk => mul_ne_zero hk.1 hk.2),(h.2.add h'.2).congr' ?_⟩
  filter_upwards [h.1,h'.1] with k hk hl
  rw [logDeriv_mul _ hk hl (hf _) (hg _),add_div]

lemma Slope.flip (h : Slope (fun k => -Z k) (fun k => -N k) f c) (hf : Differentiable ℂ f) :
    Slope Z N (Rigidity.flip f) c := by
  refine ⟨h.1,h.2.congr fun k => ?_⟩
  rw [log_flip hf,Int.cast_neg,div_neg,neg_div]

lemma Slope.mirror (h : Slope (fun k => conj (Z k)) (fun k => -N k) f drift) :
    Slope Z N (Rigidity.mirror f) drift := by
  have he : -conj drift = drift := by simp [drift,map_ofNat]
  have ht := (continuous_star.continuousAt.tendsto.comp h.2).neg
  change Tendsto _ _ (𝓝 (-conj drift)) at ht
  rw [he] at ht
  refine ⟨h.1.mono (fun k hk => by simp [Rigidity.mirror,hk]),ht.congr fun k => ?_⟩
  change -conj (logDeriv f (conj (Z k))/((-N k:ℤ):ℂ)) = _
  rw [log_mirror,Int.cast_neg,map_div₀,map_neg,map_intCast,div_neg,neg_neg]


def points (τ : ℂ) (N : ℕ → ℤ) (x : ℝ) := fun k => Theta.up τ (N k) x

lemma power_slope (hf : Law τ b f) (hx : f x ≠ 0) (hn : Rising N) (hr : Returns N τ.re) :
    Slope (points τ N x) N (Theta.power f) (drift+drift) := by
  refine (shifted_slope hf hx hn hr).mul (Slope.mirror ?_) hf.diff (mirror_diff hf.diff)
  simpa only [points,Theta.up,map_add,map_mul,map_intCast,Complex.conj_ofReal,Complex.conj_I,
    Int.cast_neg,neg_mul,mul_neg] using shifted_slope hf hx hn.neg (returns_neg hr)

lemma flip_slope (hf : Law τ b f) (hx : f (-x) ≠ 0) (hn : Rising N) (hr : Returns N τ.re) :
    Slope (points τ N x) N (flip f) drift := by
  refine Slope.flip ?_ hf.diff
  simpa only [points,Theta.up,neg_add,Int.cast_neg,Complex.ofReal_neg,neg_mul] using
    shifted_slope hf (x := -x) (by rwa [Complex.ofReal_neg]) hn.neg (returns_neg hr)

structure Return (x : ℝ) (P Q C : ℂ → ℂ) (Z : ℕ → ℂ) (N : ℕ → ℤ) (D : ℕ → ℝ) : Prop where
  rising : Rising N
  pos : ∀ k, 0 < D k
  left : Tendsto (fun k => P (Z k) / D k) atTop (𝓝 (P x))
  right : Tendsto (fun k => Q (Z k) / D k) atTop (𝓝 (Q x))
  first : Slope Z N P (drift+drift)
  second : Slope Z N Q (drift+drift)
  both : Slope Z N C (drift+drift)

theorem returns (hf : Law τ b f) (hx : f x ≠ 0) (hy : f (-x) ≠ 0) :
    ∃ Z N D, Return x (Theta.power f) (flip (Theta.power f)) (pair f) Z N D := by
  obtain ⟨N,hN,hr,hs,hu⟩ := simultaneous τ.re (2*(x+b.re)) (2*(-x+b.re))
  have hn := rising hN
  refine ⟨points τ N x,N,fun k => rise τ (N k),hn,fun _ => rise_pos _ _,
    power_limit hf x hr hs,?_,power_slope hf hx hn hr,?_,
    (shifted_slope hf hx hn hr).mul (flip_slope hf hy hn hr) hf.diff (flip_diff hf.diff)⟩
  · simpa [points,Theta.up,rise,flip,neg_add,add_comm] using
      power_limit hf (-x) (returns_neg hr) (returns_neg hu)
  apply Slope.flip _ (power_diff hf.diff)
  rw [show (fun k => -points τ N x k) = points τ (fun k => -N k) (-x) by
    funext k; simp [points,Theta.up,add_comm]]
  exact power_slope hf (x := -x) (by rwa [Complex.ofReal_neg]) hn.neg (returns_neg hr)

end Rigidity
end DelayedHopf

module

public import HopfSolutions.Proof.CompareReaction

/-! Stability for any bounded smooth reconstruction with small equation and initial errors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

def defect (a : Data) (η χ : ℝ) (X : Space) (U V : ℝ → ℝ → ℂ) (s x : ℝ) :=
  (eps η:ℂ)*V s x - ((s-Complex.I)*U s x +
    eps η*(a.R-Complex.I*a.D)*iteratedDeriv 2 (U s) x -
    beta χ*(‖U s x‖^2:ℝ)*U s x + (η:ℂ)^2*forcing a (X+(x:Space)))

lemma residual (hu : ContDiff ℝ 2 (U s)) (hp : ContDiff ℝ 2 (P s))
    (hs : s ∈ a.window) (hc : |χ| ≤ χ₀) (hb : ‖U s x‖ ≤ K) (hq : ‖P s x‖ ≤ K)
    (he : defect a η χ X U V s x = 0) (hd : ‖defect a η χ X P Q s x‖ ≤ ε) :
    ‖(η^2)^2 • (V-Q) s x - diffusion a * lap (η^2) ((U-P) s) x‖ ≤
      lipCost a χ₀ K * ‖(U-P) s x‖ + ε := by
  let f := (η:ℂ)^2*forcing a (X+(x:Space))
  have eq : (η^2)^2 • (V-Q) s x - diffusion a * lap (η^2) ((U-P) s) x =
      lower s χ (U s x) f - lower s χ (P s x) f - defect a η χ X P Q s x := by
    have h₂ : iteratedDeriv 2 (U s-P s) x =
        iteratedDeriv 2 (U s) x - iteratedDeriv 2 (P s) x :=
      iteratedDeriv_sub (n := 2) (by simpa using hu.contDiffAt (x := x))
        (by simpa using hp.contDiffAt (x := x))
    rw [← add_zero (lower .. - _ - _),← he]
    simp only [Pi.sub_apply,lap,diffusion,lower,defect,h₂,Complex.real_smul,eps,f]
    push_cast
    ring
  rw [eq]
  exact (norm_sub_le ..).trans (add_le_add (reaction hs hc hb hq f) hd)

structure Approx (a : Data) (η χ : ℝ) (X : Space) (l h r M ε : ℝ)
    (u₀ : Trajectory) (U V : ℝ → ℝ → ℂ) : Prop extends Path l h r M U V where
  initial : ∀ x ∈ Icc (-r) r, ‖U l x - lift X u₀ l x‖ ≤ ε
  equation : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r, ‖defect a η χ X U V s x‖ ≤ ε

lemma Approx.error (p : Approx a η χ X l h r M ε u₀ U V) (ha : a.Valid)
    (he : 0 < η) (hc : |χ| ≤ χ₀) (hw : Icc l h ⊆ a.window)
    (hr : 0 ≤ r) (hd : decay (η^2) r ≤ ε) (hk : M ≤ K)
    (q : Solution a η χ K H u₀) :
    Error a (η^2) l h r (K+M) (lipCost a χ₀ K) ε (lift X u₀-U) (lift X (deriv u₀)-V) := by
  have g := q.path hw X r
  refine ⟨g.sub p.toPath,ha,sq_pos_of_pos he,hr,lipCost_nn ..,hd,?_,?_⟩
  · intro x hx
    simpa only [Pi.sub_apply,norm_sub_rev (U l x)] using p.initial x hx
  intro s hs x hx
  have hs' := mem_Icc_of_Ioo hs
  exact residual (g.smooth s hs) (p.smooth s hs) (hw hs') hc (g.bound s hs' x hx)
    ((p.bound s hs' x hx).trans hk)
    (sub_eq_zero.mpr (q.equation (inner_window hw hs) X x)) (p.equation s hs x hx)

end LocalPDE
end DelayedHopf

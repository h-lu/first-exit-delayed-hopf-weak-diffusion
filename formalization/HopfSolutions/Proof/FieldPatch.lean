module

public import HopfSolutions.Proof.FieldBudget

/-! A single analytic interface on the three comparison patches and its behavior under reflection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Field

open Branch Taylor Carrier

variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

variable {p : Patch}


def speed (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad) (X : Space) (t : ℂ) :
    Patch → Quad
  | .outer => F a χ (extended a W X t)
  | .upper => upperD a η χ W v X t
  | .lower => fun i j => conj (upperD a η χ W v X (conj t) i.other j)

def rest (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad) (X : Space) (t : ℂ)
    (p : Patch) (i : Channel) (j : Side) :=
  let u := model a η χ W v X t p
  speed a η χ W v X t p i j - F a χ u i j - η*G a χ u i j

lemma speed_exact (ha : a.Valid) (hW : ContinuedFamily a η χ A W)
    (ht : modelDomain a η χ X t p) (v : Quad) (i j) :
    HasDerivAt (fun s => model a η χ W v X s p i j)
      (speed a η χ W v X t p i j) t := by
  cases p
  · exact extended_D ha hW ht i j
  · exact upper_D ha hW ht v i j
  have hd := (upper_D (X := X) (t := conj t) ha hW ht v i.other j).conj_conj
  rw [starRingEnd_self_apply] at hd
  exact hd

lemma rest_lower (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (t : ℂ) (i j) :
    rest a η χ W v X t .lower i j = conj (error a η χ W v X (conj t) i.other j) := by
  cases i <;> simp [rest,error,speed,model,F,G,pair,Channel.coeff,Channel.other,map_ofNat]

structure PatchData (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) (R r K : ℝ) : Prop where
  domain : ∀ x : ℝ, |x| ≤ R → modelDomain a η χ (X+(x:Space)) t p
  size : ∀ i j, Disk R (K/Real.sqrt r) (fun x => model a η χ W v (X+(x:Space)) t p i j)
  residual : ∀ i j, Disk R (K*η/r^2/Real.sqrt r * weight η r)
    (fun x => rest a η χ W v (X+(x:Space)) t p i j)

lemma PatchData.flip (h : PatchData a η χ W v X .upper (conj t) R r K) :
    PatchData a η χ W v X .lower t R r K := by
  refine ⟨h.domain,fun i j => (h.size i.other j).mirror,?_⟩
  intro i j
  exact (h.residual i.other j).mirror.congr fun x _ => (rest_lower ..).symm

lemma upper_patch (q : Tip a η χ χ₀ K R₀ B C H δ θ r R A W X z t)
    (hL : 0 < L) (hv : ∀ i j, ‖correctorVector a χ i j‖ ≤ L)
    (hN : 0 < N) (hc : Control a χ₀ N) :
    PatchData a η χ W (correctorVector a χ) X .upper t R r (capacity a χ₀ K B C H L N) :=
  ⟨fun _ hy => q.in_domain hy,upper_bound q hL hv N,residual_bound q hN hc L⟩

end Field
end DelayedHopf

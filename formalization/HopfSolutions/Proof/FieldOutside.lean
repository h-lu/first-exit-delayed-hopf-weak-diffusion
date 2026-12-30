module

public import HopfSolutions.Proof.OuterAway

/-! Outer-patch size and residual, and monotonicity of the common disk estimates. -/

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


open Outer

lemma coeff_size (i : Channel) (z : ℂ) : ‖i.coeff z‖ = ‖z‖ := by
  cases i <;> simp [Channel.coeff]

lemma beta_cap (hc : |χ| ≤ χ₀) : ‖beta χ‖ ≤ 1+χ₀ := by
  apply (norm_add_le 1 (Complex.I*(χ:ℂ))).trans
  simpa

def price (a : Data) (χ₀ B : ℝ) :=
  let P := 1+χ₀
  let Q := P/‖8*a.Λ‖
  P*B*((2*Q*(B*B))*(B*B) + Q*((B*B)*(B*B)))

lemma quintic (hχ : |χ| ≤ χ₀) (hu : ∀ i j, Disk R B (fun x => U x i j)) (i j) :
    Disk R (price a χ₀ B) (fun x => G a χ (U x) i j) := by
  have hp (i j) : Disk R (B*B) (fun x => pair (U x) i j) := (hu i j).mul (hu i.other j)
  have ht (i : Channel) : Disk R ((1+χ₀)/‖8*a.Λ‖) (fun _ => i.coeff (third a χ)) := by
    apply (disk_const ..).mono le_rfl
    rw [coeff_size,third,norm_div,norm_neg]
    exact div_le_div_of_nonneg_right (beta_cap hχ) (norm_nonneg _)
  have hb : Disk R (1+χ₀) (fun _ => -i.coeff (beta χ)) := by
    apply (disk_const ..).mono le_rfl
    rw [norm_neg,coeff_size]
    exact beta_cap hχ
  have hd := (hb.mul (hu i j)).mul
    (((((ht i).scale 2).mul (hp i j)).mul (hp i j.other)).add
      ((ht i.other).mul ((hp i j.other).mul (hp i j.other))))
  simp only [Complex.norm_ofNat] at hd
  simpa only [G,price,pow_two] using hd

lemma outer_data (hχ : |χ| ≤ χ₀) (he : 0 < η) (hr : 0 < r) (hu : r ≤ 1)
    (hB : 0 < B) (h : PairBox a η χ W X t R₀ H B)
    (hw : ‖w-t‖ ≤ H) (v : Quad) :
    PatchData a η χ W v X .outer w R₀ r (max B (price a χ₀ B)) := by
  let M := max B (price a χ₀ B)
  have hm : 0 < M := lt_max_of_lt_left hB
  have hs : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have hd : M ≤ M/Real.sqrt r :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mpr (mul_le_of_le_one_right hm.le hs)
  refine ⟨(h.1.plain hw).1,fun i j =>
    (h.plain hw i j).mono le_rfl ((le_max_left ..).trans hd),?_⟩
  intro i j
  have hu' := (quintic (a := a) (U := fun x => extended a W (X+(x:Space)) w)
    hχ (h.plain hw) i j).scale (-(η:ℂ))
  apply (hu'.mono le_rfl ?_).congr
  · intro x _
    simp [rest,speed,model]
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  have hc : r^2*Real.sqrt r ≤ weight η r := by
    have hb : r^2 ≤ r := by nlinarith
    exact ((mul_le_of_le_one_right (sq_nonneg r) hs).trans hb).trans (weight_radius hr hu η)
  rw [div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ η*M*(r^2*Real.sqrt r) := by gcongr; exact le_max_right ..
    _ ≤ η*M*weight η r := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold M; ring


lemma PatchData.mono (h : PatchData a η χ W v X p t R r B)
    (he : 0 < η) (hr : 0 < r) (hd : R₀ ≤ R) (hk : B ≤ K) :
    PatchData a η χ W v X p t R₀ r K := by
  refine ⟨fun _ hx => h.domain _ (hx.trans hd),fun i j => (h.size i j).mono hd
    (div_le_div_of_nonneg_right hk (Real.sqrt_nonneg _)),fun i j =>
      (h.residual i j).mono hd ?_⟩
  have := weight_pos hr η
  gcongr

lemma Interior.mono (h : Interior a η χ W v X p t R r B)
    (he : 0 < η) (hr : 0 < r) (hd : R₀ ≤ R) (hk : B ≤ K) :
    Interior a η χ W v X p t R₀ r K := by
  have hc := div_le_div_of_nonneg_right hk (Real.sqrt_nonneg r)
  exact ⟨h.localData.mono (fun _ h' => h'.mono he hr hd hk),h.side,h.slit,h.norm,h.diag,
    fun i j => (h.cost i j).trans hc,
    fun i j => (h.lead i j).trans (mul_le_mul_of_nonneg_right hc (weight_pos hr η).le)⟩

end Field
end DelayedHopf

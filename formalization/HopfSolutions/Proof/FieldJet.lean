module

public import HopfSolutions.Proof.FieldPatch

/-! Identification of the frozen ModelAt coefficients and differentiation on a fixed patch. -/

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


abbrev Series := ℕ → ℂ
abbrev Packet := Channel → Side → Series

def coefficients (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) : Packet :=
  fun i j => coef (fun x => model a η χ W v (X+(x:Space)) t p i j)

def velocity (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) : Packet :=
  fun i j => coef (fun x => speed a η χ W v (X+(x:Space)) t p i j)

def residual (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) : Packet :=
  fun i j => coef (fun x => rest a η χ W v (X+(x:Space)) t p i j)

lemma F_analytic (h : ∀ i j, AnalyticAt ℝ (fun x => U x i j) y) (a : Data) (χ : ℝ) (i j) :
    AnalyticAt ℝ (fun x => F a χ (U x) i j) y := by
  unfold F pair
  fun_prop

lemma G_analytic (h : ∀ i j, AnalyticAt ℝ (fun x => U x i j) y) (a : Data) (χ : ℝ) (i j) :
    AnalyticAt ℝ (fun x => G a χ (U x) i j) y := by
  unfold G pair
  fun_prop

lemma PatchData.models (h : PatchData a η χ W v X p t R r K) (hR : 0 < R) :
    ModelAt a η χ W v X t p (coefficients a η χ W v X p t) := by
  refine ⟨?_,fun i j => ⟨(h.size i j).an hR,fun _ => rfl⟩⟩
  filter_upwards [Metric.ball_mem_nhds 0 hR] with y hy
  apply h.domain
  simpa [Metric.mem_ball] using (Metric.mem_closedBall.mp (Metric.ball_subset_closedBall hy))

lemma PatchData.speed_an (h : PatchData a η χ W v X p t R r K) (hy : |y| < R) (i j) :
    AnalyticAt ℝ (fun x : ℝ => speed a η χ W v (X+(x:Space)) t p i j) y := by
  let b (x : ℝ) := model a η χ W v (X+(x:Space)) t p
  have hb (i j) : AnalyticAt ℝ (fun x => b x i j) y := (h.size i j).analytic hy
  apply ((((h.residual i j).analytic hy).add
    (analyticAt_const (v := (η:ℂ)) |>.mul (G_analytic hb a χ i j))).add
    (F_analytic hb a χ i j)).congr
  filter_upwards with x
  simp only [rest,b,Pi.add_apply,Pi.mul_apply,sub_add_cancel]

theorem differentiate (ha : a.Valid) (hW : ContinuedFamily a η χ A W)
    (h : ∀ᶠ w in 𝓝 t, PatchData a η χ W v X p w R r K) (hR : 0 < R) (i j d) :
    HasDerivAt (fun w => coefficients a η χ W v X p w i j d)
      (velocity a η χ W v X p t i j d) t := by
  apply coefficient_at (r := R) (C := K/Real.sqrt r)
    (u := fun s x => model a η χ W v (X+(x:Space)) s p i j)
    (v := fun s x => speed a η χ W v (X+(x:Space)) s p i j) hR _ d
  filter_upwards [h] with w hw
  exact ⟨hw.size i j,fun x hx => ⟨speed_exact ha hW (hw.domain x (by linarith)) v i j,
    hw.speed_an (by linarith) i j⟩⟩


open Rebuild Growth

def pairP (u : Packet) (i : Channel) (j : Side) : Series := Rebuild.times (u i j) (u i.other j)

def Fp (a : Data) (χ : ℝ) (u : Packet) : Packet := fun i j =>
  i.coeff a.lam • u i j - i.coeff (beta χ) • Rebuild.times (u i j)
    (pairP u i j + (2:ℂ) • pairP u i j.other)

def Gp (a : Data) (χ : ℝ) (u : Packet) : Packet := fun i j =>
  (-i.coeff (beta χ)) • Rebuild.times (u i j)
    ((2*i.coeff (third a χ)) • Rebuild.times (pairP u i j) (pairP u i j.other) +
      i.other.coeff (third a χ) • Rebuild.times (pairP u i j.other) (pairP u i j.other))

def seriesOf (U : ℝ → Quad) : Packet := fun i j => coef (fun x => U x i j)

lemma pair_an (h : ∀ i j, AnalyticAt ℝ (fun x => U x i j) 0) (i j) :
    AnalyticAt ℝ (fun x => pair (U x) i j) 0 := (h i j).mul (h i.other j)

lemma coef_pair (h : ∀ i j, AnalyticAt ℝ (fun x => U x i j) 0) (i j) :
    coef (fun x => pair (U x) i j) = pairP (seriesOf U) i j :=
  coef_mul (h i j) (h i.other j)

lemma coef_F (h : ∀ i j, AnalyticAt ℝ (fun x => U x i j) 0) (a : Data) (χ : ℝ) (i j) :
    coef (fun x => F a χ (U x) i j) = Fp a χ (seriesOf U) i j := by
  have hh := pair_an h i
  simp only [F,mul_assoc (i.coeff (beta χ))]
  rw [coef_sub (by fun_prop) (by fun_prop),coef_scale,coef_scale,
    coef_mul (h i j) (by fun_prop),coef_add (hh j) (by fun_prop),coef_scale,
    coef_pair h,coef_pair h]
  rfl

lemma coef_G (h : ∀ i j, AnalyticAt ℝ (fun x => U x i j) 0) (a : Data) (χ : ℝ) (i j) :
    coef (fun x => G a χ (U x) i j) = Gp a χ (seriesOf U) i j := by
  have hh := pair_an h i
  simp only [G,mul_assoc (-i.coeff (beta χ)),mul_assoc (2*i.coeff (third a χ)),sq]
  rw [coef_scale,coef_mul (h i j) (by fun_prop),coef_add (by fun_prop) (by fun_prop),
    coef_scale,coef_scale,coef_mul (hh j) (hh _),coef_mul (hh _) (hh _),coef_pair h,coef_pair h]
  rfl


lemma PatchData.system (h : PatchData a η χ W v X p t R r K) (hR : 0 < R) (i j) :
    let b := coefficients a η χ W v X p t
    velocity a η χ W v X p t i j =
      Fp a χ b i j + (η:ℂ) • Gp a χ b i j + Field.residual a η χ W v X p t i j := by
  let u (x : ℝ) := model a η χ W v (X+(x:Space)) t p
  have hu (i j) : AnalyticAt ℝ (fun x => u x i j) 0 := (h.size i j).an hR
  change velocity _ _ _ _ _ _ _ _ _ _ = Fp a χ (seriesOf u) i j +
    (η:ℂ) • Gp a χ (seriesOf u) i j + _
  have hd := h.speed_an (y := 0) (by simpa) i j
  have hf := F_analytic hu a χ i j
  have hg := G_analytic hu a χ i j
  have he : Field.residual a η χ W v X p t i j =
      velocity a η χ W v X p t i j - Fp a χ (seriesOf u) i j - (η:ℂ) • Gp a χ (seriesOf u) i j := by
    unfold Field.residual rest
    change coef (fun x : ℝ => speed a η χ W v (X+(x:Space)) t p i j - F a χ (u x) i j -
      η*G a χ (u x) i j) = _
    rw [coef_sub (hd.fun_sub hf) (analyticAt_const.fun_mul hg),coef_sub hd hf,coef_scale,
      coef_F hu,coef_G hu]
    rfl
  rw [he]
  abel

end Field
end DelayedHopf

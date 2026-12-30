module

public import HopfSolutions.Proof.TaylorCompact

/-! A common analytic neighborhood of all positive intensities on the lattice sublevel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p q : ℂ} {α β' : ℂ → ℂ} {j : Channel}


def scaleFactor (a : Data) (p q : ℂ) :=
  argMap p q (2*a.M*Geometry.duration p q)

structure Zone (a : Data) (K : ℝ) (p q : ℂ) : Prop where
  valid : Geometry.Domain a p q
  mul : p*q ∈ Complex.slitPlane
  clock : ‖Geometry.instant a p q‖ ≤ K
  logp : ‖Complex.log p‖ ≤ K
  logq : ‖Complex.log q‖ ≤ K
  scale : ‖scaleFactor a p q‖ ≤ K

lemma Zone.strengthen (h : Zone a K p q) (he : K ≤ H) : Zone a H p q :=
  ⟨h.valid,h.mul,h.clock.trans he,h.logp.trans he,h.logq.trans he,h.scale.trans he⟩

lemma zone_local (ha : a.Valid) (hp : 0 < P) (hq : 0 < Q) :
    ∃ K > (0:ℝ), ∀ᶠ y : ℂ × ℂ in 𝓝 ((P:ℂ),(Q:ℂ)), Zone a K y.1 y.2 := by
  have hu := Geometry.domain_real ha hp hq
  have hv : (P:ℂ)*Q ∈ Complex.slitPlane := by rw [← Complex.ofReal_mul]; exact Geometry.real_mem (mul_pos hp hq)
  let l := 𝓝 ((P:ℂ),(Q:ℂ))
  have ht : Tendsto Prod.fst l (𝓝 (P:ℂ)) := continuous_fst.continuousAt
  have hs : Tendsto Prod.snd l (𝓝 (Q:ℂ)) := continuous_snd.continuousAt
  obtain ⟨he,hx⟩ := hu.limit ht hs
  have hq' := Complex.slitPlane_ne_zero hu.2.1
  have hr : Tendsto (fun y => Geometry.rel y.1 y.2) l (𝓝 (Geometry.rel P Q)) := (ht.sub hs).div hs hq'
  have hd := (((Geometry.ψ_analytic hu.2.2.1).continuousAt.tendsto.comp hr).div hs hq').const_mul
    (2*a.M:ℂ)
  have hc : Tendsto (fun y => scaleFactor a y.1 y.2) l (𝓝 (scaleFactor a P Q)) :=
    ((ht.sub hs).mul ((cbrt_analytic hu.2.2.2).continuousAt.tendsto.comp hd)).div
      ((cbrt_analytic hv).continuousAt.tendsto.comp (ht.mul hs)) (cbrt_ne _)
  let H := 1 + ‖Geometry.instant a P Q‖ + ‖Complex.log P‖ + ‖Complex.log Q‖ +
    ‖scaleFactor a P Q‖
  have h₁ : ‖Geometry.instant a P Q‖ < H := by unfold H; linarith [norm_nonneg (Complex.log P), norm_nonneg (Complex.log Q),norm_nonneg (scaleFactor a P Q)]
  have h₂ : ‖Complex.log P‖ < H := by unfold H; linarith [norm_nonneg (Geometry.instant a P Q), norm_nonneg (Complex.log Q),norm_nonneg (scaleFactor a P Q)]
  have h₃ : ‖Complex.log Q‖ < H := by unfold H; linarith [norm_nonneg (Geometry.instant a P Q), norm_nonneg (Complex.log P),norm_nonneg (scaleFactor a P Q)]
  have h₄ : ‖scaleFactor a P Q‖ < H := by unfold H; linarith [norm_nonneg (Geometry.instant a P Q), norm_nonneg (Complex.log P),norm_nonneg (Complex.log Q)]
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [he,(ht.mul hs).eventually (Complex.isOpen_slitPlane.mem_nhds hv),
    hx.norm.eventually (ge_mem_nhds h₁),(ht.clog hu.1).norm.eventually (ge_mem_nhds h₂),
    (hs.clog hu.2.1).norm.eventually (ge_mem_nhds h₃),hc.norm.eventually (ge_mem_nhds h₄)]
    with y h h' h1 h2 h3 h4
  exact ⟨h,h',h1,h2,h3,h4⟩

lemma zones (ha : a.Valid) (hc : 0 < c) (B : ℝ) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ P ∈ Icc c B, ∀ Q ∈ Icc c B, ∀ p q : ℂ, ‖p-P‖ ≤ r → ‖q-Q‖ ≤ r → Zone a K p q := by
  let D := Complex.ofReal '' Icc c B
  have hD : IsCompact D := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨r,K,hr,hK,h⟩ := uniform_zone (hD.prod hD) (P := fun y H => Zone a H y.1 y.2)
    (fun _ _ _ hl hu => hu.strengthen hl) (by
      rintro ⟨_,_⟩ ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
      exact zone_local ha (hc.trans_le hp.1) (hc.trans_le hq.1))
  refine ⟨r,K,hr,hK,?_⟩
  intro P hP Q hQ p q hp hq
  exact h ((P:ℂ),(Q:ℂ)) ⟨⟨P,hP,rfl⟩,⟨Q,hQ,rfl⟩⟩ (p,q) (by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]; exact max_le hp hq)


lemma Zone.reg (hu : Zone a K (α z) (β' z)) (ha : AnalyticAt ℂ α z) (hb : AnalyticAt ℂ β' z) :
    AnalyticAt ℂ (fun w => scaleFactor a (α w) (β' w)) z := by
  have hn := Complex.slitPlane_ne_zero hu.valid.2.1
  have hr : AnalyticAt ℂ (fun w => Geometry.rel (α w) (β' w)) z := (ha.sub hb).div hb hn
  have ht : AnalyticAt ℂ (fun w => Geometry.duration (α w) (β' w)) z :=
    ((Geometry.ψ_analytic hu.valid.2.2.1).comp (f := fun w => Geometry.rel (α w) (β' w)) hr).div hb hn
  have hm : AnalyticAt ℂ (fun w => 2 * a.M * Geometry.duration (α w) (β' w)) z :=
    analyticAt_const.mul ht
  exact ((ha.sub hb).mul ((cbrt_analytic hu.valid.2.2.2).comp
    (f := fun w => 2 * a.M * Geometry.duration (α w) (β' w)) hm)).div
    ((cbrt_analytic hu.mul).comp (f := fun w => α w * β' w) (ha.mul hb)) (cbrt_ne _)

def intensity (a : Data) (η : ℝ) (X : Space) (i : Side) := ‖Cwave a η i X‖^2

lemma datum_match (a : Data) (η : ℝ) (X : Space) (x : ℝ) (i : Side) :
    datum a η X x i = (intensity a η (X+(x:Space)) i:ℂ) := by
  rw [datum_real,squares,intensity,initial,Complex.ofReal_pow]

lemma datum_move (hu : ∀ z, ‖z‖ ≤ r → ∀ i, ‖feed a η X z i‖ ≤ B ∧
    ‖feed a η X z i-feed a η X 0 i‖ ≤ B*‖z‖) (hz : ‖z‖ ≤ r) (i : Side) :
    ‖datum a η X z i - intensity a η X i‖ ≤ 2*B^2*‖z‖ := by
  have he : datum a η X 0 i = (intensity a η X i:ℂ) := by simpa using datum_match a η X 0 i
  have h₁ := hu z hz i
  have h₂ := hu (conj z) (by simpa) i
  have h₃ := (hu 0 (by simpa using (norm_nonneg z).trans hz) i).1
  have hb := (norm_nonneg _).trans h₃
  rw [Complex.norm_conj] at h₂
  rw [← he,datum,datum,map_zero,show ∀ a b c d : ℂ, a*b-c*d=(a-c)*d+a*(b-d) from by intros; ring]
  apply (norm_add_le ..).trans
  simp only [norm_mul,← map_sub,Complex.norm_conj]
  exact (add_le_add (mul_le_mul h₁.2 h₃ (norm_nonneg _) (by positivity))
    (mul_le_mul h₁.1 h₂.2 (norm_nonneg _) hb)).trans_eq (by ring)

end Branch
end DelayedHopf

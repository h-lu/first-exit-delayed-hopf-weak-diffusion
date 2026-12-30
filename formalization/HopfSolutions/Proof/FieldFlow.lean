module

public import HopfSolutions.Proof.BranchUniform

/-! The exact complex vector field on the entire branch, including common zeros. -/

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

scoped instance : Fintype Channel := ⟨{.direct,.reflected},by intro i; cases i <;> simp⟩

def pair (u : Quad) (i : Channel) (j : Side) := u i j * u i.other j

def F (a : Data) (χ : ℝ) (u : Quad) : Quad := fun i j =>
  i.coeff a.lam * u i j - i.coeff (beta χ)*u i j*(pair u i j + 2*pair u i j.other)

def G (a : Data) (χ : ℝ) (u : Quad) : Quad := fun i j =>
  -i.coeff (beta χ)*u i j*(2*i.coeff (third a χ)*pair u i j*pair u i j.other +
    i.other.coeff (third a χ)*(pair u i j.other)^2)

lemma time_D (ha : a.Valid) (t : ℂ) :
    HasDerivAt (productTime a) (-Complex.exp (2*a.M*t)) t := by
  have he := ((((hasDerivAt_id' t).const_mul (2*a.M:ℂ)).cexp).neg).div_const (2*a.M)
  have hm := Complex.ofReal_ne_zero.mpr ha.M_pos.ne'
  convert he using 1
  · rfl
  field_simp

lemma partner (a : Data) (W : Space → Factors) (X : Space) (t : ℂ) (j : Side) :
    pair (extended a W X t) .direct j =
      Complex.exp (2*a.M*t)*prodWave (W X) j (productTime a t) := by
  have he : a.lam + conj a.lam = 2*a.M := by simp [Data.lam]; ring
  simp only [pair,extended,Channel.other,Channel.coeff,id_eq,prodWave,Sector.time_conj,
    map_mul,← Complex.exp_conj,starRingEnd_self_apply]
  rw [mul_mul_mul_comm,← Complex.exp_add,← add_mul,he]

lemma direct_D (ha : a.Valid) (hW : ContinuedFamily a η χ A W)
    (ht : onBranch a η X t) (j : Side) :
    HasDerivAt (fun w => extended a W X w .direct j)
      (F a χ (extended a W X t) .direct j) t := by
  have h := hW X
  dsimp only at h ht
  split at h
  · simp only [F,extended,Channel.coeff,id_eq,h,mul_zero,zero_mul,sub_zero]
    exact hasDerivAt_const _ _
  rename_i hn
  have hd := ((h.1 j).2.2.2 _ (ht.resolve_left hn)).1.comp t (time_D ha t)
  have hu := ((hasDerivAt_id' t).const_mul a.lam).cexp.mul hd
  convert hu using 1
  · rfl
  rw [F,partner,partner]
  simp only [Channel.coeff,id_eq,extended,Function.comp_apply]
  ring

lemma extended_flip (a : Data) (W : Space → Factors) (X : Space) (t : ℂ) (i : Channel) (j : Side) :
    extended a W X (conj t) i.other j = conj (extended a W X t i j) := by
  cases i <;> simp [Channel.other,extended,Channel.coeff]

lemma on_flip (ht : onBranch a η X t) : onBranch a η X (conj t) := by
  unfold onBranch at *
  rw [Sector.time_conj]
  exact ht.imp_right Slit.mem_conj

lemma extended_D (ha : a.Valid) (hW : ContinuedFamily a η χ A W)
    (ht : onBranch a η X t) (i : Channel) (j : Side) :
    HasDerivAt (fun w => extended a W X w i j)
      (F a χ (extended a W X t) i j) t := by
  cases i
  · exact direct_D ha hW ht j
  have hd := (direct_D ha hW (on_flip ht) j).conj_conj
  simpa only [Function.comp_def,starRingEnd_apply,star_star,F,pair,Channel.coeff,Channel.other,id_eq,extended,
    star_mul',star_sub,star_add,star_ofNat] using hd

end Field
end DelayedHopf

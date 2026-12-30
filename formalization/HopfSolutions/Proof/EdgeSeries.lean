module

public import HopfSolutions.Proof.AtlasAssemble

/-! Exact spatial Taylor coefficients of the Fourier series at the entrance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Edge

open Passage Taylor Tracks Growth Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {u : Trajectory} {U : DiskFlow.Pair} {F : Trace} {m d : ℕ} {n : ℤ}
variable {f g : ℤ → ℂ}

def four (f : ℤ → ℂ) (X : Space) (d : ℕ) (l : ℤ) :=
  f l * charTaylor X l d

lemma series (h : StripBound R B f) (hr : 0 < R) (X : Space) (d : ℕ) :
    Summable (four f X d) ∧ ‖∑' l, four f X d l‖*R^d ≤ B := by
  have hh : ∀ l, ‖four f X d l‖ * R^d ≤ Real.exp (R*|(l:ℝ)|)*‖f l‖ := by
    intro l
    rw [four,norm_mul,mul_assoc,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Section.character_bound _ _ _ hr.le) (norm_nonneg _)
  have hs : Summable (fun l => ‖four f X d l‖*R^d) :=
    h.1.of_nonneg_of_le (fun l => by positivity) hh
  have ht : Summable (four f X d) :=
    (summable_mul_right_iff (by positivity : R^d ≠ 0)).mp hs |>.of_norm
  refine ⟨ht,(mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm ht.norm) (by positivity)).trans ?_⟩
  rw [← tsum_mul_right]
  exact (hs.tsum_le_tsum hh h.1).trans h.2

lemma pbound {P : ℕ → ℂ} (hr : 0 < R) (hv : 0 ≤ r) (hl : r ≤ R/2)
    (h : ∀ d ≤ m, ‖P d‖*R^d ≤ B) : pnorm m r P ≤ 2*B := by
  have hb := (show 0 ≤ ‖P 0‖*R^0 from by positivity).trans (h 0 (Nat.zero_le m))
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one
  have hm := hs.summable.sum_le_tsum (Finset.range (m+1)) (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hm
  unfold pnorm
  apply le_trans _ (show (∑ d ∈ Finset.range (m+1), B*(1/2:ℝ)^d) ≤ 2*B by
    rw [← Finset.mul_sum]; linarith only [mul_le_mul_of_nonneg_left hm hb])
  apply Finset.sum_le_sum
  intro d hd
  apply le_trans _ (mul_le_mul_of_nonneg_right (h d
    (Nat.le_of_lt_succ (Finset.mem_range.mp hd))) (by positivity))
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv (by linarith) _) (norm_nonneg _)

def modes (f : ℤ → ℂ) (X : Space) (d : ℕ) (l : ℤ) :=
  (Complex.I*l)^d * (f l * fourier l X)

lemma modes_sum (h : StripBound R B f) (hr : 0 < R) (X : Space) (d : ℕ) :
    Summable (modes f X d) := by
  apply ((series h hr X d).1.mul_left (d.factorial:ℂ)).congr
  intro l
  unfold four charTaylor modes
  have hn : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp

lemma recover {G : Profile} (h : StripBound R B (fourierCoeff G)) (hr : 0 < R) (X : Space) :
    ∀ d, coef (fun x : ℝ => G (X+(x:Space))) d = ∑' l, four (fourierCoeff G) X d l := by
  let f := fourierCoeff G
  have hs := modes_sum h hr X
  have he (d : ℕ) : iteratedDeriv d (fun x : ℝ => G (X+(x:Space))) =
      fun x : ℝ => synth (modes f X d) x := by
    induction d with
    | zero =>
      rw [iteratedDeriv_zero]
      funext x
      have hb : Summable f :=
        ((modes_sum h hr X 0).norm).of_norm_bounded (by
          intro l; simp [f,modes])
      have hm := synth_point hb (X+(x:Space))
      have hg : G = synth f := synth_recover rfl hb
      change G _ = _
      rw [hg,← hm.tsum_eq,← (synth_point (hs 0) (x:Space)).tsum_eq]
      exact tsum_congr fun l => by simp only [f,modes,pow_zero,one_mul,Band.wave_add,mul_assoc]
    | succ d ih =>
      have he : grad (modes f X d) = modes f X (d+1) := by
        funext l; simp [modes,grad,pow_succ']; ring
      rw [iteratedDeriv_succ,ih]
      funext x
      rw [← he]
      exact (synth_derive (hs d) (by rw [he]; exact hs _) x).deriv
  intro d
  rw [coef,he]
  dsimp only
  rw [← (synth_point (hs d) ((0:ℝ):Space)).tsum_eq,← tsum_div_const]
  exact tsum_congr fun l => by simp [modes,four,charTaylor]; ring


lemma mirror {g : ℝ → ℂ} (d : ℕ) :
    coef (fun x => conj (g x)) d = conj (coef g d) := by
  have he : iteratedDeriv d (fun x => conj (g x)) = fun x => conj (iteratedDeriv d g x) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
      funext x
      by_cases hx : DifferentiableAt ℝ (iteratedDeriv d g) x
      · exact hx.hasDerivAt.star.deriv
      have hn : ¬DifferentiableAt ℝ (fun y => conj (iteratedDeriv d g y)) x := by
        intro hv
        apply hx
        have hu := hv.star
        simpa only [starRingEnd_apply,star_star] using hu
      rw [deriv_zero_of_not_differentiableAt hn,deriv_zero_of_not_differentiableAt hx,map_zero]
  simp only [coef,he,map_div₀,map_natCast]

lemma finite_band (a : Data) (η : ℝ) (F : Trace) (t : ℂ) (n : ℤ) (z : ℂ) (X : Space) (d : ℕ) :
    HasSum (four (fun j => band a η F t n j / z) X d) (bandTaylor a η F t X n d / z) := by
  have h : ∀ l ∉ offsets a η, four (fun j => band a η F t n j / z) X d l = 0 := by
    intro l hl
    simp only [four,band,ite_eq_right hl,zero_div,zero_mul]
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) h using 1
  rw [bandTaylor,Finset.sum_div]
  exact Finset.sum_congr rfl fun l hl => by rw [four,band,ite_eq_left hl]; ring

lemma carrier_error {G : Profile} (h : StripBound R B (fun l =>
    band a η F t n l / z - fourierCoeff G l)) (hr : 0 < R) (X : Space) (d : ℕ) :
    ‖bandTaylor a η F t X n d / z - coef (fun x : ℝ => G (X+(x:Space))) d‖*R^d ≤ B := by
  have hs : ∃ C, StripBound R C (fourierCoeff G) := by
    refine ⟨_,?_,le_rfl⟩
    apply h.1.congr_cofinite
    filter_upwards [(offsets a η).eventually_cofinite_notMem] with l hl
    simp [band,hl]
  obtain ⟨C,hC⟩ := hs
  rw [recover hC hr X]
  apply le_trans _ (series h hr X d).2
  have hb := (finite_band a η F t n z X d).sub (series hC hr X d).1.hasSum
  have he := hb.congr_fun (g := four (fun l => band a η F t n l / z - fourierCoeff G l) X d)
    (fun l => by simp only [four,sub_mul])
  exact le_of_eq (by rw [he.tsum_eq])

lemma zero_error (ha : a.Valid)
    (h : StripBound R B (fun l => band a η F t 0 l / z + Initial.low a l))
    (hr : 0 < R) (X : Space) (d : ℕ) :
    ‖bandTaylor a η F t X 0 d / z + sourceTaylor a X d / a.Λ‖*R^d ≤ B := by
  apply le_trans _ (series h hr X d).2
  have hb := (finite_band a η F t 0 z X d).add ((source_taylor ha X d).hasSum.div_const a.Λ)
  have he := hb.congr_fun (g := four (fun l => band a η F t 0 l / z + Initial.low a l) X d)
    (fun l => by simp only [four,Initial.low]; ring)
  exact le_of_eq (by rw [he.tsum_eq]; rfl)

end Edge
end DelayedHopf

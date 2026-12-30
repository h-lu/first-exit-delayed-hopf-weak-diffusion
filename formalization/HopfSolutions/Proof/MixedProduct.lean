module

public import HopfSolutions.Proof.HalfRoot

/-! Explicit products and their logarithmic derivatives in the unequal positive case. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic

def dir : Side → ℂ
  | .plus => 1
  | .minus => -1

def mass (b : ℝ) (i : Side) (z : ℂ) :=
  Complex.exp (dir i * z) / (8 * b * Complex.sinh z ^ 3)

def logarithm (b T : ℝ) (i : Side) (v : ℂ) :=
  dir i * half b T v - (Real.log (8*b) : ℂ) - 3 * Complex.log (Complex.sinh (half b T v))

variable {b T P Q : ℝ} {v : ℂ}

lemma exp_logarithm (hb : 0 < b) (i : Side) (hv : v ∈ slit T) :
    Complex.exp (logarithm b T i v) = mass b i (half b T v) := by
  rw [logarithm,Complex.exp_sub,Complex.exp_sub,← Complex.ofReal_exp,
    Real.exp_log (by positivity),show (3:ℂ) = ((3:ℕ):ℂ) by norm_num,Complex.exp_nat_mul,
    Complex.exp_log (Complex.slitPlane_ne_zero (sinh_mem hb hv)),mass,div_div]
  push_cast
  rfl

lemma log_conj (hb : 0 < b) (i : Side) (hv : v ∈ slit T) :
    logarithm b T i (conj v) = conj (logarithm b T i v) := by
  have he : conj (dir i) = dir i := by cases i <;> simp [dir]
  rw [logarithm,logarithm,half_conj hb hv,Complex.sinh_conj,
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (sinh_mem hb hv)),
    map_sub,map_sub,map_mul,map_mul,he,map_ofNat,Complex.conj_ofReal]

lemma log_deriv (hb : 0 < b) (i : Side) (hv : v ∈ slit T) :
    HasDerivAt (logarithm b T i)
      (2 * (mass b i (half b T v) + 2 * mass b i.other (half b T v))) v := by
  have hd := half_deriv hb hv
  have hs := Complex.slitPlane_ne_zero (sinh_mem hb hv)
  have hc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  convert (((hd.const_mul (dir i)).sub_const (Real.log (8*b):ℂ)).sub
    ((hd.csinh.clog (sinh_mem hb hv)).const_mul 3)) using 1
  · rfl
  cases i <;>
    simp only [mass,dir,Side.other,one_mul,neg_one_mul,← Complex.cosh_add_sinh,Complex.cosh_neg,Complex.sinh_neg] <;> field_simp <;> ring

lemma mass_sum (hb : 0 < b) {z : ℂ} (hs : Complex.sinh z ≠ 0) :
    (mass b .plus z + mass b .minus z) * (4*b*Complex.sinh z^3) = Complex.cosh z := by
  have hc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [mass,dir,one_mul,neg_one_mul,← Complex.cosh_add_sinh,Complex.cosh_neg,Complex.sinh_neg]
  field_simp
  ring

lemma mass_limit (hb : 0 < b) (T : ℝ) :
    Tendsto (fun x : ℝ => ‖mass b .plus (half b T x) + mass b .minus (half b T x)‖)
      (𝓝[<] T) atTop := by
  have hl := half_limit hb T
  apply Slit.tip (f := fun x => mass b .plus (half b T x) + mass b .minus (half b T x))
    (g := fun x => 4*b*Complex.sinh (half b T x)^3) (c := 1) one_ne_zero
  · simpa [Function.comp_def] using
      (((Complex.continuous_sinh.tendsto 0).comp hl).pow 3).const_mul (4*(b:ℂ))
  have ht := (Complex.continuous_cosh.tendsto 0).comp hl
  rw [Complex.cosh_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (mass_sum hb (Complex.slitPlane_ne_zero (sinh_mem hb (Slit.mem_left hx)))).symm

lemma mass_init (hq : 0 < Q) (h : Q < P) (ht : T = blowup P Q) :
    mass (scale P Q) .plus (half (scale P Q) T 0) = P ∧
    mass (scale P Q) .minus (half (scale P Q) T 0) = Q := by
  have hd := sub_pos.mpr h
  have hj := J_pos hq h
  have he : 8 * scale P Q * Real.sinh (start P Q)^3 = 1 / J P Q := by
    rw [scale,start_sinh hq h]
    field_simp
    norm_num
  rw [half_start hq h ht]
  simp only [mass,dir,one_mul,neg_one_mul,← Complex.ofReal_neg,← Complex.ofReal_exp,
    ← Complex.ofReal_sinh,start_exp hq h,start_neg hq h]
  norm_cast
  rw [he]
  constructor <;> field_simp

open Carrier

def mixedPair {u : State} (hq : 0 < Q) (h : Q < P) (hp : ‖u .plus‖ ^ 2 = P)
    (hm : ‖u .minus‖ ^ 2 = Q) (ht : T = blowup P Q) : Slit.LogPair u T where
  pos := ht.symm ▸ Clock.positive (hq.trans h).le hq.le (add_pos (hq.trans h) hq)
  weight _ := 1
  ell := logarithm (scale P Q) T
  prod i v := mass (scale P Q) i (half (scale P Q) T v)
  exp_eq i _ hv := by rw [one_mul,exp_logarithm (scale_pos hq h) i hv]
  init i := by
    rw [← Complex.ofReal_pow]
    cases i
    · rw [hp]; exact (mass_init hq h ht).1
    · rw [hm]; exact (mass_init hq h ht).2
  reflect i _ hv := log_conj (scale_pos hq h) i hv
  deriv i _ hv := log_deriv (scale_pos hq h) i hv
  blows := mass_limit (scale_pos hq h) T

end Hyperbolic
end DelayedHopf

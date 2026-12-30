module

public import HopfSolutions.Proof.TrackVariation
public import HopfSolutions.Proof.TrackCut
public import HopfSolutions.Proof.TrackDerivative

/-! Separating the diagonal heat multiplier in the two rows of (4.4). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}

structure Coeff where
  m : ℕ
  heat : Channel → ℤ → ℂ
  value : Channel → ℤ → ℂ
  time : Channel → ℤ → ℂ
  first : Channel → ℤ → ℕ → ℂ
  second : Channel → ℤ → ℕ → ℂ
  cub : Channel → ℤ → ℂ
  feed : Channel → ℕ → ℂ

namespace Coeff

def diag (b : Coeff) (z : ℂ) (i : Channel) (n : ℤ) :=
  b.value i n + b.time i n * z

def mix (b : Coeff) (z : ℂ) (u r : Jet) : Jet :=
  fun i n d => b.diag z i n * u i n d + b.first i n d * u i n (d+1) +
    b.second i n d * u i n (d+2) + b.cub i n * r i n d

def load (b : Coeff) (z : ℂ) (u : Jet) : Jet :=
  truncate b.m fun i n d => b.mix z u (cubic u) i n d +
    if n = 0 then b.feed i d else 0

def variation (b : Coeff) (z : ℂ) (u w : Jet) : Jet :=
  truncate b.m fun i n d => b.mix z w (tangent u w) i n d

def timePart (b : Coeff) (u : Jet) : Jet :=
  truncate b.m fun i n d => b.time i n * u i n d

def plain (b : Coeff) (G : ℂ → Jet) : Problem := ⟨b.heat,G,b.load⟩

def clipped (b : Coeff) (G : ℂ → Jet) (M : ℝ) : Problem :=
  ⟨b.heat,G,fun z u => b.load z (cut M u)⟩

def varied (b : Coeff) (G U : ℂ → Jet) : Problem :=
  ⟨b.heat,G,fun z w => b.variation z (U z) w + Complex.I • b.timePart (U z)⟩

def lin (b : Coeff) (G U : ℂ → Jet) : Problem :=
  ⟨b.heat,G,fun z w => b.variation z (U z) w⟩

end Coeff

def diffusion (a : Data) (η : ℝ) (i : Channel) :=
  i.coeff (a.D * a.Λ) * (η:ℂ)^3

def params (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) : Coeff where
  m := m
  heat := fun i n => 1 + diffusion a η i * ((n:ℂ) * N a η)^2
  value := fun i n => 1 + velocity a i n / η * ((s₀ a η:ℂ) - i.coeff Complex.I)
  time := fun i n => velocity a i n * (η:ℂ)^2
  first := fun i n d => diffusion a η i * (2 * Complex.I * ((n:ℂ) * N a η) * (d+1))
  second := fun i n d => velocity a i n * diffusion a η i * (d+1) * ((d:ℂ)+1+1)
  cub := fun i n => -(velocity a i n / η * i.coeff (beta χ))
  feed := fun i d => velocity a i 0 * η * i.coeff (sourceTaylor a X d)

lemma plain_exact (he : 0 < η) (hd : d ≤ m) (χ : ℝ) (X : Space) (G : ℂ → Jet)
    (z : ℂ) (u : Jet) (i n) :
    ((params a η χ X m).plain G).rhsTotal z u i n d =
      velocity a i n / η * fastRhs a η χ X (s₀ a η + (η:ℂ)^3*z) u i n d := by
  have h : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  simp only [Problem.rhsTotal,Coeff.plain,Coeff.load,truncate,Coeff.mix,Coeff.diag,
    params,diffusion,fastRhs,eps,Complex.ofReal_pow,ite_eq_left hd]
  by_cases hn : n = 0
  · subst n
    simp only [Int.cast_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,ite_true]
    field_simp; ring
  simp only [velocity,ite_eq_right hn]
  field_simp; ring

lemma heat_re (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (i n) :
    ((params a η χ X m).heat i n).re =
    1 + a.D*a.p*η^3*(N a η:ℝ)^2*(n:ℝ)^2 := by
  have he : (((n:ℤ):ℂ)*N a η)^2 = (((n:ℝ)*N a η)^2:ℝ) := by push_cast; rfl
  simp only [params,diffusion,he,← Complex.ofReal_pow]
  cases i <;> simp only [Channel.coeff,id_eq,Data.Λ,Complex.add_re,Complex.one_re,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_re,Complex.sub_re,
    Complex.I_re,mul_zero,sub_zero,zero_mul] <;> ring

end Tracks
end DelayedHopf

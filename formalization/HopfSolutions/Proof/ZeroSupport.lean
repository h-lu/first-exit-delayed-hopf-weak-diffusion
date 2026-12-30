module

public import HopfSolutions.Proof.ZeroComparison

/-! Support along a zero-mode characteristic with an arbitrary scalar part extracted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

namespace Estimates
variable (h : Scene a b η χ χ₀ ρ κ C K L H F)

def measure (_h : Scene a b η χ χ₀ ρ κ C K L H F) (t : ℂ) :=
  pnorm (bigDegree b η) (F.rad b η t.re)

def size (p : Patch) (i : Channel) (t : ℂ) := measure h t (Z h p i t)

def error (i : Channel) (t : ℂ) := measure h t (gap h i t)

def rest (p : Patch) (i : Channel) (t v : ℂ) :=
  diag h p i t - v • Z h p i t

def loading (p : Patch) (i : Channel) (t v : ℂ) :=
  velocity a i 0 • (rest h p i t v + couple h p i t) + forcing h p i t

abbrev Path (i : Channel) (z : ℂ) (I : Set ℝ) :=
  Route a b η χ χ₀ h.B h.X F h.G h.U h.V h.endX z (velocity a i 0) I

lemma shifted_evolution (g : Path h i z I) (hs : s ∈ I)
    (hp : Atlas.Region a F ρ (along z (velocity a i 0) s) p)
    (v : ℂ) (hd : d ≤ bigDegree b η) :
    let c := velocity a i 0
    let t := along z c s
    HasDerivWithinAt (fun y => Z h p i (along z c y) d)
      ((fast a η i c + c*v) * Z h p i t d +
        (second a η i c (project (bigDegree b η) (Z h p i t)) d + loading h p i t v d)) I s := by
  convert evolves h g hs hp hd using 1
  simp only [loading,rest,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf

lemma support (g : Path h i z I) (hs : s ∈ I)
    (hp : Atlas.Region a F ρ (along z (velocity a i 0) s) p) (v : ℂ) :
    let c := velocity a i 0
    let t := along z c s
    Support (fun y => size h p i (along z c y)) I s
      ((c*v).re * size h p i t + measure h t (loading h p i t v)) := by
  have hv := velocity_slope h.valid i 0
  have hw := rad_lower F h.hr.Rpos h.ep h.hr.spare (g.right hs)
  have ht := second_loss h.hr h.level.Hge h.room hw
    ((hv.bound h.valid).trans (by norm_num : (2:ℝ) ≤ 3)) i
  simpa only [size,measure,hv.re,Complex.add_re,fast_re,zero_add] using
    Radial.low (U := fun y => Z h p i (along z (velocity a i 0) y))
      (c := fast a η i (velocity a i 0) + velocity a i 0*v) h.hr hs
      (fun _ hy => g.right hy) ht (fun _ hd => shifted_evolution h g hs hp v hd)
end Estimates

end ZeroMode
end DelayedHopf

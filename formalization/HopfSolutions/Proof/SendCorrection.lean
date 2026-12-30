module

public import HopfSolutions.Proof.SendTriple

/-! Exact equation for the corrected outgoing amplitude, including the boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

def slowMode (a : Data) (Y : Inner) (z : ℂ) := Y.H z 0 - Y.input a .direct
def bias (a : Data) (Y : Inner) := (2*Y.input a .direct + Y.input a .reflected)/3
def gauge (z : ℂ) := Complex.exp z * z^(2/3:ℂ)
def corrected (a : Data) (Y : Inner) (z : ℂ) :=
  gauge z * (slowMode a Y z + bias a Y/z)

def gapH (Y : Inner) (z : ℂ) :=
  tripleMode (Y.A z) (Y.C z) (Y.H z) 0 - Y.H z 0/(3*z)
def gapK (a : Data) (Y : Inner) (z : ℂ) :=
  tripleMode (Y.A z) (Y.A z) (Y.K z) 0 - Y.input a .reflected/(3*z)
def rest0 (a : Data) (Y : Inner) (z : ℂ) :=
  2*gapH Y z + gapK a Y z + bias a Y/(3*z^2)

lemma gauge_D (hz : 0 < z.re) :
    HasDerivAt gauge (gauge z*(1+2/(3*z))) z := by
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have hd := (Complex.hasDerivAt_exp z).mul
    ((hasDerivAt_id' z).cpow_const (c := 2/3) hs)
  unfold gauge
  convert hd using 1
  rw [Complex.cpow_sub _ _ (right_ne hz),Complex.cpow_one]
  ring

lemma correct_id (a : Data) (Y : Inner) (z : ℂ) :
    gauge z * (1+2/(3*z)) * (slowMode a Y z + bias a Y/z) +
      gauge z * (rhs a Y z false .direct 0 + (0*z-bias a Y*1)/z^2) =
      -(gauge z * rest0 a Y z) := by
  have he := (rhs_direct a Y z 0).2
  simp only [symbol,Int.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,one_mul,
    ite_true,mul_one] at he
  rw [← neg_neg (rhs ..),he]
  unfold slowMode rest0 gapH gapK bias
  ring

lemma Settles.corrected_D [l.NeBot] (h : Settles a b ω l Y)
    (cfg : Configuration d₀ b B) (hz : z ∈ half b) :
    HasDerivWithinAt (corrected a Y) (-(gauge z * rest0 a Y z)) (half b) z := by
  have hr := (zero_lt_one.trans cfg.fit.room).trans_le hz
  have hd := (h.mode_D cfg.fit cfg.pos hz false .direct 0).sub_const (Y.input a .direct)
  have hu := (hasDerivAt_const z (bias a Y)).div (hasDerivAt_id' z) (right_ne hr)
  rw [← correct_id]
  exact (gauge_D hr).hasDerivWithinAt.mul (hd.add hu.hasDerivWithinAt)

end Emission
end DelayedHopf

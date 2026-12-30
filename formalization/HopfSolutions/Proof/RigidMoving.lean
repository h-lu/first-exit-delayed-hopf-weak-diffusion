module

public import HopfSolutions.Proof.RigidTheta
public import HopfSolutions.Proof.TransferWide

/-! Isolating the spatially constant oscillations in the exact interference formula. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rigidity

open Theta
open Complex (I)

variable {a : Data} {τ b z c w : ℂ} {x y p ξ α : ℝ}
variable {f g P Q C T : ℂ → ℂ} {N : ℕ → ℤ} {Z : ℕ → ℂ} {D : ℕ → ℝ}

def rotation (a : Data) (η : ℝ) := Complex.exp (Packet.ph a η (DelayedHopf.N a η) * I)

def oscillation (a : Data) (η χ : ℝ) :=
  Complex.exp (-I * χ * Real.log η) * rotation a η ^ 2

def gain (a : Data) (c : ℂ) := arc a.p * Real.exp (π*a.p) * c * ell₂ a.p

lemma osc_norm (a : Data) (η χ : ℝ) : ‖oscillation a η χ‖ = 1 := by
  rw [oscillation,rotation,norm_mul,norm_pow,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp]
  simp [Complex.mul_re]

lemma polar_product {η χ : ℝ} (ha : a.Valid) (hη : 0 < η) (y : ℝ) :
    interference a η χ y = ell₁ a.p + gain a (oscillation a η χ) *
      (factor a χ (tx a η y) (Packet.series a η y) *
       factor a χ (tx a η y) (Packet.series a η (-y))) := by
  simp only [interference,polar,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    Packet.reflected,Packet.plus ha hη,Complex.ofReal_neg,factor,gain,oscillation,rotation]
  ring

variable {e r : ℕ → ℝ} {u v : ℕ → ℂ}

lemma factor_limit (a : Data) (he : Tendsto e atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 z)) (hz : z ≠ 0) :
    Tendsto (fun k => factor a (e k) (r k) (u k)) atTop (𝓝 (factor a 0 x z)) := by
  have hh := norm_ne_zero_iff.mpr hz
  have ha := ((((he.const_add a.p).mul_const a.M).mul hr).ofReal.const_mul (-I)).cexp
  exact (ha.mul (hu.div hu.norm.ofReal (Complex.ofReal_ne_zero.mpr hh))).mul
    (((he.ofReal.const_mul (-I)).mul (hu.norm.log hh).ofReal).cexp)

lemma time_limit (ha : a.Valid) (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w))
    (hs : 0 < ‖z‖^2 + ‖w‖^2) :
    Tendsto (fun k => time a (u k) (v k)) atTop (𝓝 (time a z w)) := by
  have ht := Clock.continuous_blowup (x := (z,w))
    (continuous_fst.norm.pow 2) (continuous_snd.norm.pow 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hs
  have hh := Clock.positive (sq_nonneg _) (sq_nonneg _) hs
  exact (((ht.tendsto.comp (hu.prodMk_nhds hv)).const_mul (2*a.M)).log
    (mul_pos (mul_pos zero_lt_two ha.M_pos) hh).ne').div_const _


structure Limits (a : Data) (e r : ℕ → ℝ) (ξ α : ℝ) (c : ℂ) : Prop where
  eta : Tendsto e atTop (𝓝[>] 0)
  phase : Tendsto r atTop (𝓝 0)
  shift : Tendsto (fun j => Packet.shift a (e j)) atTop (𝓝 ξ)
  angle : Tendsto (fun j => Packet.angle a (e j)) atTop (𝓝 α)
  osc : Tendsto (fun j => oscillation a (e j) (r j)) atTop (𝓝 c)

lemma limits (a : Data) (he : Tendsto e atTop (𝓝[>] 0)) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ξ α : ℝ) (c : ℂ), StrictMono φ ∧ Limits a (e ∘ φ) (r ∘ φ) ξ α c := by
  obtain ⟨S,hS,hb⟩ := Packet.bounded a
  have hs := hS.prod (isCompact_sphere (0:ℂ) 1)
  obtain ⟨⟨⟨ξ,α⟩,c⟩,_,φ,hφ,ht⟩ := hs.tendsto_subseq
    (x := fun j => ((Packet.shift a (e j),Packet.angle a (e j)),oscillation a (e j) (r j)))
    (fun j => ⟨hb _,by simp [osc_norm]⟩)
  exact ⟨φ,ξ,α,c,hφ,he.comp hφ.tendsto_atTop,hr.comp hφ.tendsto_atTop,
    ht.fst_nhds.fst_nhds,ht.fst_nhds.snd_nhds,ht.snd_nhds⟩

namespace Limits
variable (h : Limits a e r ξ α c)
include h

lemma plus (ha : a.Valid) (x : ℝ) :
    Tendsto (fun k => ‖Cwave a (e k) .plus x‖) atTop (𝓝 ‖Packet.wave a ξ α x‖) := by
  refine (Packet.converge ha h.eta h.shift h.angle
    (tendsto_const_nhds (x := (x:ℂ)))).norm.congr' ?_
  filter_upwards [h.eta.eventually self_mem_nhdsWithin] with k hk using (Packet.norm_plus ha hk x).symm

lemma minus (ha : a.Valid) (x : ℝ) :
    Tendsto (fun k => ‖Cwave a (e k) .minus x‖) atTop (𝓝 ‖Packet.wave a ξ α (-x)‖) := by
  refine (Packet.converge ha h.eta h.shift h.angle
    (tendsto_const_nhds (x := -(x:ℂ)))).norm.congr' ?_
  filter_upwards [h.eta.eventually self_mem_nhdsWithin] with k hk using (Packet.norm_minus ha hk x).symm

lemma limit (ha : a.Valid) (hz : 0 < ‖Packet.wave a ξ α x‖^2)
    (hw : 0 < ‖Packet.wave a ξ α (-x)‖^2) :
    Tendsto (fun k => interference a (e k) (r k) x) atTop
      (𝓝 (ell₁ a.p + gain a c * duo a (Packet.wave a ξ α x) (Packet.wave a ξ α (-x)))) := by
  have hu := Packet.converge ha h.eta h.shift h.angle (tendsto_const_nhds (x := (x:ℂ)))
  have hv := Packet.converge ha h.eta h.shift h.angle (tendsto_const_nhds (x := -(x:ℂ)))
  have ht : Tendsto (fun k => tx a (e k) x) atTop
      (𝓝 (time a (Packet.wave a ξ α x) (Packet.wave a ξ α (-x)))) := by
    refine (time_limit ha hu hv (add_pos hz hw)).congr' ?_
    have hh := (((h.plus ha x).pow 2).add ((h.minus ha x).pow 2)).eventually_ne (add_pos hz hw).ne'
    filter_upwards [h.eta.eventually self_mem_nhdsWithin,hh] with k hk hh'
    rw [Slit.tx_def hh',Packet.norm_plus ha hk,Packet.norm_minus ha hk]
    rfl
  have h₁ := factor_limit a h.phase ht hu (by intro h0; simp [h0] at hz)
  have h₂ := factor_limit a h.phase ht hv (by intro h0; simp [h0] at hw)
  have hg := (h.osc.const_mul (arc a.p * Real.exp (π*a.p))).mul_const (ell₂ a.p)
  refine ((hg.mul (h₁.mul h₂)).const_add (ell₁ a.p)).congr' ?_
  filter_upwards [h.eta.eventually self_mem_nhdsWithin] with k hk using (polar_product ha hk x).symm

end Limits

end Rigidity
end DelayedHopf

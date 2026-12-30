module

public import HopfSolutions.Proof.SpectralDefect

/-! Specialization of the defect and size estimates to the actual nonlinear section. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
variable {w₀ Y K : ℝ} {u₀ : Trajectory} {A₀ : Waves} {P : DiskFlow.Pair}

lemma point (q : Section.Record a η χ x Y w₀ R K u₀ A₀ F P) (hz : z ∈ strip x Y w₀)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 R) (hk : 0 < K) (X : Space) :
    AtPoint a η r K (K*Initial.mass R) X F z := by
  have hh := hr.1
  have hp := hr.1.trans_le hr.2
  have hm := Initial.mass_pos hp
  have hu := mul_le_of_le_one_left hk.le
    (show Real.sqrt η ≤ 1 by simpa using Real.sqrt_le_sqrt he.2)
  refine ⟨⟨hk.le,fun j => (q.size z hz j).trans
    (mul_le_mul hu (E_mono hr.2 ..) (E_pos ..).le hk.le)⟩,(mul_pos hk hm).le,?_⟩
  intro n d
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (half_pos hh).le (div_le_div_of_nonneg_right hr.2
      (show (0:ℝ) ≤ 2 by norm_num)) d) (by positivity)).trans
    ((q.band_bound hp hk hz X n d).trans (mul_le_mul_of_nonneg_right hu hm.le))

lemma entry_est (q : Section.Record a η χ x Y w₀ R K u₀ A₀ F P) (hz : z ∈ strip x Y w₀)
    (he : 0 < η) (hr : 0 < R) (hk : 0 < K) (hn : 0 < N a η)
    (hs : s ∈ Icc 0 (R/4)) (X : Space) (m : ℕ) :
    JetBound m s (4*(Real.sqrt η*K*momentSum R)) (entry a η X m F z) := by
  apply halve_radius (J := entry a η X m F z) hs.1 (s := R/2) (by linarith [hs.2]) (short_trunc m _)
  have h (v : ℂ) (hv : v ∈ strip x Y w₀) : Envelope a η R (Real.sqrt η*K) (F v) :=
    ⟨by positivity,q.size v hv⟩
  intro i d hd
  have hs' : R/2 ∈ Icc 0 (R/2) := ⟨(half_pos hr).le,le_rfl⟩
  cases i with
  | direct =>
    rw [entry_direct hd]
    exact (h z hz).lift hn hr hs' X d
  | reflected =>
    rw [entry_other hd,mirror_lift]
    exact mirror_est ((h _ (Section.strip_conj hz)).lift hn hr hs' X d)

lemma section_error (q : Section.Record a η χ x Y w₀ R K u₀ A₀ F P)
    (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 (min R a.σ)) (hk : 0 < K) (hχ : |χ| ≤ χ₀)
    (hc : Candidate a η χ X m x y D L F U V) (hy : a.p*(y-x) ≤ Y) (hz : z ∈ wall a x y)
    (hs : s ∈ Icc 0 (r/32)) :
    JetBound m s (8/η * initialError a η χ₀ K (K*Initial.mass R) r m)
      (defect a (params a η χ X m) U V z) := by
  have ht := Section.wall_strip q.extension.1 hy hz
  have h₁ : r ∈ Ioc 0 R := ⟨hr.1,(le_min_iff.mp hr.2).1⟩
  exact defect_wall ha hn hh he ⟨hr.1,(le_min_iff.mp hr.2).2⟩ hχ
    (point q ht he h₁ hk X) (point q (Section.strip_conj ht) he h₁ hk X) hc hz hs

end Spectral
end DelayedHopf

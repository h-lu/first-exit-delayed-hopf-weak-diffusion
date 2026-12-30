module

public import HopfSolutions.Proof.BandCauchy
public import HopfSolutions.Proof.ModLinear
public import HopfSolutions.Proof.ArcComponents

/-! A real reflected Fourier polynomial with zero extension and unaliased products. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

abbrev State (S : Finset ℤ) (m : ℕ) := ↥S → Fin (m+1) → ℂ

def read (q : State S m) (n : ℤ) (d : ℕ) :=
  if hn : n ∈ S then if hd : d ≤ m then q ⟨n,hn⟩ ⟨d,by omega⟩ else 0 else 0

def lift (q : State S m) : Jet
  | .direct,n,d => read q n d
  | .reflected,n,d => conj (read q (-n) d)

def sample (S : Finset ℤ) (m : ℕ) (P : Jet) : State S m := fun n d => P .direct n d

def Symmetric (S : Finset ℤ) := ∀ n, -n ∈ S ↔ n ∈ S

def Kept (S : Finset ℤ) (m : ℕ) (P : Jet) := Short m P ∧ ∀ i n, n ∉ S → P i n = 0

lemma read_in (q : State S m) (hn : n ∈ S) (hd : d ≤ m) :
    read q n d = q ⟨n,hn⟩ ⟨d,by omega⟩ := by simp [read,hn,hd]

lemma rev_lift (q : State S m) : rev (lift q) = lift q := by
  funext i n d
  cases i <;> simp [rev,Channel.other,lift]

lemma lift_kept (hs : Symmetric S) (q : State S m) : Kept S m (lift q) := by
  constructor
  · intro i n d hd
    cases i <;> simp [lift,read,not_le.mpr hd]
  · intro i n hn
    funext d
    cases i <;> simp [lift,read,hs n,hn]

lemma initial (hs : Symmetric S) (hp : rev P = P) (hn : n ∈ S) (hd : d ≤ m) (i) :
    lift (sample S m P) i n d = P i n d := by
  cases i with
  | direct => exact read_in _ hn hd
  | reflected =>
    rw [lift,read_in _ ((hs n).mpr hn) hd]
    exact congrFun (congrFun (congrFun hp .reflected) n) d

lemma finite_conv {f g : ℤ → ℂ} (hg : ∀ j, j ∉ S → g j = 0) (n) :
    conv f g n = ∑ j ∈ S, f (n-j)*g j := by
  rw [Wiener.conv_fiber,← (Arc.fiberEquiv n).tsum_eq]
  exact tsum_eq_sum (fun j hj => by change f (n-j)*g j = 0; rw [hg _ hj,mul_zero])

lemma finite_cubic (hp : Kept S m P) (i n d) :
    cubic P i n d = ∑ j ∈ Finset.range (d+1), ∑ k ∈ Finset.range (d-j+1),
    ∑ r ∈ S, (∑ l ∈ S, P i (n-r-l) j * P i l k) * P i.other r (d-j-k) := by
  unfold cubic
  have hz (i d) : ∀ n, n ∉ S → P i n d = 0 := fun n hn => congrFun (hp.2 _ _ hn) d
  simp only [finite_conv (hz _ _)]

end Band
end DelayedHopf

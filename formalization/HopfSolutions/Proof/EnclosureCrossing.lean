module

public import HopfSolutions.Proof.EnclosureStep

/-! Compactness excludes a first loss of any provisional bound, even at the left endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


def score (w : ℂ) (a : Fields) (r : ℝ) :=
  max (‖(a r).1‖-7/4) (max (‖X a r‖-1/2) (max (‖Z a r‖-1/2) (max (‖T a r‖-1/2)
    (max (UH a r-1/16) (max (VH a r-1/16) (‖G w 1 0 a r‖-1/2))))))

variable {w : ℂ} {a : Fields} {C : Cell} {P : Disc} {K N : Frame} {D : Rates} {r : ℝ}

lemma score_cont (s : Model w a) : ContinuousOn (score w a) Span :=
  (s.cont.fst.norm.sub continuousOn_const).sup
    ((s.X_cont.norm.sub continuousOn_const).sup
      ((s.Z_cont.norm.sub continuousOn_const).sup
        ((s.T_cont.norm.sub continuousOn_const).sup
          ((s.UH_cont.sub continuousOn_const).sup
            ((s.VH_cont.sub continuousOn_const).sup
              ((G_cont s.zone 1 0 s.cont).norm.sub continuousOn_const))))))

lemma boot_of_score (h : score w a r < 0) : Boot w a r := by
  simp only [score,max_lt_iff,sub_neg] at h
  obtain ⟨hy,hx,hz,ht,hu,hv,hg⟩ := h
  exact ⟨hy.le,hx.le,hz.le,ht.le,hu.le,hv.le,hg.le⟩

lemma Test.strict (t : Test P C K D) (s : Model w a) (hP : In w⁻¹ P)
    (v : C.Valid) (hr : r ∈ Icc C.l C.h) (p : Past w a r) (hk : At a C.l K) :
    score w a r < 0 := by
  have b := t.within s hP v hr p hk
  simp only [score,max_lt_iff,sub_neg]
  exact ⟨(y_wide s v hr p hk).norm.trans_lt t.smallY,(b.x.bound t.mx).trans_lt t.smallX,
    (b.z.bound t.mz).trans_lt t.smallZ,(b.t.bound t.mt).trans_lt t.smallT,
    b.u.trans_lt t.smallU,b.v.trans_lt t.smallV,b.g.norm.trans_lt t.smallG⟩

lemma Test.no_cross (t : Test P C K D) (s : Model w a) (hP : In w⁻¹ P)
    (v : C.Valid) (p : Past w a C.l) (hk : At a C.l K) :
    Past w a C.h := by
  let B := {y | y ∈ Icc C.l C.h ∧ 0 ≤ score w a y}
  have closed : IsClosed B := isClosed_Icc.isClosed_le continuousOn_const
    ((score_cont s).mono (fun _ ht => v.mem ht))
  have compact : IsCompact B := isCompact_Icc.of_isClosed_subset closed
    (show B ⊆ Icc C.l C.h from fun _ ht => ht.1)
  have no : ¬ B.Nonempty := by
    intro he
    obtain ⟨y,hy⟩ := compact.exists_isLeast he
    apply (t.strict s hP v hy.1.1 _ hk).not_ge hy.1.2
    intro z hz
    rcases lt_or_ge z C.l with hl|hl
    · exact p z ⟨hz.1,hl⟩
    apply boot_of_score
    by_contra! hh
    exact hz.2.not_ge (hy.2 (show z ∈ B from ⟨⟨hl,hz.2.le.trans hy.1.1.2⟩,hh⟩))
  intro y hy
  rcases lt_or_ge y C.l with hl|hl
  · exact p y ⟨hy.1,hl⟩
  apply boot_of_score
  by_contra! hh
  exact no ⟨y,⟨hl,hy.2.le⟩,hh⟩

def Reach (w : ℂ) (a : Fields) (r : ℝ) (K : Frame) := Past w a r ∧ At a r K

def Pass (P : Disc) (l : ℝ) (K : Frame) (h : ℝ) (N : Frame) :=
  ∀ {w : ℂ} {a : Fields}, Model w a → In w⁻¹ P → Reach w a l K → Reach w a h N

lemma Test.pass (t : Test P C K D) (e : Steps C K N D) (v : C.Valid) :
    Pass P C.l K C.h N := by
  intro w a s hp hk
  have hh := t.no_cross s hp v hk.1 hk.2
  exact ⟨hh,t.step e s hp v hh hk.2⟩

lemma Pass.trans {l m h : ℝ} {M : Frame} (b : Pass P l K m M) (c : Pass P m M h N) :
    Pass P l K h N := fun s hp hk => c s hp (b s hp hk)

end Enclosure
end DelayedHopf

import ZF.Homogeneous
import ZF.HomPower

/-!
# Homogeneity, support restriction and supported powers in pure ZC

All statements are uniform in the structure's own natural numbers. In
particular, neither graph motions nor the supports of predicates on a
carrier are externally quantified functions or lists.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 48000000
set_option maxRecDepth 80000
variable {M : Type} (s : Str M)

def SupportLaws (W T E : M) :=
  ∀ X A, Action s W T E X A →
    (∀ R, Consequences s W T E X A (UnarySupport s W T E X A R)) ∧
    (∀ R, Consequences s W T E X A (BinarySupport s W T E X A R)) ∧
    ∃ Y B G, PowerStep s W T E X A Y B ∧ GraphFamily s W T E X A G ∧
      ∀ V, Invariant s W T E V → Covered s W T E X A V →
        ∃ D, Expansion s W E V D ∧ Invariant s W T E D ∧ Covered s W T E Y B D ∧
          ∀ R, s.mem R G → ∃ F, BinarySupport s W T E X A R F ∧ Sub s F D

def HasSupportLaws :=
  ∀ N C K H W T E, Omega s N → LocalLaws s N C K H W T E →
    (∀ c, s.mem c C → ¬ Graph s K c c) → SupportLaws s W T E

def WithSupports (N n : M) :=
  ∃ f C K H W T E, PowerChain s N n f ∧ Palette s N n f C ∧
    ColourGraph s N n f K ∧ Symmetric s K ∧ (∀ c, s.mem c C → ¬ Graph s K c c) ∧
    (∀ c i j, Located s N n f c i j → ∃ d k,
      Located s N n f d i k ∧ Succ s j k ∧ Graph s K c d) ∧
    LocalLaws s N C K H W T E ∧ Homogeneous s N C K W T E ∧ SupportLaws s W T E

def HasSupportHorizon :=
  ∃ N, Omega s N ∧ ∀ d, s.mem d N → ∃ n, s.mem n N ∧
    WithSupports s N n ∧ Arena.Comparison s d n

variable {s}

theorem supportLaws (h : Models s) : HasSupportLaws s := by
  intro N C K H W T E hn law irr X A a
  obtain ⟨Y,B,step⟩ := powerStep h law.2.1 a
  obtain ⟨G,family⟩ := graphFamily h W T E X A
  refine ⟨unary h hn law irr a,binary h hn law irr a,Y,B,G,step,family,?_⟩
  intro V inv cov
  obtain ⟨D,e,id⟩ := expansion h inv
  exact ⟨D,e,id,step.covered h hn law irr a inv cov e,
    fun _ => family.local h hn law irr a inv cov e⟩

theorem supportHorizon (h : Models s) : HasSupportHorizon s := by
  obtain ⟨N,hn,H⟩ := homogeneous_horizon h
  refine ⟨N,hn,?_⟩
  intro d nd
  obtain ⟨n,nn,⟨f,C,K,A,W,T,E,hf,hc,hk,sym,irr,up,law,hom⟩,play⟩ := H d nd
  exact ⟨n,nn,⟨f,C,K,A,W,T,E,hf,hc,hk,sym,irr,up,law,hom,
    supportLaws h N C K A W T E hn law irr⟩,play⟩

def lawsSentence : Sentence HasSupportLaws := by reify_fo
theorem laws_closed : lawsSentence.form.Closed := by check_fo_closed
def SupportTheorem := purify lawsSentence.form
theorem laws_pure : PureForm SupportTheorem ∧ SupportTheorem.Closed :=
  ⟨purify_pure _,purify_closed laws_closed⟩

theorem pure_support_laws : Proves PureZC SupportTheorem := by
  apply (pure_iff lawsSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (lawsSentence.correct s v).mpr (supportLaws h)

def supportSentence : Sentence HasSupportHorizon := by reify_fo
theorem support_closed : supportSentence.form.Closed := by check_fo_closed
def SupportHorizon := purify supportSentence.form
theorem support_pure : PureForm SupportHorizon ∧ SupportHorizon.Closed :=
  ⟨purify_pure _,purify_closed support_closed⟩

theorem pure_support_horizon : Proves PureZC SupportHorizon := by
  apply (pure_iff supportSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (supportSentence.correct s v).mpr (supportHorizon h)

end ZF.Hom

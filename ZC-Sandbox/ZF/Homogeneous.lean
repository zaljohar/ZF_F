import ZF.HomFinite
import ZF.Horizon

/-!
# Internal homogeneity at every graph horizon
-/

namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
variable {M : Type} (s : Str M)

def Homogeneous (N C K W T E : M) :=
  (∀ R f, Pairs s C R → Compatible s K R → Part s N W T E R s.zero s.zero f →
    ∃ G, Sub s f G ∧ Full s C W T E R G) ∧
  (∀ R f, Pairs s C R → Compatible s K R → Match s W T E R f → KFinite s f →
    ∃ G, Sub s f G ∧ Full s C W T E R G) ∧
  (∀ R, Pairs s C R → Compatible s K R → ∃ G, Full s C W T E R G) ∧
  ∀ f, KFinite s f → Isometry s W T E f → ∃ G, Sub s f G ∧ Auto s W T E G

def HasHomogeneity := ∀ N C K H W T E, Omega s N →
  LocalLaws s N C K H W T E → Homogeneous s N C K W T E

def WithHomogeneity (N n : M) :=
  ∃ f C K H W T E, PowerChain s N n f ∧ Palette s N n f C ∧
    ColourGraph s N n f K ∧ Symmetric s K ∧ (∀ c, s.mem c C → ¬ Graph s K c c) ∧
    (∀ c i j, Located s N n f c i j → ∃ d k,
      Located s N n f d i k ∧ Succ s j k ∧ Graph s K c d) ∧
    LocalLaws s N C K H W T E ∧ Homogeneous s N C K W T E

def HasHomogeneousHorizon :=
  ∃ N, Omega s N ∧ ∀ d, s.mem d N → ∃ n, s.mem n N ∧
    WithHomogeneity s N n ∧ Arena.Comparison s d n

variable {s}

theorem homogeneity (h : Models s) : HasHomogeneity s :=
  fun _ _ _ _ _ _ _ hn law =>
    ⟨fun _ _ => total h hn law,fun _ _ => finite_total h hn law,
      fun _ => empty_full h hn law,fun _ => extend_auto h hn law⟩

theorem homogeneous_horizon (h : Models s) : HasHomogeneousHorizon s := by
  obtain ⟨N,hn,H⟩ := Arena.horizon h
  refine ⟨N,hn,?_⟩
  intro d nd
  obtain ⟨n,nn,⟨f,C,K,A,W,T,E,hf,hc,hk,sym,irr,up,law⟩,play⟩ := H d nd
  exact ⟨n,nn,⟨f,C,K,A,W,T,E,hf,hc,hk,sym,irr,up,law,
    homogeneity h N C K A W T E hn law⟩,play⟩

def homSentence : Sentence HasHomogeneity := by reify_fo
theorem hom_closed : homSentence.form.Closed := by check_fo_closed
def Homogeneity := purify homSentence.form
theorem hom_pure : PureForm Homogeneity ∧ Homogeneity.Closed :=
  ⟨purify_pure _,purify_closed hom_closed⟩

theorem pure_homogeneity : Proves PureZC Homogeneity := by
  apply (pure_iff homSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (homSentence.correct s v).mpr (homogeneity h)

def combined : Sentence HasHomogeneousHorizon := by reify_fo
theorem combined_closed : combined.form.Closed := by check_fo_closed
def HomogeneousHorizon := purify combined.form
theorem combined_pure : PureForm HomogeneousHorizon ∧ HomogeneousHorizon.Closed :=
  ⟨purify_pure _,purify_closed combined_closed⟩

theorem pure_homogeneous_horizon : Proves PureZC HomogeneousHorizon := by
  apply (pure_iff combined.form).mpr
  apply complete
  intro M _ s h v
  exact (combined.correct s v).mpr (homogeneous_horizon h)

end ZF.Hom

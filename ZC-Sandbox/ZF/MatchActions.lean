import ZF.MatchProfiles
import ZF.HomAction
namespace ZF.Factor
open Stage Hom Window Ray
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000
variable {M : Type} (s : Str M)

open Arena Compare

variable {s} {W C E X Y A B L T H D F R Q g x y z u v w m n p q N J K : M}

variable {U Z I P : M}

theorem Adjacent.joint (adj : Adjacent s W C E P Q n m)
    (h : Models s) (t : Table s N J K W C)
    (tbl : ∀ u x a, Entry s P Q u x a → At s W C E x a U Z I u) :
    Joint s U Z I n m := by
  obtain ⟨V,B,V',B',X,A,Y,D,e,f,b,b',ne,a,ca,p,l,r⟩ := adj
  obtain ⟨L,ls⟩ := graphSet h W C E X A Y
  obtain ⟨T,ts⟩ := graphSet h W C E Y D L
  have ys : Sets s W C E X A Y := p.1
  have nat : ∀ g, Auto s W C E g → Respects s X A Y D g :=
    fun _ ag _ _ _ _ hx hu xy uv => ((p.2.2.1 _ _ _ ag hu).mp uv).2.2 _ _ hx xy
  have pa := fun g (ag : Auto s W C E g) => perm h t a ag
  exact ⟨X,Y,L,T,supported h t ne a p.2.1 ca p.2.2.2 nat ys ls ts,
    localFits h a b t (ys.pairs h pa ca) ls l (tbl _ _ _ e),
    localFits h p.2.1 b' t (ls.pairs h pa p.2.2.2 nat) ts r (tbl _ _ _ f)⟩

theorem diagrams (h : Models s) (p : Profiles s) : Diagrams s := by
  intro N n hn nn pal
  obtain ⟨J,K,W,C,E,P,Q,t,fam⟩ := p _ _ hn nn pal
  obtain ⟨U,Z,I,tbl⟩ := tables h W C E P Q
  exact ⟨U,Z,I,fun a b c e ab bc ce en => (fam _ _ _ _ ab bc ce en).joint h t tbl⟩

theorem actions (h : Models s) (p : Profiles s) : Assemblies s :=
  assemblies h (diagrams h p)

def actionSentence : Sentence Profiles := by reify_fo
theorem actions_closed : actionSentence.form.Closed := by check_fo_closed
def Actions := purify actionSentence.form
theorem actions_pure : PureForm Actions ∧ Actions.Closed :=
  ⟨purify_pure _,purify_closed actions_closed⟩

theorem zc_actions : Proves PureZC (.imp Actions Assembly) := by
  apply (pure_iff (.imp actionSentence.form assemblySentence.form)).mpr
  apply complete
  intro M _ s h v a
  exact (assemblySentence.correct s v).mpr (actions h ((actionSentence.correct s v).mp a))

end ZF.Factor

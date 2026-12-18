import ZF.MatchFamily

/-!
# Internal comparison for each number of complete rounds

The frame family may depend on the graph at the finite horizon. Once it
is presented by three tables, one overlapping pair of keys works for all
frames realizing its two incidence structures. The same finite-game
conclusion holds at nonstandard internal depths.
-/
namespace ZF.Compare
open Stage Clock Arena
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000
variable {M : Type} (s : Str M)

def HasComparisons :=
  ∀ N, Omega s N → ∀ m, s.mem m N → ∃ n, s.mem n N ∧
    Ray.WithPalette s N n ∧ ∀ U A I, Result s m n U A I

def FrameAt (n : M) :=
  ∃ U A I, ∀ a b c e, s.mem a b → s.mem b c → s.mem c e → s.mem e n →
    ∃ D E S P, s.mem S D ∧ s.mem P D ∧ Inc.Weak s D E S P ∧
      Presents s D E S P U A I (key s a b c) (key s b c e)

def Assemblies :=
  ∀ N n, Omega s N → s.mem n N → Ray.WithPalette s N n → FrameAt s n

def AllGames :=
  ∀ m, Num s m → ∃ D E S P W, s.mem S D ∧ s.mem P D ∧ Inc.Weak s D E S P ∧
    Play.Finite s D E S P m W

variable {s}

theorem comparisons (h : Models s) : HasComparisons s := by
  intro N oN m hm
  obtain ⟨f,cl⟩ := clock h oN
  obtain ⟨d,nd,atD⟩ := cl.2.1 m hm
  obtain ⟨N',oN',go⟩ := horizon h
  have eq : N' = N := h.ext (fun i => (oN' i).trans (oN i).symm)
  subst N'
  obtain ⟨n,nn,pal,play⟩ := go d nd
  exact ⟨n,nn,pal,result h oN hm cl ((oN _).mp nd) ((atD d).mpr rfl) ((oN _).mp nn) play⟩

theorem allGames (h : Models s) (a : Assemblies s) : AllGames s := by
  intro m nm
  obtain ⟨N,oN⟩ := numbers h
  obtain ⟨n,nn,pal,go⟩ := comparisons h N oN m ((oN _).mpr nm)
  obtain ⟨U,A,I,fam⟩ := a N n oN nn pal
  obtain ⟨i,j,k,l,ij,jk,kl,ln,res⟩ := go U A I
  obtain ⟨D,E,S,P,hs,hp,w,p⟩ := fam i j k l ij jk kl ln
  obtain ⟨W,fw⟩ := res D E S P p
  exact ⟨D,E,S,P,W,hs,hp,w,fw⟩

def comparisonSentence : Sentence HasComparisons := by reify_fo
def assemblySentence : Sentence Assemblies := by reify_fo
def gamesSentence : Sentence AllGames := by reify_fo
theorem comparison_closed : comparisonSentence.form.Closed := by check_fo_closed
theorem assembly_closed : assemblySentence.form.Closed := by check_fo_closed
theorem games_closed : gamesSentence.form.Closed := by check_fo_closed

def Comparisons := purify comparisonSentence.form
def Assembly := purify assemblySentence.form
def Games := purify gamesSentence.form

theorem comparison_pure : PureForm Comparisons ∧ Comparisons.Closed :=
  ⟨purify_pure _,purify_closed comparison_closed⟩
theorem assembly_pure : PureForm Assembly ∧ Assembly.Closed :=
  ⟨purify_pure _,purify_closed assembly_closed⟩
theorem games_pure : PureForm Games ∧ Games.Closed :=
  ⟨purify_pure _,purify_closed games_closed⟩

theorem zc_comparisons : Proves PureZC Comparisons := by
  apply (pure_iff comparisonSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (comparisonSentence.correct s v).mpr (comparisons h)

theorem zc_games : Proves PureZC (.imp Assembly Games) := by
  apply (pure_iff (.imp assemblySentence.form gamesSentence.form)).mpr
  apply complete
  intro M _ s h v a
  exact (gamesSentence.correct s v).mpr (allGames h ((assemblySentence.correct s v).mp a))

end ZF.Compare

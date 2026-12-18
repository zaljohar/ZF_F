import ZF.HomCollect
import ZF.HomEquiv
import ZF.LiftLocal
import ZF.MatchActions

/-!
# From the two record injections to the adjacent profiles

The table indexed by (a,b,c) always contains the lower-cut records.
For each overlapping pair the upper cut is chosen afresh, and the two
comparisons are witnessed by the tail shift and equivariant Cantor–Bernstein.
-/

namespace ZF.Factor
open Stage Hom Hom.Tail Window Ray Codes Arena Compare
set_option maxHeartbeats 24000000
set_option maxRecDepth 72000
variable {M : Type} {s : Str M}

theorem recordProfiles (h : Models s) (comp : RecordComparison s) : Profiles s := by
  intro N n hn nn pal
  obtain ⟨f,C,K,H,W,T,E,chain,pc,cg,sym,irr,_,law⟩ := pal
  have t := law.2.1
  obtain ⟨P,Q,tbl⟩ := tripleTables h t chain E
  refine ⟨C,H,W,T,E,P,Q,t,?_⟩
  intro a b c d ab bc cd dn
  have tr := (numGood h ((hn _).mp nn)).1
  have cn := tr _ _ dn cd
  have bn := tr _ _ cn bc
  have an := tr _ _ bn ab
  obtain ⟨I,gi⟩ := chain.value (.inr an)
  obtain ⟨J,gj⟩ := chain.value (.inr bn)
  obtain ⟨L,l⟩ := lower h t n f b c
  obtain ⟨U,u⟩ := lower h t n f c d
  obtain ⟨V,v⟩ := upper h t n f b c d
  obtain ⟨R,sr⟩ := Record.space h N L I
  obtain ⟨B,eb⟩ := exactAct h W T E R
  have ar := eb.act h (Zone.invariant l t E) sr
  have left := tbl a b c R B an bn cn ⟨I,L,gi,l,sr,eb⟩
  obtain ⟨Z,sz⟩ := Record.space h N U J
  obtain ⟨D,ed⟩ := exactAct h W T E Z
  have az := ed.act h (Zone.invariant u t E) sz
  have right := tbl b c d Z D bn cn dn ⟨J,U,gj,u,sz,ed⟩
  have inv := Zone.invariant v t E
  obtain ⟨X,sx⟩ := Record.space h N V I
  obtain ⟨A,ax⟩ := Record.action h inv sx
  have cov : Covered s W T E X A W := by
    intro x hx
    obtain ⟨F,sf,fx⟩ := ax.covered h sx x hx
    exact ⟨F,⟨sf.1,fun _ p => inv.1 _ (sf.2 _ p)⟩,fx⟩
  obtain ⟨Y,G,step⟩ := powerStep h t ax.1
  obtain ⟨_,_,fw,bw⟩ := comp N n f C K H W T E a b c d I J V U X A Y G Z D
    hn nn chain pc cg sym irr law ab bc cd dn gi gj v u sx ax step sz az
  exact ⟨R,B,Z,D,X,A,Y,G,left,right,ar.1,az.1,spaceNonempty h sx,ax.1,cov,step,
    local_shift h hn law pc cg bc cd l v sr ar sx ax,mutualLocal h step.2.1 az.1 fw bw⟩

theorem recordGames (h : Models s) (comp : RecordComparison s) : AllGames s :=
  allGames h (actions h (recordProfiles h comp))

def recordComparisonSentence : Sentence RecordComparison := by reify_fo
theorem recordComparison_closed : recordComparisonSentence.form.Closed := by check_fo_closed
def PowerComparison := purify recordComparisonSentence.form
theorem powerComparison_pure : PureForm PowerComparison ∧ PowerComparison.Closed :=
  ⟨purify_pure _,purify_closed recordComparison_closed⟩

theorem zc_record_profiles : Proves PureZC (.imp PowerComparison Actions) := by
  apply (pure_iff (.imp recordComparisonSentence.form actionSentence.form)).mpr
  apply complete
  intro M _ s h v a
  exact (actionSentence.correct s v).mpr
    (recordProfiles h ((recordComparisonSentence.correct s v).mp a))

theorem zc_record_games : Proves PureZC (.imp PowerComparison Games) := by
  apply (pure_iff (.imp recordComparisonSentence.form gamesSentence.form)).mpr
  apply complete
  intro M _ s h v a
  exact (gamesSentence.correct s v).mpr
    (recordGames h ((recordComparisonSentence.correct s v).mp a))

end ZF.Factor

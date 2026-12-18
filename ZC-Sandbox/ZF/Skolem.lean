import ZF.SkolemBoards

/-!
# From an unnumbered strategy to the five principles

Extract a countable weak subframe closed under responses, then schedule
the requests along the internal naturals using its embedding. The
witnesses at nonstandard stages are governed by the same internal path.
-/
namespace ZF.Skolem
open Stage Codes Window Inc
open Play (Strategy Answers Along Trace)
variable {M : Type} (s : Str M)

def BasisClaim := ∀ D E S P W, Weak s D E S P → Strategy s D E S P W → ∃ A B, Basis s A B

def FiniteClaim :=
  ∀ N D E S P n W, Omega s N → s.mem S D → s.mem P D →
    Weak s D E S P → Play.Finite s D E S P n W →
    ∃ A e V, Sub s A D ∧ Emb s N A e ∧ s.mem S A ∧ s.mem P A ∧ Weak s A E S P ∧
      Play.Finite s A E S P n V

variable {s} {N D E S P W e : M}

/-- Ignore numbers outside the image of the embedding. -/
theorem path (h : Models s) (hn : Omega s N) (a : Emb s N D e)
    (f : Strategy s D E S P W) :
    ∃ r, Play.Climb s N s.zero E S P W r ∧ ∀ i j b c, s.mem i N → Succ s i j →
      Graph s r i b → Graph s r j c → ∀ x, s.mem x D → Graph s e x i → Answers s D E S P c x := by
  obtain ⟨L,hL⟩ := product h N W
  obtain ⟨B,hB⟩ := product h L W
  obtain ⟨R,hR⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z B ∧
      ∃ i b c, z = s.pair (s.pair i b) c ∧ Play.Sub s b c ∧
        ∀ x, s.mem x D → Graph s e x i → Answers s D E S P c x := by separate_fo h
  have total : ∀ i b, s.mem i N → s.mem b W →
      ∃ c, s.mem c W ∧ Run.Step s R i b c := by
    intro i b hi hb
    have ext : ∃ c, s.mem c W ∧ Play.Sub s b c ∧
        ∀ x, s.mem x D → Graph s e x i → Answers s D E S P c x := by
      by_cases hd : ∃ x, s.mem x D ∧ Graph s e x i
      · obtain ⟨x,hx,ix⟩ := hd
        obtain ⟨c,hc,bc,ans⟩ := f.2.2 b x hb hx
        exact ⟨c,hc,bc,fun y hy iy => a.2 x y i hx hy ix iy ▸ ans⟩
      · exact ⟨b,hb,fun _ => id,fun x d ix => (hd ⟨x,d,ix⟩).elim⟩
    obtain ⟨c,hc,bc,ans⟩ := ext
    have ib := (hL _).mpr ⟨i,b,hi,hb,rfl⟩
    exact ⟨c,hc,(hR _).mpr ⟨(hB _).mpr ⟨_,c,ib,hc,rfl⟩,i,b,c,rfl,bc,ans⟩⟩
  obtain ⟨d,hd⟩ := f.1
  obtain ⟨r,hr⟩ := Run.dc h N W R d hn hd total
  have step (i j b c) (hi : s.mem i N) (ij : Succ s i j)
      (ib : Graph s r i b) (jc : Graph s r j c) :
      Play.Sub s b c ∧ ∀ x, s.mem x D → Graph s e x i → Answers s D E S P c x := by
    obtain ⟨_,k,x,y,t,cond⟩ := (hR _).mp (hr.2.2.1 i j b c hi ij ib jc)
    obtain ⟨t',rfl⟩ := h.pair_inj.mp t
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp t'
    exact cond
  exact ⟨r,⟨hr.2.1,fun i j b c hi ij ib jc =>
    ⟨(step i j b c hi ij ib jc).1,fun q => (h.empty _ q).elim⟩⟩,
    fun i j b c hi ij ib jc => (step i j b c hi ij ib jc).2⟩

theorem passage (h : Models s) (hn : Omega s N) (a : Emb s N D e)
    (f : Strategy s D E S P W) : ∃ u, Link s D E S P u := by
  obtain ⟨r,t,g⟩ := path h hn a f
  apply Play.takeUnion h (r := r) (N := N)
  refine ⟨?_,?_,?_⟩
  · rintro b ⟨i,hi,ib⟩
    obtain ⟨c,hc,v⟩ := t.1 _ hi
    obtain rfl := (v _).mp ib
    exact f.2.1 _ hc
  · rintro b c ⟨i,hi,ib⟩ ⟨j,hj,jc⟩
    rcases Window.compareNum h ((hn _).mp hj) ((hn _).mp hi) with le|gt
    · exact ⟨c,⟨j,hj,jc⟩,Play.monotone h hn t hj i b c le ib jc,fun _ => id⟩
    · exact ⟨b,⟨i,hi,ib⟩,fun _ => id,Play.monotone h hn t hi j c b (.inr gt) jc ib⟩
  · intro x hx
    obtain ⟨i,hi,v⟩ := a.1 _ hx
    obtain ⟨j,ij⟩ := h.adjoin i i
    have hj := (hn _).mpr (succNum h ((hn _).mp hi) ij)
    obtain ⟨b,_,eb⟩ := t.1 i hi
    obtain ⟨c,_,ec⟩ := t.1 j hj
    have jc := (ec c).mpr rfl
    exact ⟨c,⟨j,hj,jc⟩,g i j b c hi ij ((eb b).mpr rfl) jc x hx ((v _).mpr rfl)⟩

theorem hull (h : Models s) (w : Weak s D E S P) (f : Strategy s D E S P W) :
    ∃ B u, Sub s B D ∧ Weak s B E S P ∧ Link s B E S P u := by
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨B,e,V,bd,a,wb,t⟩ := shrinkStrategy h hn w f
  obtain ⟨u,l⟩ := passage h hn a t
  exact ⟨B,u,bd,wb,l⟩

theorem basis (h : Models s) : BasisClaim s := by
  intro D E S P W w f
  obtain ⟨B,u,_,wb,l⟩ := hull h w f
  exact Inc.interpret h wb l

theorem finiteClaim (h : Models s) : FiniteClaim s := by
  intro N D E S P n W hn sn pn w f
  exact shrinkFinite h hn sn pn w f

set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def closureSentence : Sentence Closure := by reify_fo
theorem closure_closed : closureSentence.form.Closed := by check_fo_closed
def ClosureStatement := purify closureSentence.form

theorem closure_pure_closed : PureForm ClosureStatement ∧ ClosureStatement.Closed :=
  ⟨purify_pure _,purify_closed closure_closed⟩

theorem zc_closure : Proves PureZC ClosureStatement := by
  apply (pure_iff closureSentence.form).mpr
  apply complete
  intro T _ r hr v
  exact (closureSentence.correct r v).mpr (closure hr)

def finiteSentence : Sentence FiniteClaim := by reify_fo
theorem finite_closed : finiteSentence.form.Closed := by check_fo_closed
def FiniteStatement := purify finiteSentence.form

theorem finite_pure_closed : PureForm FiniteStatement ∧ FiniteStatement.Closed :=
  ⟨purify_pure _,purify_closed finite_closed⟩

theorem zc_finite : Proves PureZC FiniteStatement := by
  apply (pure_iff finiteSentence.form).mpr
  apply complete
  intro T _ r hr v
  exact (finiteSentence.correct r v).mpr (finiteClaim hr)

def basisSentence : Sentence BasisClaim := by reify_fo
theorem basis_closed : basisSentence.form.Closed := by check_fo_closed
def BasisStatement := purify basisSentence.form

theorem basis_pure_closed : PureForm BasisStatement ∧ BasisStatement.Closed :=
  ⟨purify_pure _,purify_closed basis_closed⟩

theorem zc_basis : Proves PureZC BasisStatement := by
  apply (pure_iff basisSentence.form).mpr
  apply complete
  intro T _ r hr v
  exact (basisSentence.correct r v).mpr (basis hr)

end ZF.Skolem

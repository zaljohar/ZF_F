import ZF.TypeWindow

/-!
# Internal game colour evaluation

Arenas may be combined by tagging states. O gives the atomic diagram at
each state, R the possible point extensions (including a pass), and T
the possible relation extensions. These are ordinary sets of pairs.
The finite type recursion first determines a horizon. For every such
arena and every assignment of roots to increasing triples inside that
horizon, two overlapping triples have roots matched for the entire
prescribed number of moves. The proof does not use an external
recursion on the model's numbers.
-/

namespace ZF.Window
open Stage Codes
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
variable {M : Type} (s : Str M)

def Values (X A H : M) :=
  ∀ x, s.mem x X → ∃ z, s.mem z A ∧ ∀ w, Graph s H x w ↔ w = z

/-- The set of previous codes accessible from x by an R move. -/
def Accessible (X R H x p : M) :=
  ∀ w, s.mem w p ↔ ∃ y, s.mem y X ∧ Graph s R x y ∧ Graph s H y w

def NewValue (X O R T H x z : M) :=
  ∃ o p q, Graph s O x o ∧ Accessible s X R H x p ∧
    Accessible s X T H x q ∧ z = s.pair o (s.pair p q)

def Updates (X O R T H K : M) :=
  ∀ x, s.mem x X → ∀ z, Graph s K x z ↔ NewValue s X O R T H x z

variable {s} {X D A B H K R T O x y p q : M}

theorem accessible (h : Models s) (vh : Values s X A H) (R x : M) :
    ∃ p, Accessible s X R H x p := by
  obtain ⟨u,hu⟩ : ∃ u, ∀ z, s.mem z u ↔ s.mem z A ∧
      ∃ y, s.mem y X ∧ Graph s R x y ∧ Graph s H y z := by separate_fo h
  refine ⟨u,fun z => (hu _).trans ⟨And.right,fun hz => ⟨?_,hz⟩⟩⟩
  obtain ⟨y,hy,_,hyz⟩ := hz
  obtain ⟨w,hw,hy'⟩ := vh y hy
  exact ((hy' z).mp hyz).symm ▸ hw

theorem accessiblePower (vh : Values s X A H)
    (ha : Accessible s X R H x p) {P} (hp : Power s A P) : s.mem p P := by
  refine (hp p).mpr ?_
  intro z hz
  obtain ⟨u,hu,_,huz⟩ := (ha z).mp hz
  obtain ⟨w,hw,hu'⟩ := vh u hu
  exact ((hu' z).mp huz).symm ▸ hw

theorem accessibleUnique (h : Models s) (hp : Accessible s X R H x p)
    (hq : Accessible s X R H x q) : p = q :=
  h.ext fun z => (hp z).trans (hq z).symm

theorem newValue (h : Models s) (vo : Values s X D O) (vh : Values s X A H)
    (step : TypeStep s D A B) (R T : M) (hx : s.mem x X) :
    ∃ z, s.mem z B ∧ ∀ w, NewValue s X O R T H x w ↔ w = z := by
  obtain ⟨P,V,hP,hV,hB⟩ := step
  obtain ⟨o,ho,ro⟩ := vo _ hx
  obtain ⟨p,hp⟩ := accessible h vh R x
  obtain ⟨q,hq⟩ := accessible h vh T x
  refine ⟨s.pair o (s.pair p q),(hB _).mpr ⟨o,_,ho,(hV _).mpr
    ⟨p,q,accessiblePower vh hp hP,accessiblePower vh hq hP,rfl⟩,rfl⟩,?_⟩
  intro w
  constructor
  · rintro ⟨o',p',q',go,ap,aq,rfl⟩
    rw [(ro o').mp go,accessibleUnique h ap hp,accessibleUnique h aq hq]
  · rintro rfl
    exact ⟨o,p,q,(ro _).mpr rfl,hp,hq,rfl⟩

theorem updateTable (h : Models s) (vo : Values s X D O) (vh : Values s X A H)
    (step : TypeStep s D A B) (R T : M) :
    ∃ K, Values s X B K ∧ Updates s X O R T H K := by
  obtain ⟨U,hu⟩ := pairBox h X B
  obtain ⟨K,hK⟩ : ∃ K, ∀ t, s.mem t K ↔ s.mem t U ∧
      ∃ x z, t = s.pair x z ∧ NewValue s X O R T H x z := by separate_fo h
  have upd : Updates s X O R T H K := by
    intro x hx z
    refine (hK _).trans ⟨?_,fun nv => ⟨hu x z hx ?_,x,z,rfl,nv⟩⟩
    · rintro ⟨_,u,v,e,nv⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact nv
    · obtain ⟨w,hw,ew⟩ := newValue h vo vh step R T hx
      exact ((ew z).mp nv).symm ▸ hw
  refine ⟨K,?_,upd⟩
  intro x hx
  obtain ⟨z,hz,ez⟩ := newValue h vo vh step R T hx
  exact ⟨z,hz,fun w => (upd x hx w).trans (ez w)⟩

/-- The type table f is fixed. g tabulates evaluations of its first
n+1 levels on this arena. -/
def Evaluations (s : Str M) (X O R T n f g : M) :=
  (∀ i H, Graph s g i H → Up s n i) ∧
  (∀ i A, Up s n i → Graph s f i A →
    ∃ H, Values s X A H ∧ ∀ K, Graph s g i K ↔ K = H) ∧
  Graph s g s.zero O ∧
  (∀ i j H K, s.mem i n → Succ s i j → Graph s g i H → Graph s g j K →
    Updates s X O R T H K)

variable {d n k f g : M}

theorem TypeChain.entry (hf : TypeChain s D d f) {i} (hi : Up s d i) :
    ∃ A, Graph s f i A := by
  obtain ⟨A,ha⟩ := hf.2.1 i hi
  exact ⟨A,(ha A).mpr rfl⟩

theorem TypeChain.only (hf : TypeChain s D d f) {i} (hi : Up s d i)
    (ha : Graph s f i A) (hb : Graph s f i B) : A = B := by
  obtain ⟨C,hc⟩ := hf.2.1 i hi
  exact ((hc A).mp ha).trans ((hc B).mp hb).symm

theorem evalStart (h : Models s) (hd : Num s d) (hf : TypeChain s D d f)
    (vo : Values s X D O) (R T : M) :
    ∃ g, Evaluations s X O R T s.zero f g := by
  obtain ⟨g,hg⟩ := h.pairing (s.pair s.zero O) (s.pair s.zero O)
  have ge (i z) : Graph s g i z ↔ i = s.zero ∧ z = O := by
    exact (hg _).trans (or_self_iff.trans h.pair_inj)
  refine ⟨g,fun i H e => .inl (((ge i H).mp e).1),?_,
    (ge _ _).mpr ⟨rfl,rfl⟩,fun i _ _ _ hi => (h.empty _ hi).elim⟩
  intro i A hi ha
  obtain rfl := hi.resolve_right (h.empty _)
  obtain rfl := hf.only (numGood h hd).2.1 ha hf.2.2.1
  exact ⟨O,vo,fun z => (ge _ _).trans (and_iff_right rfl)⟩

theorem evalExtend (h : Models s) (hd : Num s d) (hf : TypeChain s D d f)
    (vo : Values s X D O) (hn : Num s n) (hk : Succ s n k)
    (uk : Up s d k) (hg : Evaluations s X O R T n f g) :
    ∃ l, Evaluations s X O R T k f l := by
  have nd := strip (numGood h hd).1 uk (succMem hk)
  obtain ⟨A,ha⟩ := hf.entry (.inr nd)
  obtain ⟨B,hb⟩ := hf.entry uk
  obtain ⟨H,vh,eh⟩ := hg.2.1 n A (.inl rfl) ha
  obtain ⟨K,vk,upd⟩ := updateTable h vo vh (hf.2.2.2.1 _ _ _ _ nd hk ha hb) R T
  obtain ⟨l,hl⟩ := h.adjoin g (s.pair k K)
  have old (i) (hi : Up s n i) (z) : Graph s l i z ↔ Graph s g i z := by
    have ne : i ≠ k := by
      intro e; subst i; exact h.mem_irrefl k (promote hk hi)
    exact (hl _).trans (or_iff_left (fun e => ne (h.pair_inj.mp e).1))
  have top (z) : Graph s l k z ↔ z = K := by
    have miss : ¬ Graph s g k z := fun hz => h.mem_irrefl k (promote hk (hg.1 _ _ hz))
    exact (hl _).trans ((or_iff_right miss).trans (h.pair_inj.trans (and_iff_right rfl)))
  refine ⟨l,?_,?_,(hl _).mpr (.inl hg.2.2.1),?_⟩
  · intro i Z hi
    rcases (hl _).mp hi with e|e
    · exact .inr (promote hk (hg.1 _ _ e))
    · exact .inl (h.pair_inj.mp e).1
  · intro i C hi hc
    rcases hi with rfl|hi
    · obtain rfl := hf.only uk hc hb
      exact ⟨K,vk,top⟩
    · have im : Up s n i := ((hk i).mp hi).symm
      obtain ⟨z,vz,hz⟩ := hg.2.1 i C im hc
      exact ⟨z,vz,fun u => (old i im u).trans (hz u)⟩
  · intro i j U V hi hj hu hv
    rcases (hk i).mp hi with hi|rfl
    · have hj' := (numGood h hn).2.2 i j hi hj
      exact hg.2.2.2 i j U V hi hj ((old i (.inr hi) _).mp hu) ((old j hj' _).mp hv)
    · obtain rfl := succEq h hj hk
      obtain rfl := (top V).mp hv
      obtain rfl := (eh U).mp ((old _ (.inl rfl) _).mp hu)
      exact upd

theorem evaluations (h : Models s) (hd : Num s d) (hf : TypeChain s D d f)
    (vo : Values s X D O) (R T : M) : ∃ g, Evaluations s X O R T d f g := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨W,hW⟩ : ∃ W, ∀ i, s.mem i W ↔ s.mem i N ∧
      (Up s d i → ∃ g, Evaluations s X O R T i f g) := by separate_fo h
  have ind : Ind s W := by
    refine ⟨(hW _).mpr ⟨(hN _).mpr (numZero s),fun _ => evalStart h hd hf vo R T⟩,?_⟩
    intro i hi
    obtain ⟨inN,ih⟩ := (hW _).mp hi
    obtain ⟨k,hk⟩ := h.adjoin i i
    have ni := (hN _).mp inN
    refine ⟨k,(hW _).mpr ⟨(hN _).mpr (succNum h ni hk),?_⟩,hk⟩
    intro uk
    obtain ⟨g,hg⟩ := ih (.inr (strip (numGood h hd).1 uk (succMem hk)))
    exact evalExtend h hd hf vo ni hk uk hg
  exact ((hW _).mp (hd W ind)).2 (.inl rfl)

/-- States at matching positions have a common code. -/
def Same (s : Str M) (H x y : M) := ∃ z, Graph s H x z ∧ Graph s H y z

def Reply (s : Str M) (X R H x y : M) :=
  ∀ u, s.mem u X → Graph s R x u →
    ∃ v, s.mem v X ∧ Graph s R y v ∧ Same s H u v

def Both (s : Str M) (X R T H x y : M) :=
  Reply s X R H x y ∧ Reply s X R H y x ∧
  Reply s X T H x y ∧ Reply s X T H y x

/-- Every depth up to d is present. At a common code all observations
agree and each kind of move can be answered in either direction. -/
def Ladder (s : Str M) (X O R T d g : M) :=
  (∀ i, Up s d i → ∃ H, Graph s g i H ∧
    ∀ x, s.mem x X → ∃ z, ∀ w, Graph s H x w ↔ w = z) ∧
  (∀ i H x y, Graph s g i H → s.mem x X → s.mem y X →
    Same s H x y → Same s O x y) ∧
  ∀ i j H K x y, s.mem i d → Succ s i j → Graph s g i H → Graph s g j K →
    s.mem x X → s.mem y X → Same s K x y → Both s X R T H x y

theorem reply (vh : Values s X A H) (px : Accessible s X R H x p)
    (py : Accessible s X R H y p) : Reply s X R H x y := by
  intro u hu ru
  obtain ⟨w,_,hw⟩ := vh u hu
  have h := (hw w).mpr rfl
  obtain ⟨v,hv,rv,hvw⟩ := (py w).mp ((px w).mpr ⟨u,hu,ru,h⟩)
  exact ⟨v,hv,rv,w,h,hvw⟩

theorem play (h : Models s) (vh : Values s X A H)
    (upd : Updates s X O R T H K) (hx : s.mem x X) (hy : s.mem y X)
    (e : Same s K x y) : Same s O x y ∧ Both s X R T H x y := by
  obtain ⟨w,wx,wy⟩ := e
  obtain ⟨o,p,q,xo,xp,xq,ex⟩ := (upd x hx w).mp wx
  obtain ⟨r,u,v,yo,yp,yq,ey⟩ := (upd y hy w).mp wy
  obtain ⟨rfl,t⟩ := h.pair_inj.mp (ex.symm.trans ey)
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp t
  exact ⟨⟨o,xo,yo⟩,reply vh xp yp,reply vh yp xp,reply vh xq yq,reply vh yq xq⟩

theorem ladder (h : Models s) (hd : Num s d) (hf : TypeChain s D d f)
    (hg : Evaluations s X O R T d f g) : Ladder s X O R T d g := by
  have matched (i j H K x y) (hi : s.mem i d) (hj : Succ s i j)
      (gi : Graph s g i H) (gj : Graph s g j K)
      (hx : s.mem x X) (hy : s.mem y X) (same : Same s K x y) :
      Same s O x y ∧ Both s X R T H x y := by
    obtain ⟨A,ha⟩ := hf.entry (.inr hi)
    obtain ⟨U,vu,eu⟩ := hg.2.1 _ _ (.inr hi) ha
    obtain rfl := (eu H).mp gi
    exact play h vu (hg.2.2.2 _ _ _ _ hi hj gi gj) hx hy same
  refine ⟨?_,?_,fun i j H K x y hi hj gi gj hx hy e =>
    (matched i j H K x y hi hj gi gj hx hy e).2⟩
  · intro i hi
    obtain ⟨A,ha⟩ := hf.entry hi
    obtain ⟨H,vh,eh⟩ := hg.2.1 _ _ hi ha
    refine ⟨H,(eh _).mpr rfl,?_⟩
    intro x hx
    obtain ⟨z,_,hz⟩ := vh x hx
    exact ⟨z,hz⟩
  · intro j K x y gj hx hy e
    have uj := hg.1 _ _ gj
    have nj := uj.elim (fun eq => eq.symm ▸ hd) (numLt h hd)
    rcases splitNum h nj with rfl|⟨i,_,hi⟩
    · obtain ⟨V,_,ev⟩ := hg.2.1 _ _ uj hf.2.2.1
      have eq := ((ev K).mp gj).trans ((ev O).mp hg.2.2.1).symm
      exact eq ▸ e
    · have id' := strip (numGood h hd).1 uj (succMem hi)
      obtain ⟨A,ha⟩ := hf.entry (.inr id')
      obtain ⟨H,_,eh⟩ := hg.2.1 _ _ (.inr id') ha
      exact (matched i j H K x y id' hi ((eh H).mpr rfl) gj hx hy e).1

/-- The root relation L assigns at least one starting state to every
increasing triple in the chosen interval. -/
def MatchedRoots (s : Str M) (n X L H : M) :=
  ∃ a b c d x y, s.mem a b ∧ s.mem b c ∧ s.mem c d ∧ s.mem d n ∧
    s.mem x X ∧ s.mem y X ∧ At s L a b c x ∧ At s L b c d y ∧ Same s H x y

theorem roots {C L} (h : Models s) (hn : Num s n)
    (pick : ∀ g, Covers s n C g → Overlap s n C g)
    (vh : Values s X C H) (roots : Covers s n X L) :
    MatchedRoots s n X L H := by
  obtain ⟨U,hu⟩ := pairBox h n n
  obtain ⟨V,hv⟩ := pairBox h U n
  obtain ⟨W,hw⟩ := pairBox h V C
  obtain ⟨G,hG⟩ : ∃ G, ∀ t, s.mem t G ↔ s.mem t W ∧
      ∃ i x z, t = s.pair i z ∧ s.mem x X ∧ Graph s L i x ∧ Graph s H x z := by
    separate_fo h
  have total : Covers s n C G := by
    intro a b c ab bc cn
    have tr := (numGood h hn).1
    have bn := tr c b cn bc
    have an := tr b a bn ab
    obtain ⟨x,hx,e⟩ := roots a b c ab bc cn
    obtain ⟨z,hz,hxz⟩ := vh _ hx
    exact ⟨z,hz,(hG _).mpr ⟨hw _ _ (hv _ _ (hu _ _ an bn) cn) hz,
      _,x,z,rfl,hx,e,(hxz z).mpr rfl⟩⟩
  have read (i z) (gi : Graph s G i z) :
      ∃ x, s.mem x X ∧ Graph s L i x ∧ Graph s H x z := by
    obtain ⟨_,k,x,w,e,hx,hk,hw⟩ := (hG _).mp gi
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨x,hx,hk,hw⟩
  obtain ⟨a,b,c,d,z,ab,bc,cd,dn,_,e,t⟩ := pick G total
  obtain ⟨x,hx,ex,hxz⟩ := read _ _ e
  obtain ⟨y,hy,ey,hyz⟩ := read _ _ t
  exact ⟨a,b,c,d,x,y,ab,bc,cd,dn,hx,hy,ex,ey,z,hxz,hyz⟩

def HasGameWindow (s : Str M) :=
  ∀ d, Num s d → ∃ D n, DiagramSpace s d D ∧ Num s n ∧
    ∀ X O R T L, Values s X D O → Covers s n X L →
      ∃ g H, Ladder s X O R T d g ∧ Graph s g d H ∧ MatchedRoots s n X L H

theorem gameWindow (h : Models s) : HasGameWindow s := by
  intro d hd
  obtain ⟨D,f,C,n,hD,hf,hc,_,hn,pick⟩ := typeWindow h d hd
  refine ⟨D,n,hD,hn,?_⟩
  intro X O R T L vo root
  obtain ⟨g,hg⟩ := evaluations h hd hf vo R T
  obtain ⟨H,vh,eh⟩ := hg.2.1 d C (.inl rfl) hc
  exact ⟨g,H,ladder h hd hf hg,(eh H).mpr rfl,roots h hn pick vh root⟩

def gameWindowSentence : Sentence HasGameWindow := by reify_fo
theorem gameWindow_closed : gameWindowSentence.form.Closed := by check_fo_closed

def GameWindow := purify gameWindowSentence.form
theorem gameWindow_pure : PureForm GameWindow ∧ GameWindow.Closed :=
  ⟨purify_pure _,purify_closed gameWindow_closed⟩

theorem pure_game_window : Proves PureZC GameWindow := by
  apply (pure_iff gameWindowSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (gameWindowSentence.correct s v).mpr (gameWindow h)

end ZF.Window

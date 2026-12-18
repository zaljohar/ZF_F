import ZF.GameWindow
import ZF.FinitePalette

/-!
# The incidence game in first-order ZC

A family of frames is presented by three sets P, A, E. They have keys
((a,b),c) for increasing triples below the horizon. At key k, (k,x) in P
declares x a point, (k,z) in A declares z a relation code, and
(k,(z,(x,y))) in E is its incidence test. Every family presented in this
way is allowed. Loops and repeated moves are permitted. A point move may
pass. A code move must name a code.

States are histories with two separate internal lengths. Missing entries
of the point list below its length are passes. The two lists record each
sort in chronological order. Their diagram consists of the point
occupancy mask, equality of occupied points, and incidence on pairs of
occupied points. No equality test on codes is imposed.
-/

namespace ZF.Arena
open Stage Window Codes
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {M : Type} (s : Str M)

def key (a b c : M) := s.pair (s.pair a b) c
def Index (n k : M) :=
  ∃ a b c, s.mem a b ∧ s.mem b c ∧ s.mem c n ∧ k = key s a b c

def pos (k i p j r : M) := s.pair k (s.pair (s.pair i p) (s.pair j r))
def initial (k : M) := pos s k s.zero s.zero s.zero s.zero

def Partial (P k i p : M) :=
  (∀ t, s.mem t p → ∃ u x, s.mem u i ∧ Graph s P k x ∧ t = s.pair u x) ∧
  (∀ u x y, Graph s p u x → Graph s p u y → x = y)

def Legal (d n P A k i p j r : M) :=
  Index s n k ∧ Up s d i ∧ Up s d j ∧ Partial s P k i p ∧ Partial s A k j r ∧
  ∀ u, s.mem u j → ∃ x, Graph s r u x

def State (d n P A x : M) :=
  ∃ k i p j r, x = pos s k i p j r ∧ Legal s d n P A k i p j r

def Positions (d n P A X : M) := ∀ x, s.mem x X ↔ State s d n P A x

def PointMove (d P x y : M) :=
  ∃ k i p j r i' p', x = pos s k i p j r ∧ y = pos s k i' p' j r ∧
    s.mem i d ∧ Succ s i i' ∧
    (p' = p ∨ ∃ a, Graph s P k a ∧ AddOne s p (s.pair i a) p')

def CodeMove (d A x y : M) :=
  ∃ k i p j r j' r', x = pos s k i p j r ∧ y = pos s k i p j' r' ∧
    s.mem j d ∧ Succ s j j' ∧ ∃ b, Graph s A k b ∧ AddOne s r (s.pair j b) r'

def Edge (E k z a b : M) := Graph s E k (s.pair z (s.pair a b))
def Occupied (p t : M) := ∃ a, Graph s p t a
def EqualSlots (p t : M) :=
  ∃ i j a, t = s.pair i j ∧ Graph s p i a ∧ Graph s p j a
def Hit (E k p r t : M) :=
  ∃ u i j z a b, t = s.pair u (s.pair i j) ∧ Graph s r u z ∧
    Graph s p i a ∧ Graph s p j b ∧ Edge s E k z a b

def Diagram (E k p r z : M) :=
  ∃ m e b, z = s.pair m (s.pair e b) ∧
    (∀ t, s.mem t m ↔ Occupied s p t) ∧
    (∀ t, s.mem t e ↔ EqualSlots s p t) ∧
    (∀ t, s.mem t b ↔ Hit s E k p r t)

def Observation (E x z : M) :=
  ∃ k i p j r, x = pos s k i p j r ∧ Diagram s E k p r z

variable {s} {d n P A E X k i p j r z x y : M}

theorem pos_inj (h : Models s) {K I U J V}
    (e : pos s k i p j r = pos s K I U J V) :
    k = K ∧ i = I ∧ p = U ∧ j = J ∧ r = V := by
  obtain ⟨a,b⟩ := h.pair_inj.mp e
  obtain ⟨c,d⟩ := h.pair_inj.mp b
  exact ⟨a,(h.pair_inj.mp c).1,(h.pair_inj.mp c).2,h.pair_inj.mp d⟩

theorem indexBox (h : Models s) (hn : Num s n) :
    ∃ C, ∀ k, Index s n k → s.mem k C := by
  obtain ⟨U,hu⟩ := pairBox h n n
  obtain ⟨V,hv⟩ := pairBox h U n
  refine ⟨V,?_⟩
  rintro _ ⟨a,b,c,ab,bc,cn,rfl⟩
  have tr := (numGood h hn).1
  have bn := tr c b cn bc
  exact hv _ _ (hu _ _ (tr b a bn ab) bn) cn

theorem partialBox (h : Models s) (hd : Num s d) (P : M) :
    ∃ U, ∀ k i p, Up s d i → Partial s P k i p → s.mem (s.pair i p) U := by
  obtain ⟨V,hv⟩ := rangeBox h P
  obtain ⟨J,hj⟩ := pairBox h d V
  obtain ⟨Q,hq⟩ := h.power J
  obtain ⟨D,hD⟩ := h.adjoin d d
  obtain ⟨U,hu⟩ := pairBox h D Q
  refine ⟨U,fun k i p hi hp => hu _ _ (promote hD hi) ((hq _).mpr ?_)⟩
  intro t ht
  obtain ⟨l,a,li,pa,rfl⟩ := hp.1 t ht
  exact hj _ _ (strip (numGood h hd).1 hi li) (hv _ _ pa)

theorem positions (h : Models s) (hd : Num s d) (hn : Num s n) (P A : M) :
    ∃ X, Positions s d n P A X := by
  obtain ⟨K,hK⟩ := indexBox h hn
  obtain ⟨U,hu⟩ := partialBox h hd P
  obtain ⟨V,hv⟩ := partialBox h hd A
  obtain ⟨J,hj⟩ := pairBox h U V
  obtain ⟨B,hb⟩ := pairBox h K J
  obtain ⟨Y,hy⟩ : ∃ Y, ∀ x, s.mem x Y ↔ s.mem x B ∧ State s d n P A x :=
    by separate_fo h
  refine ⟨Y,fun x => (hy _).trans ⟨And.right,fun p => ⟨?_,p⟩⟩⟩
  obtain ⟨k,i,p,j,r,rfl,ki,hi,hj',hp,hr,_⟩ := p
  exact hb _ _ (hK k ki) (hj _ _ (hu _ _ _ hi hp) (hv _ _ _ hj' hr))

theorem Partial.index (h : Models s) (hp : Partial s P k i p)
    {u a} (e : Graph s p u a) : s.mem u i := by
  obtain ⟨v,b,vi,_,eq⟩ := hp.1 _ e
  obtain ⟨rfl,_⟩ := h.pair_inj.mp eq
  exact vi

theorem Diagram.unique (h : Models s) {z'} (hz : Diagram s E k p r z)
    (hz' : Diagram s E k p r z') : z = z' := by
  obtain ⟨m,e,b,rfl,hm,he,hb⟩ := hz
  obtain ⟨u,v,w,rfl,hu,hv,hw⟩ := hz'
  rw [h.ext (fun t => (hm t).trans (hu t).symm),
      h.ext (fun t => (he t).trans (hv t).symm),
      h.ext (fun t => (hb t).trans (hw t).symm)]

theorem observe (h : Models s) (hd : Num s d) {D}
    (hD : DiagramSpace s d D) (E : M) (hx : State s d n P A x) :
    ∃ z, s.mem z D ∧ ∀ w, Observation s E x w ↔ w = z := by
  obtain ⟨k,i,p,j,r,rfl,_,hi,hj,hp,hr,_⟩ := hx
  obtain ⟨sq,cube,U,V,W,Z,hs,hc,hu,hv,hw,hz,hD⟩ := hD
  have a {u l} (e : Graph s p u l) : s.mem u d :=
    strip (numGood h hd).1 hi (hp.index h e)
  have b {u l} (e : Graph s r u l) : s.mem u d :=
    strip (numGood h hd).1 hj (hr.index h e)
  obtain ⟨m,hm⟩ : ∃ m, ∀ t, s.mem t m ↔ s.mem t d ∧ Occupied s p t := by separate_fo h
  obtain ⟨e,he⟩ : ∃ e, ∀ t, s.mem t e ↔ s.mem t sq ∧ EqualSlots s p t := by separate_fo h
  obtain ⟨B,hB⟩ : ∃ B, ∀ t, s.mem t B ↔ s.mem t cube ∧ Hit s E k p r t := by separate_fo h
  let z := s.pair m (s.pair e B)
  have zD : s.mem z D :=
    (hD _).mpr ⟨m,_,(hu _).mpr (fun _ ht => ((hm _).mp ht).1),
      (hz _).mpr ⟨e,B,(hv _).mpr (fun _ ht => ((he _).mp ht).1),
        (hw _).mpr (fun _ ht => ((hB _).mp ht).1),rfl⟩,rfl⟩
  have dz : Diagram s E k p r z := by
    refine ⟨m,e,B,rfl,fun t => (hm t).trans ⟨And.right,fun u => ⟨?_,u⟩⟩,
      fun t => (he t).trans ⟨And.right,fun u => ⟨?_,u⟩⟩,
      fun t => (hB t).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
    · obtain ⟨l,g⟩ := u
      exact a g
    · obtain ⟨u,v,l,rfl,g,g'⟩ := u
      exact (hs _).mpr ⟨u,v,a g,a g',rfl⟩
    · obtain ⟨u,v,w,l,m',n',rfl,t₁,t₂,t₃,_⟩ := u
      exact (hc _).mpr ⟨u,_,b t₁,(hs _).mpr ⟨v,w,a t₂,a t₃,rfl⟩,rfl⟩
  refine ⟨z,zD,fun w => ⟨?_,fun eq => ⟨k,i,p,j,r,rfl,eq.symm ▸ dz⟩⟩⟩
  rintro ⟨K,I,U,J,V,eq,dw⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := pos_inj h eq
  exact dw.unique h dz

theorem observations (h : Models s) (hd : Num s d) {D} (hD : DiagramSpace s d D)
    (E : M) (hx : Positions s d n P A X) :
    ∃ O, Values s X D O ∧ ∀ x, s.mem x X → ∀ z, Graph s O x z ↔ Observation s E x z := by
  obtain ⟨U,hu⟩ := pairBox h X D
  obtain ⟨O,hO⟩ : ∃ O, ∀ t, s.mem t O ↔ s.mem t U ∧
      ∃ x z, t = s.pair x z ∧ s.mem x X ∧ Observation s E x z := by separate_fo h
  have read (x) (xt : s.mem x X) (z) : Graph s O x z ↔ Observation s E x z := by
    refine (hO _).trans ⟨?_,fun e => ⟨hu _ _ xt ?_,x,z,rfl,xt,e⟩⟩
    · rintro ⟨_,u,v,eq,_,p⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact p
    · obtain ⟨w,hw,u⟩ := observe h hd hD E ((hx _).mp xt)
      exact ((u _).mp e).symm ▸ hw
  refine ⟨O,?_,read⟩
  intro x xt
  obtain ⟨z,hz,u⟩ := observe h hd hD E ((hx _).mp xt)
  exact ⟨z,hz,fun w => (read _ xt w).trans (u w)⟩

theorem start (h : Models s) (hd : Num s d)
    (hx : Positions s d n P A X) (hk : Index s n k) :
    s.mem (initial s k) X := by
  have part (Y : M) : Partial s Y k s.zero s.zero :=
    ⟨fun t ht => (h.empty _ ht).elim, fun u a b e => (h.empty _ e).elim⟩
  exact (hx _).mpr ⟨k,s.zero,s.zero,s.zero,s.zero,rfl,hk,
    (numGood h hd).2.1,(numGood h hd).2.1,part P,part A,fun _ he => (h.empty _ he).elim⟩

theorem starts (h : Models s) (hd : Num s d) (hn : Num s n)
    (hx : Positions s d n P A X) :
    ∃ L, Covers s n X L ∧ ∀ k x, Graph s L k x → x = initial s k := by
  obtain ⟨K,hK⟩ := indexBox h hn
  obtain ⟨U,hu⟩ := pairBox h K X
  obtain ⟨L,hL⟩ : ∃ L, ∀ t, s.mem t L ↔ s.mem t U ∧
      ∃ k, Index s n k ∧ t = s.pair k (initial s k) := by separate_fo h
  refine ⟨L,?_,?_⟩
  · intro a b c ab bc cn
    have ik : Index s n (key s a b c) := ⟨a,b,c,ab,bc,cn,rfl⟩
    have u := start h hd hx ik
    exact ⟨_,u,(hL _).mpr ⟨hu _ _ (hK _ ik) u,_,ik,rfl⟩⟩
  · intro k x e
    obtain ⟨_,v,_,eq⟩ := (hL _).mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    rfl

def Moves (s : Str M) (d P A X R T : M) :=
  (∀ x y, s.mem x X → s.mem y X → (Graph s R x y ↔ PointMove s d P x y)) ∧
  (∀ x y, s.mem x X → s.mem y X → (Graph s T x y ↔ CodeMove s d A x y))

theorem moves (h : Models s) (d P A X : M) : ∃ R T, Moves s d P A X R T := by
  obtain ⟨U,box⟩ := pairBox h X X
  obtain ⟨R,hr⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t U ∧
      ∃ x y, t = s.pair x y ∧ PointMove s d P x y := by separate_fo h
  obtain ⟨T,ht⟩ : ∃ T, ∀ t, s.mem t T ↔ s.mem t U ∧
      ∃ x y, t = s.pair x y ∧ CodeMove s d A x y := by separate_fo h
  refine ⟨R,T,?_,?_⟩
  · intro x y xt yt
    refine (hr _).trans ⟨?_,fun e => ⟨box _ _ xt yt,x,y,rfl,e⟩⟩
    rintro ⟨_,u,v,eq,m⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact m
  · intro x y xt yt
    refine (ht _).trans ⟨?_,fun e => ⟨box _ _ xt yt,x,y,rfl,e⟩⟩
    rintro ⟨_,u,v,eq,m⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact m

theorem Partial.pass (hp : Partial s P k i p) {i'} (hi : Succ s i i') :
    Partial s P k i' p := by
  refine ⟨?_,hp.2⟩
  intro t ht
  obtain ⟨u,x,hu,g,e⟩ := hp.1 t ht
  exact ⟨u,x,promote hi (.inr hu),g,e⟩

theorem Partial.extend (h : Models s) (hp : Partial s P k i p)
    {i' p' a} (hi : Succ s i i') (ha : Graph s P k a)
    (ad : AddOne s p (s.pair i a) p') : Partial s P k i' p' := by
  constructor
  · intro t ht
    rcases (ad _).mp ht with ht|rfl
    · exact (hp.pass hi).1 _ ht
    · exact ⟨i,a,succMem hi,ha,rfl⟩
  · intro u x y e f
    rcases (ad _).mp e with e|e <;> rcases (ad _).mp f with f|f
    · exact hp.2 u x y e f
    · exact (h.mem_irrefl i ((h.pair_inj.mp f).1 ▸ hp.index h e)).elim
    · exact (h.mem_irrefl i ((h.pair_inj.mp e).1 ▸ hp.index h f)).elim
    · exact (h.pair_inj.mp (e.trans f.symm)).2

theorem preservePoint (h : Models s) (hd : Num s d)
    (hx : State s d n P A x) (m : PointMove s d P x y) : State s d n P A y := by
  obtain ⟨k,i,p,j,r,i',p',rfl,rfl,id',hi,move⟩ := m
  obtain ⟨K,I,U,J,V,e,hk,_,uj,hp,hr,tot⟩ := hx
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := pos_inj h e
  subst K I U J V
  refine ⟨k,i',p',j,r,rfl,hk,(numGood h hd).2.2 _ _ id' hi,uj,?_,hr,tot⟩
  rcases move with rfl|⟨a,ha,ad⟩
  · exact hp.pass hi
  · exact hp.extend h hi ha ad

theorem preserveCode (h : Models s) (hd : Num s d)
    (hx : State s d n P A x) (m : CodeMove s d A x y) : State s d n P A y := by
  obtain ⟨k,i,p,j,r,j',r',rfl,rfl,jd,hj,b,hb,ad⟩ := m
  obtain ⟨K,I,U,J,V,e,hk,ui,_,hp,hr,tot⟩ := hx
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := pos_inj h e
  subst K I U J V
  refine ⟨k,i,p,j',r',rfl,hk,ui,(numGood h hd).2.2 _ _ jd hj,hp,hr.extend h hj hb ad,?_⟩
  intro u hu
  rcases (hj u).mp hu with hu|rfl
  · obtain ⟨l,g⟩ := tot u hu
    exact ⟨l,(ad _).mpr (.inl g)⟩
  · exact ⟨b,(ad _).mpr (.inr rfl)⟩

def HasArenaWindow (s : Str M) :=
  ∀ d, Num s d → ∃ n, Num s n ∧ ∀ P A E, ∃ X O R T g H,
    Positions s d n P A X ∧ (∀ k, Index s n k → s.mem (initial s k) X) ∧
    (∀ x, s.mem x X → ∀ z, Graph s O x z ↔ Observation s E x z) ∧
    (∀ x y, s.mem x X → (PointMove s d P x y ∨ CodeMove s d A x y) → s.mem y X) ∧
    Moves s d P A X R T ∧ Ladder s X O R T d g ∧ Graph s g d H ∧
    ∃ a b c t, s.mem a b ∧ s.mem b c ∧ s.mem c t ∧ s.mem t n ∧
      Same s H (initial s (key s a b c)) (initial s (key s b c t))

theorem arenaWindow (h : Models s) : HasArenaWindow s := by
  intro d hd
  obtain ⟨D,n,hD,hn,play⟩ := gameWindow h d hd
  refine ⟨n,hn,?_⟩
  intro P A E
  obtain ⟨X,hx⟩ := positions h hd hn P A
  obtain ⟨O,vo,ro⟩ := observations h hd hD E hx
  obtain ⟨R,T,rt⟩ := moves h d P A X
  obtain ⟨L,root,first⟩ := starts h hd hn hx
  obtain ⟨g,H,lad,gh,a,b,c,t,x,y,ab,bc,ct,tn,_,_,ex,ey,eq⟩ := play X O R T L vo root
  rw [first _ _ ex, first _ _ ey] at eq
  refine ⟨X,O,R,T,g,H,hx,fun _ => start h hd hx,ro,?_,rt,lad,gh,a,b,c,t,ab,bc,ct,tn,eq⟩
  intro x y xt m
  exact (hx _).mpr (m.elim (preservePoint h hd ((hx _).mp xt)) (preserveCode h hd ((hx _).mp xt)))

def arenaSentence : Sentence HasArenaWindow := by reify_fo
theorem arena_closed : arenaSentence.form.Closed := by check_fo_closed

def ArenaWindow := purify arenaSentence.form
theorem arena_pure : PureForm ArenaWindow ∧ ArenaWindow.Closed :=
  ⟨purify_pure _,purify_closed arena_closed⟩

theorem pure_arena_window : Proves PureZC ArenaWindow := by
  apply (pure_iff arenaSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (arenaSentence.correct s v).mpr (arenaWindow h)

end ZF.Arena

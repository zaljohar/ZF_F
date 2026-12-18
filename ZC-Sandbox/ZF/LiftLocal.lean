import ZF.LiftFix
import ZF.RecordAction
import ZF.MatchLocal

/-!
# The tail correspondence gives a local comparison of record actions
-/
namespace ZF.Hom.Tail
open Stage Ray Codes Window Record Factor
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {M : Type} {s : Str M} {N C K R H W T E U V F L D g k x y z w a b c d n f : M}
variable {X A I Y B J Z G : M}

theorem Corr.maps (v : Corr s W T E U V F) : Maps s U V F :=
  ⟨fun _ hx => v.2.1 _ (.inl hx),fun _ _ hx xy => (v.2.2.2.1 _ _ xy).mp hx,
    fun _ _ _ _ => v.one⟩

theorem Corr.word (v : Corr s W T E U V F) (h : Models s) (ak : Auto s W T E k)
    (bk : Back s F k g L) (wx : Word s D L x)
    (xa : WordMove s F x a) (xy : WordMove s g x y) (ab : WordMove s k a b) :
    WordMove s F y b := by
  constructor
  · intro i j ij
    obtain ⟨l,lj,il⟩ := xy.2 _ _ ij
    obtain ⟨p,lp,ip⟩ := xa.1 _ _ il
    obtain ⟨q,pq,iq⟩ := ab.1 _ _ ip
    exact ⟨q,v.square ak (bk _ _ (wx.ends h il).2 lj) lp pq,iq⟩
  · intro i q iq
    obtain ⟨p,pq,ip⟩ := ab.2 _ _ iq
    obtain ⟨l,lp,il⟩ := xa.2 _ _ ip
    obtain ⟨j,lj,ij⟩ := xy.1 _ _ il
    exact ⟨j,v.square ak (bk _ _ (wx.ends h il).2 lj) lp pq,ij⟩

theorem Corr.test (v : Corr s W T E U V F) (h : Models s) (tx : Valid s N U I x) :
    ∃ L, Small s U L ∧ ∀ g k a y b, Auto s W T E k → Back s F k g L →
      Record.Move s F x a → Record.Move s g x y → Record.Move s k a b → Record.Move s F y b := by
  obtain ⟨t,P,rfl,_,D,L,_,sl,r⟩ := tx
  refine ⟨L,sl,?_⟩
  rintro g k a y b ak bk ⟨_,_,Q,e,rfl,m⟩ ⟨_,_,R,i,rfl,p⟩ ⟨_,_,S,j,rfl,q⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp i
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp j
  refine ⟨_,_,_,rfl,rfl,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,xy⟩ := p.2 _ hy
    obtain ⟨a,ha,xa⟩ := m.1 _ hx
    obtain ⟨b,hb,ab⟩ := q.1 _ ha
    exact ⟨b,hb,v.word h ak bk (r _ hx) xa xy ab⟩
  · intro b hb
    obtain ⟨a,ha,ab⟩ := q.2 _ hb
    obtain ⟨x,hx,xa⟩ := m.2 _ ha
    obtain ⟨y,hy,xy⟩ := p.1 _ hx
    exact ⟨y,hy,v.word h ak bk (r _ hx) xa xy ab⟩


def Link (s : Str M) (X Y F x a : M) :=
  s.mem x X ∧ s.mem a Y ∧ Record.Move s F x a

theorem Corr.equal (v : Corr s W T E U V F) (h : Models s)
    (sx : Space s N U I X) (sy : Space s N V I Y)
    (xa : Link s X Y F x a) (yb : Link s X Y F y b) : x = y ↔ a = b := by
  constructor
  · rintro rfl
    exact xa.2.2.unique h v.maps ((sx _).mp xa.1)
      ((sy _).mp xa.2.1) ((sy _).mp yb.2.1) yb.2.2
  · rintro rfl
    obtain ⟨G,r,t⟩ := v.flip h
    exact (xa.2.2.reverse r).unique h t.maps ((sy _).mp xa.2.1)
      ((sx _).mp xa.1) ((sx _).mp yb.1) (yb.2.2.reverse r)

theorem Corr.testPoint (v : Corr s W T E U V F) (h : Models s)
    (sx : Space s N U I X) (ax : Act s W T E X A)
    (sy : Space s N V I Y) (ay : Act s W T E Y B)
    (xa : Link s X Y F x a) (yb : Link s X Y F y b) :
    ∃ L, Small s U L ∧ ∀ g k, Auto s W T E g → Auto s W T E k → Back s F k g L →
      Acts s B k a b → Acts s A g x y := by
  obtain ⟨L,sl,test⟩ := v.test h ((sx _).mp xa.1)
  refine ⟨L,sl,?_⟩
  intro g k ag ak bk ab
  obtain ⟨z,hz,xz⟩ := ax.1.hit ag xa.1
  have zb := test _ _ _ _ _ ak bk xa.2.2 ((ax.2 _ _ _ ag xa.1).mp xz).2
    ((ay.2 _ _ _ ak xa.2.1).mp ab).2
  obtain rfl := (v.equal h sx sy ⟨hz,yb.2.1,zb⟩ yb).mpr rfl
  exact xz

theorem Corr.testPair (v : Corr s W T E U V F) (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (iu : Invariant s W T E U) (iv : Invariant s W T E V)
    (sx : Space s N U I X) (ax : Act s W T E X A)
    (sy : Space s N V I Y) (ay : Act s W T E Y B) (sl : Small s W L) :
    ∃ D, Small s W D ∧ ∀ x y z w a b c d, Link s X Y F x a → Link s X Y F y b →
      Link s X Y F z c → Link s X Y F w d →
      MovePair s W T E B D a b c d → MovePair s W T E A L x y z w := by
  obtain ⟨D,sd,q⟩ := v.controls h hn law iu iv sl
  refine ⟨D,sd,?_⟩
  rintro x y z w a b c d xa yb zc wd ⟨k,ak,fk,ac,bd⟩
  obtain ⟨P,sp,p⟩ := v.testPoint h sx ax sy ay xa zc
  obtain ⟨R,sr,r⟩ := v.testPoint h sx ax sy ay yb wd
  obtain ⟨J,t⟩ := h.binUnion P R
  obtain ⟨g,ag,fg,bk⟩ := q k ak fk J (sp.join h sr t)
  exact ⟨g,ag,fg,p _ _ ag ak (fun _ _ hp => bk _ _ ((t _).mpr (.inl hp))) ac,
    r _ _ ag ak (fun _ _ hr => bk _ _ ((t _).mpr (.inr hr))) bd⟩

theorem Corr.compare (v : Corr s W T E U V F) (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (iu : Invariant s W T E U) (iv : Invariant s W T E V)
    (sx : Space s N U I X) (ax : Act s W T E X A)
    (sy : Space s N V I Y) (ay : Act s W T E Y B) :
    Factor.Local s W T E X A Y B := by
  obtain ⟨G,rev,r⟩ := v.flip h
  obtain ⟨P,hP⟩ := product h X Y
  obtain ⟨p,e⟩ : ∃ p, ∀ z, s.mem z p ↔ s.mem z P ∧
    ∃ x y, z = s.pair x y ∧ Record.Move s F x y := by separate_fo h
  have a : ∀ x y, Related s X Y p x y ↔ Link s X Y F x y := by
    intro x y
    refine and_congr_right fun hx => and_congr_right fun hy => (e _).trans ⟨?_,?_⟩
    · rintro ⟨_,i,j,eq,m⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact m
    · exact fun m => ⟨(hP _).mpr ⟨x,y,hx,hy,rfl⟩,x,y,rfl,m⟩
  have b : ∀ x y, Related s X Y p x y → Link s Y X G y x := by
    intro x y t
    exact ⟨t.2.1,t.1,((a _ _).mp t).2.2.reverse rev⟩
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,vy,m⟩ := Record.Move.exists h v.maps ((sx _).mp hx)
    exact ⟨y,(a _ _).mpr ⟨hx,(sy _).mpr vy,m⟩⟩
  · intro y hy
    obtain ⟨x,vx,m⟩ := Record.Move.exists h r.maps ((sy _).mp hy)
    exact ⟨x,(a _ _).mpr ⟨(sx _).mpr vx,hy,m.reverse rev.symm⟩⟩
  · exact fun _ _ _ _ l t => v.equal h sx sy ((a _ _).mp l) ((a _ _).mp t)
  · intro L sl
    obtain ⟨D,sd,test⟩ := v.testPair h hn law iu iv sx ax sy ay sl
    exact ⟨D,sd,fun _ _ _ _ _ _ _ _ l m n t =>
      test _ _ _ _ _ _ _ _ ((a _ _).mp l) ((a _ _).mp m) ((a _ _).mp n) ((a _ _).mp t)⟩
  · intro D sd
    obtain ⟨L,sl,test⟩ := r.testPair h hn law iv iu sy ay sx ax sd
    exact ⟨L,sl,fun _ _ _ _ _ _ _ _ l m n t =>
      test _ _ _ _ _ _ _ _ (b _ _ l) (b _ _ m) (b _ _ n) (b _ _ t)⟩

theorem local_shift (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (pc : Palette s N n f C) (cg : ColourGraph s N n f K)
    (bc : s.mem b c) (cd : s.mem c d) (u : Lower s N n f T b c U) (v : Upper s N n f T b c d V)
    (sz : Record.Space s N U I Z) (az : Record.Act s W T E Z D)
    (sx : Record.Space s N V I X) (ax : Record.Act s W T E X A) :
    Factor.Local s W T E X A Z D := by
  obtain ⟨F,t⟩ := tail_transport h hn law pc cg bc cd u v
  obtain ⟨_,_,r⟩ := t.flip h
  exact r.compare h hn law (Zone.invariant v law.2.1 E) (Zone.invariant u law.2.1 E) sx ax sz az

end ZF.Hom.Tail

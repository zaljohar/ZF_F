import ZF.RecordList
import ZF.RecordImage
import ZF.HomPower

/-!
# Internal enumerations of least supports

Use the least natural number admitting a bijective listing as the common
label set. Foundation and separation give the minimum. This construction
is invariant under a change of vertices and needs no global well-order.
-/
namespace ZF.Record
open Stage Window Codes Hom Ray
set_option maxHeartbeats 9000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)

def MinLabels (L D : M) :=
  Num s D ∧ ∀ i, s.mem i D → ¬∃ d, Listing s i L d

def LeastUnary (W T E X A y L : M) :=
  UnarySupport s W T E X A y L ∧
  ∀ F, UnarySupport s W T E X A y F → Sub s L F

def Presents (W T E X A y e : M) :=
  ∃ L D, LeastUnary s W T E X A y L ∧ MinLabels s L D ∧ Listing s D L e

variable {s} {N C H K W T E U V X A Y B R D L F g k e d i x y z : M}

theorem minLabels (h : Models s) (hn : Omega s N) (fl : KFinite s L) :
    ∃ D e, MinLabels s L D ∧ Listing s D L e := by
  obtain ⟨P,p⟩ : ∃ P, ∀ i, s.mem i P ↔ s.mem i N ∧ ∃ d, Listing s i L d := by separate_fo h
  obtain ⟨D,e,nd,_,le⟩ := listing h fl
  obtain ⟨i,hi,m⟩ := h.foundation P ⟨_,(p _).mpr ⟨(hn _).mpr nd,e,le⟩⟩
  obtain ⟨ni,d,ld⟩ := (p _).mp hi
  have q := (hn _).mp ni
  exact ⟨i,d,⟨q,fun j ji u => m j ji ((p _).mpr ⟨(hn _).mpr (numLt h q ji),u⟩)⟩,ld⟩

theorem MinLabels.unique (h : Models s) (u : MinLabels s L D) (v : MinLabels s L F)
    (a : Listing s D L e) (b : Listing s F L d) : D = F := by
  rcases Window.compareNum h u.1 v.1 with (eq|lt)|gt
  · exact eq.symm
  · exact (u.2 _ lt ⟨d,b⟩).elim
  · exact (v.2 _ gt ⟨e,a⟩).elim

theorem LeastUnary.unique (h : Models s) (u : LeastUnary s W T E X A y L)
    (v : LeastUnary s W T E X A y F) : L = F :=
  h.ext fun _ => ⟨u.2 _ v.1 _,v.2 _ u.1 _⟩

theorem pullSupport (h : Models s) (t : Table s N C H W T) (ax : Action s W T E X A)
    (ag : Auto s W T E g) (im : ImageSet s X A g y z)
    (u : LeastUnary s W T E X A y L) (v : UnarySupport s W T E X A z F)
    (a : s.mem x L) (m : Graph s g x i) : s.mem i F := by
  obtain ⟨k,ak,rev⟩ := ag.inverse h
  obtain ⟨G,sg,ig⟩ := smallImage h ak v.1
  have us : UnarySupport s W T E X A y G := by
    refine ⟨sg,?_⟩
    intro j aj fj
    obtain ⟨p,ap,c⟩ := compose h t ak aj
    have agree : Agree s p k F := by
      intro b d bf bd
      obtain ⟨w,bw⟩ := ak.2.1 _ (v.1.2 _ bf)
      obtain rfl := ap.one bd (c _ _ _ bw (fj _ ((ig _).mpr ⟨b,bf,bw⟩)))
      exact bw
    obtain ⟨l,al,fl,cc⟩ := factor h t ap ak v.1.2 agree
    intro b d bx bd
    obtain ⟨w,wx,bw⟩ := ax.hit ag bx
    have wb := ax.back h t ag ak rev bx bw
    have wd := ax.2.1 _ _ _ ak aj ap c _ _ _ wx wb bd
    obtain ⟨o,ox,wo,od⟩ := ax.split al ak ap cc wx wd
    have do' := ax.back h t ak ag rev.symm ox od
    exact (im.2 _ _ bx bw).trans ((v.2 _ al fl _ _ wx wo).trans
      (im.2 _ _ (ax.mem aj bx bd) do').symm)
  obtain ⟨j,jf,jx⟩ := (ig _).mp (u.2 _ us _ a)
  exact ag.one ((rev _ _).mp jx) m ▸ jf

theorem Listing.forward (h : Models s) (ag : Auto s W T E g)
    (l : Sub s L W) (im : ∀ b c, s.mem b L → Graph s g b c → s.mem c F)
    (sur : ∀ c, s.mem c F → ∃ b, s.mem b L ∧ Graph s g b c)
    (a : Listing s D L e) : ∃ d, Listing s D F d ∧ WordMove s g e d := by
  have f : Maps s W W g := ⟨ag.2.1,fun _ _ _ p => (ag.1.1.ends h p).2,
    fun _ _ _ _ p q => ag.one p q⟩
  obtain ⟨d,b,v⟩ := a.1.image h f l im
  refine ⟨d,⟨b,?_,?_,?_⟩,v⟩
  · intro i hi
    obtain ⟨x,ix⟩ := a.2.1 _ hi
    obtain ⟨y,_,iy⟩ := v.1 _ _ ix
    exact ⟨y,iy⟩
  · intro y hy
    obtain ⟨x,hx,xy⟩ := sur _ hy
    obtain ⟨i,ix⟩ := a.2.2.1 _ hx
    obtain ⟨z,xz,iz⟩ := v.1 _ _ ix
    obtain rfl := ag.one xy xz
    exact ⟨i,iz⟩
  · intro i j y iy jy
    obtain ⟨x,xy,ix⟩ := v.2 _ _ iy
    obtain ⟨z,zy,jz⟩ := v.2 _ _ jy
    obtain rfl := ag.inj xy zy
    exact a.2.2.2 _ _ _ ix jz

theorem Presents.forward (h : Models s) (t : Table s N C H W T) (ax : Action s W T E X A)
    (ag : Auto s W T E g) (im : ImageSet s X A g y z) (fy : Sub s y X)
    (v : LeastUnary s W T E X A z F) (p : Presents s W T E X A y e) :
    ∃ d, Presents s W T E X A z d ∧ WordMove s g e d := by
  obtain ⟨L,D,u,least,l⟩ := p
  obtain ⟨k,ak,r⟩ := ag.inverse h
  have back : ImageSet s X A k z y := by
    refine ⟨fy,?_⟩
    intro a b ax' ab
    exact (im.2 _ _ (ax.mem ak ax' ab) (ax.back h t ak ag r.symm ax' ab)).symm
  have go : ∀ x i, s.mem x L → Graph s g x i → s.mem i F :=
    fun _ _ a m => pullSupport h t ax ag im u v.1 a m
  have rev : ∀ x i, s.mem x F → Graph s k x i → s.mem i L :=
    fun _ _ a m => pullSupport h t ax ak back v u.1 a m
  have onto : ∀ i, s.mem i F → ∃ x, s.mem x L ∧ Graph s g x i := by
    intro i fi
    obtain ⟨x,ix⟩ := ak.2.1 _ (v.1.1.2 _ fi)
    exact ⟨x,rev _ _ fi ix,(r _ _).mp ix⟩
  have onto' : ∀ i, s.mem i L → ∃ x, s.mem x F ∧ Graph s k x i := by
    intro i li
    obtain ⟨x,ix⟩ := ag.2.1 _ (u.1.1.2 _ li)
    exact ⟨x,go _ _ li ix,(r _ _).mpr ix⟩
  obtain ⟨d,a,m⟩ := l.forward h ag u.1.1.2 go onto
  refine ⟨d,⟨F,D,v,⟨least.1,?_⟩,a⟩,m⟩
  rintro i hi ⟨c,q⟩
  obtain ⟨b,b',_⟩ := q.forward h ak v.1.1.2 rev onto'
  exact least.2 _ hi ⟨b,b'⟩

theorem Presents.fixed (p : Presents s W T E X A y e) (ag : Auto s W T E g)
    (m : WordMove s g e e) : Unary s X A y g := by
  obtain ⟨L,D,u,_,l⟩ := p
  apply u.1.2 _ ag
  intro x xl
  obtain ⟨i,ix⟩ := l.2.2.1 _ xl
  obtain ⟨w,xw,iw⟩ := m.1 _ _ ix
  obtain rfl := l.1.2 _ _ _ ix iw
  exact xw

theorem enums (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c) (ax : Action s W T E X A)
    (step : PowerStep s W T E X A Y B) (inv : Invariant s W T E V)
    (cov : Covered s W T E X A V) (ex : Expansion s W E V U) :
    ∃ R, Enums s N W T E U X A Y B R := by
  have uw : Sub s U W := fun _ q => ((ex _).mp q).1
  have supp (y) (hy : s.mem y Y) :
      ∃ L, LeastUnary s W T E X A y L ∧ Small s U L := by
    obtain ⟨_,L,sl⟩ := (step.1 _).mp hy
    obtain ⟨F,sf,least,loc⟩ := (unary h hn law irr ax y).1 _ sl
    exact ⟨F,⟨sf,least⟩,sf.1.1,fun _ q => (ex _).mpr ⟨sf.1.2 _ q,loc _ inv cov _ q⟩⟩
  have allWords (y) (hy : s.mem y Y) : ∃ L D, Small s U L ∧ Small s N D ∧
      (∃ e, Presents s W T E X A y e) ∧
      ∀ e, Presents s W T E X A y e → Word s D L e := by
    obtain ⟨L,u,sl⟩ := supp _ hy
    obtain ⟨D,e,m,a⟩ := minLabels h hn sl.1
    refine ⟨L,D,sl,⟨numFin h m.1,fun _ q => (hn _).mpr (numLt h m.1 q)⟩,
      ⟨e,L,D,u,m,a⟩,?_⟩
    rintro d ⟨F,J,v,n,b⟩
    obtain rfl := u.unique h v
    obtain rfl := m.unique h n a b
    exact b.1
  have valid (y e) (hy : s.mem y Y) (p : Presents s W T E X A y e) : Word s N U e := by
    obtain ⟨L,D,l,d,_,f⟩ := allWords _ hy
    exact (f _ p).weaken d.2 l.2
  obtain ⟨P,hp⟩ := product h N U
  obtain ⟨Q,hq⟩ := h.power P
  have bound (y e) (hy : s.mem y Y) (p : Presents s W T E X A y e) : s.mem e Q :=
    (hq _).mpr (fun _ u => (hp _).mpr ((valid _ _ hy p).1 _ u))
  obtain ⟨M',hm⟩ := product h Y Q
  obtain ⟨R,hr⟩ : ∃ R, ∀ a, s.mem a R ↔ s.mem a M' ∧
      ∃ y e, a = s.pair y e ∧ Presents s W T E X A y e := by separate_fo h
  have read (y e) (hy : s.mem y Y) : Graph s R y e ↔ Presents s W T E X A y e := by
    refine (hr _).trans ⟨?_,fun p => ⟨(hm _).mpr ⟨_,_,hy,bound _ _ hy p,rfl⟩,y,e,rfl,p⟩⟩
    rintro ⟨_,i,d,q,p⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp q
    exact p
  refine ⟨R,?_,?_,fun _ _ hy q _ ag a => ((read _ _ hy).mp q).fixed ag a⟩
  · intro y hy
    obtain ⟨L,D,sl,sd,⟨e,p⟩,f⟩ := allWords _ hy
    obtain ⟨Z,w⟩ : ∃ Z, ∀ d, s.mem d Z ↔ s.mem d Q ∧ Presents s W T E X A y d := by separate_fo h
    exact ⟨Z,⟨D,L,sd,sl,fun _ q => f _ ((w _).mp q).2⟩,
      ⟨e,(w _).mpr ⟨bound _ _ hy p,p⟩⟩,fun d =>
      (read _ _ hy).trans ((w _).trans ⟨And.right,fun m => ⟨bound _ _ hy m,m⟩⟩).symm⟩
  · intro g y z ag hy yz d
    obtain ⟨hz,im⟩ := (step.2.2.1 _ _ _ ag hy).mp yz
    obtain ⟨L,ly,_⟩ := supp _ hy
    obtain ⟨F,lz,_⟩ := supp _ hz
    have fy := ((step.1 _).mp hy).1
    constructor
    · intro r
      have dz := (read _ _ hz).mp r
      obtain ⟨k,ak,v⟩ := ag.inverse h
      have back : ImageSet s X A k z y := by
        refine ⟨fy,?_⟩
        intro a b aa ab
        exact (im.2 _ _ (ax.mem ak aa ab) (ax.back h law.2.1 ak ag v.symm aa ab)).symm
      obtain ⟨e,p,q⟩ := dz.forward h law.2.1 ax ak back im.1 ly
      exact ⟨e,(read _ _ hy).mpr p,q.rev v.symm,valid _ _ hz dz⟩
    · rintro ⟨e,r,q,wd⟩
      have ey := (read _ _ hy).mp r
      obtain ⟨c,cz,m⟩ := ey.forward h law.2.1 ax ag im fy lz
      have f : Maps s W W g := ⟨ag.2.1,fun _ _ _ a => (ag.1.1.ends h a).2,
        fun _ _ _ _ a b => ag.one a b⟩
      have lift (e) (we : Word s N U e) : Word s N W e := we.weaken (fun _ => id) uw
      obtain rfl := q.unique h f (lift _ (valid _ _ hy ey)) (lift _ wd)
        (lift _ (valid _ _ hz cz)) m
      exact (read _ _ hz).mpr cz

end ZF.Record

import ZF.MatchMove

/-! A position with its diagram determines a set of tagged point and code pairs. -/
namespace ZF.Compare
open Stage Clock Window Arena Play
set_option maxHeartbeats 3000000
variable {M : Type} (s : Str M)

def PointPair (D E S P U k l F G p q x y : M) :=
  ∃ a b, Point s D E S U k F x a ∧ Point s D E P U l G y b ∧ Played s p q a b

def CodePair (D A k l J L r t x y : M) :=
  ∃ a b, Code s D A k J x a ∧ Code s D A l L y b ∧ Played s r t a b

def Tagged (D E S P U A k l F G J L p q r t z : M) :=
  (∃ x y, z = s.pair s.zero (s.pair x y) ∧ PointPair s D E S P U k l F G p q x y) ∨
  (∃ x y, z = s.pair (s.pair s.zero s.zero) (s.pair x y) ∧ CodePair s D A k l J L r t x y)

def Board (D E S P U A k l F G J L p q r t b : M) :=
  ∀ z, s.mem z b ↔ Tagged s D E S P U A k l F G J L p q r t z

variable {s} {D E S P F J G L d n U A I X O R T g k l v u p r q t b c : M}

theorem boards (h : Models s) (D E S P U A k l F G J L : M) :
    ∃ B, ∀ p q r t, ∃ b, s.mem b B ∧ Board s D E S P U A k l F G J L p q r t b := by
  obtain ⟨V,vt⟩ := h.pairing s.zero (s.pair s.zero s.zero)
  obtain ⟨Q,qt⟩ := pairBox h D D
  obtain ⟨Z,zt⟩ := pairBox h V Q
  obtain ⟨B,bt⟩ := h.power Z
  refine ⟨B,?_⟩
  intro p q r t
  obtain ⟨b,f⟩ : ∃ b, ∀ z, s.mem z b ↔ s.mem z Z ∧ Tagged s D E S P U A k l F G J L p q r t z := by
    separate_fo h
  refine ⟨b,(bt b).mpr (fun z m => ((f z).mp m).1),?_⟩
  intro z
  refine (f z).trans ⟨And.right,fun tag => ⟨?_,tag⟩⟩
  rcases tag with ⟨x,y,rfl,_,_,a,b,_⟩ | ⟨x,y,rfl,_,_,a,b,_⟩
  · exact zt _ _ ((vt _).mpr (.inl rfl)) (qt _ _ a.1.1 b.1.1)
  · exact zt _ _ ((vt _).mpr (.inr rfl)) (qt _ _ a.1 b.1)

theorem Board.point (h : Models s) (f : Board s D E S P U A k l F G J L p q r t b)
    {x y} : Pt s b x y ↔ PointPair s D E S P U k l F G p q x y := by
  refine ⟨fun e => ?_,fun e => (f _).mpr (.inl ⟨x,y,rfl,e⟩)⟩
  rcases (f _).mp e with ⟨_,_,eq,w⟩ | ⟨_,_,eq,_⟩
  · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp eq).2
    exact w
  · exact (h.pair_ne_zero _ _ (h.pair_inj.mp eq).1.symm).elim

theorem Board.code (h : Models s) (f : Board s D E S P U A k l F G J L p q r t b)
    {x y} : Rel s b x y ↔ CodePair s D A k l J L r t x y := by
  refine ⟨fun e => ?_,fun e => (f _).mpr (.inr ⟨x,y,rfl,e⟩)⟩
  rcases (f _).mp e with ⟨_,_,eq,_⟩ | ⟨_,_,eq,w⟩
  · exact (h.pair_ne_zero _ _ (h.pair_inj.mp eq).1).elim
  · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp eq).2
    exact w

theorem Board.mono {p' q' r' t'} (f : Board s D E S P U A k l F G J L p q r t b)
    (f' : Board s D E S P U A k l F G J L p' q' r' t' c)
    (ip : Play.Sub s p p') (iq : Play.Sub s q q') (ir : Play.Sub s r r') (it : Play.Sub s t t') :
    Play.Sub s b c := by
  intro z hz
  apply (f' _).mpr
  rcases (f _).mp hz with ⟨x,y,e,a,b,m,l,w⟩|⟨x,y,e,a,b,m,l,w⟩
  · exact .inl ⟨x,y,e,a,b,m,l,w.transport ip iq⟩
  · exact .inr ⟨x,y,e,a,b,m,l,w.transport ir it⟩

theorem Board.valid (h : Models s) (f : Board s D E S P U A k l F G J L p q r t b)
    (a : Atlas s d n U A I X O R T g) (w : Together s d X g k l v p r q t)
    (left : View s D E S U A I k F J) (right : View s D E P U A I l G L) :
    Valid s D E S P b := by
  refine ⟨?_,?_,?_⟩
  · intro x y xy
    obtain ⟨_,_,lx,ry,_⟩ := (f.point h).mp xy
    exact ⟨lx.1,ry.1⟩
  · intro x y z u xy zu
    obtain ⟨_,_,lx,ry,m⟩ := (f.point h).mp xy
    obtain ⟨_,_,lz,ru,m'⟩ := (f.point h).mp zu
    exact (left.2.2.1 _ _ _ _ lx lz).trans
      ((w.agree h a m m').1.trans (right.2.2.1 _ _ _ _ ry ru).symm)
  · intro j j' x y z u jj' xy zu
    obtain ⟨_,_,lj,rj,both⟩ := (f.code h).mp jj'
    obtain ⟨_,_,lx,ry,m⟩ := (f.point h).mp xy
    obtain ⟨_,_,lz,ru,m'⟩ := (f.point h).mp zu
    exact (left.2.2.2.2.2 _ _ _ _ _ _ lj lx lz).trans
      (((w.agree h a m m').2 _ _ both).trans
        (right.2.2.2.2.2 _ _ _ _ _ _ rj ry ru).symm)

theorem Board.round (h : Models s) (hd : Num s d) (a : Atlas s d n U A I X O R T g)
    (left : View s D E S U A I k F J) (right : View s D E P U A I l G L)
    {B : M} (box : ∀ p q r t, ∃ b, s.mem b B ∧ Board s D E S P U A k l F G J L p q r t b)
    (f : Board s D E S P U A k l F G J L p q r t b)
    (w : Together s d X g k l v p r q t)
    (decrease : Four s u v) {x} (hx : s.mem x D) :
    ∃ p' q' r' t' c, s.mem c B ∧ Together s d X g k l u p' r' q' t' ∧
      Board s D E S P U A k l F G J L p' q' r' t' c ∧
      Play.Sub s b c ∧ Answers s D E S P c x := by
  obtain ⟨i,j,o,ui,ij,jo,ov⟩ := decrease
  obtain ⟨p₁,q₁,w₁,ip,iq,pf⟩ := w.leftPoint h hd a left right ov x
  obtain ⟨q₂,p₂,w₂,jq,jp,pb⟩ := w₁.symm.leftPoint h hd a right left jo x
  obtain ⟨r₁,t₁,w₃,ir,it,y,z,z',xx,yy,m⟩ := w₂.symm.leftCode h hd a left right ij hx
  obtain ⟨t₂,r₂,w₄,jt,jr,u,v,v',uu,xx',m'⟩ := w₃.symm.leftCode h hd a right left ui hx
  obtain ⟨c,hc,fc⟩ := box p₂ q₂ r₂ t₂
  refine ⟨p₂,q₂,r₂,t₂,c,hc,w₄.symm,fc,f.mono fc
    (fun _ e => jp _ (ip _ e)) (fun _ e => jq _ (iq _ e))
    (fun _ e => jr _ (ir _ e)) (fun _ e => jt _ (it _ e)),?_,?_,?_,?_⟩
  · intro onS
    obtain ⟨y,a,b,ma,mb,play⟩ := pf onS
    exact ⟨y,(fc.point h).mpr ⟨a,b,ma,mb,play.transport jp jq⟩⟩
  · intro onP
    obtain ⟨y,a,b,ma,mb,play⟩ := pb onP
    exact ⟨y,(fc.point h).mpr ⟨b,a,mb,ma,play.symm⟩⟩
  · exact ⟨y,yy.1,(fc.code h).mpr ⟨z,z',xx,yy,m.transport jr jt⟩⟩
  · exact ⟨u,xx'.1,(fc.code h).mpr ⟨v',v,xx',uu,m'.symm⟩⟩

end ZF.Compare

import ZF.MatchClock
import ZF.Horizon

/-!
# Transporting a two-sort incidence game

A point correspondence is bijective. The correspondence of codes can
relate many codes on either side. It only preserves incidence, as required
for Play.Valid, independently of whether some codes are also points.
-/
namespace ZF.Compare
open Stage Clock Window Arena
variable {M : Type} (s : Str M)

def Point (D E S U k F x a : M) :=
  Inc.On s D E S x ∧ Graph s U k a ∧ Graph s F x a
def Code (D A k J x a : M) := s.mem x D ∧ Graph s A k a ∧ Graph s J x a

def View (D E S U A I k F J : M) :=
  (∀ x, Inc.On s D E S x → ∃ a, Point s D E S U k F x a) ∧
  (∀ a, Graph s U k a → ∃ x, Point s D E S U k F x a) ∧
  (∀ x y a b, Point s D E S U k F x a → Point s D E S U k F y b → (x = y ↔ a = b)) ∧
  (∀ R, s.mem R D → ∃ z, Code s D A k J R z) ∧
  (∀ z, Graph s A k z → ∃ R, Code s D A k J R z) ∧
  ∀ R z x a y b, Code s D A k J R z → Point s D E S U k F x a → Point s D E S U k F y b →
    (Inc.Edge s D E R x y ↔ Arena.Edge s I k z a b)

def Atlas (d n U A I X O R T g : M) :=
  Positions s d n U A X ∧
  (∀ x, s.mem x X → ∀ z, Graph s O x z ↔ Observation s I x z) ∧
  (∀ x y, s.mem x X → (PointMove s d U x y ∨ CodeMove s d A x y) → s.mem y X) ∧
  Moves s d U A X R T ∧ Ladder s X O R T d g

def Together (d X g k l v p r q t : M) :=
  Up s d v ∧ ∃ i j H,
    Room s d i v ∧ Room s d j v ∧
    s.mem (pos s k i p j r) X ∧ s.mem (pos s l i q j t) X ∧
    Graph s g v H ∧ Same s H (pos s k i p j r) (pos s l i q j t)

def Played (p q a b : M) := ∃ i, Graph s p i a ∧ Graph s q i b

variable {s} {D E S P F J G L d n U A I X O R T g k l v p r q t i j H : M}

theorem Together.symm (w : Together s d X g k l v p r q t) :
    Together s d X g l k v q t p r := by
  obtain ⟨dv,i,j,H,ri,rj,x,y,gv,z,hx,hy⟩ := w
  exact ⟨dv,i,j,H,ri,rj,y,x,gv,z,hy,hx⟩

theorem parts (h : Models s) (a : Atlas s d n U A I X O R T g)
    (x : s.mem (pos s k i p j r) X) :
    Partial s U k i p ∧ Partial s A k j r ∧ (∀ u, s.mem u j → ∃ z, Graph s r u z) := by
  obtain ⟨_,_,_,_,_,eq,_,_,_,hp,hr,tot⟩ := (a.1 _).mp x
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := pos_inj h eq
  exact ⟨hp,hr,tot⟩

theorem read (h : Models s) (a : Atlas s d n U A I X O R T g)
    (x : s.mem (pos s k i p j r) X) (y : s.mem (pos s l i q j t) X)
    (gv : Graph s g v H) (same : Same s H (pos s k i p j r) (pos s l i q j t)) :
    (∀ z, Occupied s p z ↔ Occupied s q z) ∧
    (∀ z, EqualSlots s p z ↔ EqualSlots s q z) ∧
    (∀ z, Hit s I k p r z ↔ Hit s I l q t z) := by
  obtain ⟨z,hx,hy⟩ := a.2.2.2.2.2.1 v H _ _ gv x y same
  obtain ⟨_,_,_,_,_,e,m,b,c,eq,mp,ep,ip⟩ := (a.2.1 _ x z).mp hx
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := pos_inj h e
  obtain ⟨_,_,_,_,_,f,m',b',c',eq',mq,eqb,iq⟩ := (a.2.1 _ y z).mp hy
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := pos_inj h f
  obtain ⟨rfl,e'⟩ := h.pair_inj.mp (eq.symm.trans eq')
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
  exact ⟨fun z => (mp z).symm.trans (mq z), fun z => (ep z).symm.trans (eqb z),
    fun z => (ip z).symm.trans (iq z)⟩

theorem atKey (h : Models s) (pt : Partial s U k i p) {u x}
    (e : Graph s p u x) : Graph s U k x := by
  obtain ⟨_,_,_,g,eq⟩ := pt.1 _ e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact g

theorem equal_iff (h : Models s) (pt : Partial s U k i p)
    {u w a b} (ua : Graph s p u a) (wb : Graph s p w b) :
    EqualSlots s p (s.pair u w) ↔ a = b := by
  constructor
  · rintro ⟨_,_,x,e,ux,wx⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact (pt.2 _ _ _ ua ux).trans (pt.2 _ _ _ wx wb)
  · rintro rfl
    exact ⟨u,w,a,rfl,ua,wb⟩

theorem hit_iff (h : Models s) (pt : Partial s U k i p)
    (ct : Partial s A k j r) {u w o a b z} (oz : Graph s r o z)
    (ua : Graph s p u a) (wb : Graph s p w b) :
    Hit s I k p r (s.pair o (s.pair u w)) ↔ Arena.Edge s I k z a b := by
  constructor
  · rintro ⟨_,_,_,c,x,y,e,oc,ux,wy,hit⟩
    obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
    rw [ct.2 _ _ _ oz oc,pt.2 _ _ _ ua ux,pt.2 _ _ _ wb wy]
    exact hit
  · exact fun e => ⟨o,u,w,z,a,b,rfl,oz,ua,wb,e⟩

theorem Together.agree (h : Models s) (a : Atlas s d n U A I X O R T g)
    (w : Together s d X g k l v p r q t) {x y u z} (xy : Played s p q x y)
    (uz : Played s p q u z) :
    (x = u ↔ y = z) ∧ ∀ b c, Played s r t b c →
      (Arena.Edge s I k b x u ↔ Arena.Edge s I l c y z) := by
  obtain ⟨_,i,j,H,_,_,px,qx,gv,m⟩ := w
  obtain ⟨hp,hr,_⟩ := parts h a px
  obtain ⟨hq,ht,_⟩ := parts h a qx
  obtain ⟨_,eq,hit⟩ := read h a px qx gv m
  obtain ⟨f,fx,fy⟩ := xy
  obtain ⟨j',ju,jz⟩ := uz
  refine ⟨(equal_iff h hp fx ju).symm.trans ((eq _).trans (equal_iff h hq fy jz)),?_⟩
  rintro b c ⟨o,ob,oc⟩
  exact (hit_iff h hp hr ob fx ju).symm.trans ((hit _).trans (hit_iff h hq ht oc fy jz))

end ZF.Compare

import ZF.MatchBoard

/-!
# Reading a decreasing family of boards from the comparison ladder

The set of boards is bounded independently of the arena histories.
The histories themselves only occur under existential quantifiers in
the Separation instance defining the family.
-/
namespace ZF.Compare
open Stage Clock Window Arena
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

def GoodAt (D E S P U A k l F G J L d X g f x b : M) :=
  ∃ v p q r t, Graph s f x v ∧ Together s d X g k l v p r q t ∧
    Board s D E S P U A k l F G J L p q r t b

variable {s} {D E S P F J G L d n U A I X O R T g k l f H N m : M}

theorem family (h : Models s) (oN : Omega s N) (hm : s.mem m N)
    (cl : Clock.Clock s N f) (hd : Num s d) (top : Graph s f m d)
    (a : Atlas s d n U A I X O R T g)
    (left : View s D E S U A I k F J) (right : View s D E P U A I l G L)
    (x : s.mem (initial s k) X) (y : s.mem (initial s l) X)
    (gh : Graph s g d H) (same : Same s H (initial s k) (initial s l)) :
    ∃ W, Play.Finite s D E S P m W := by
  obtain ⟨B,box⟩ := boards h D E S P U A k l F G J L
  obtain ⟨A',am⟩ := h.adjoin m m
  obtain ⟨J',jx⟩ := pairBox h A' B
  obtain ⟨W,c⟩ : ∃ W, ∀ z, s.mem z W ↔ s.mem z J' ∧
      ∃ u b, z = s.pair u b ∧ Up s m u ∧ s.mem b B ∧
        GoodAt s D E S P U A k l F G J L d X g f u b := by separate_fo h
  have iffW (u b : M) : Graph s W u b ↔ Up s m u ∧ s.mem b B ∧
      GoodAt s D E S P U A k l F G J L d X g f u b := by
    refine (c _).trans ⟨?_,fun e => ⟨jx _ _ (promote am e.1) e.2.1,u,b,rfl,e⟩⟩
    rintro ⟨_,v,t,eq,w⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact w
  refine ⟨W,?_,?_,?_⟩
  · obtain ⟨b,hb,fb⟩ := box s.zero s.zero s.zero s.zero
    exact ⟨b,(iffW _ _).mpr ⟨.inl rfl,hb,d,s.zero,s.zero,s.zero,s.zero,top,
      ⟨.inl rfl,s.zero,s.zero,H,room_init h hd,room_init h hd,x,y,gh,same⟩,fb⟩⟩
  · intro u b ub
    obtain ⟨um,_,_,_,_,_,_,_,w,fb⟩ := (iffW _ _).mp ub
    exact ⟨um,fb.valid h a w left right⟩
  · intro u v b i uv vb id'
    obtain ⟨vm,_,_,_,_,_,_,gy,w,fb⟩ := (iffW _ _).mp vb
    have nm := (oN _).mp hm
    have um := strip (numGood h nm).1 vm (succMem uv)
    obtain ⟨z,gz,step⟩ := cl.prev oN (numLt h nm um) uv gy
    obtain ⟨p,q,r,t,c,hc,w',fc,sub,ans⟩ := fb.round h hd a left right box w step id'
    exact ⟨c,(iffW _ _).mpr ⟨.inr um,hc,z,p,q,r,t,gz,w',fc⟩,sub,ans⟩

def Presents (s : Str M) (D E S P U A I k l : M) :=
  ∃ F J G L, View s D E S U A I k F J ∧ View s D E P U A I l G L

def Result (s : Str M) (m n U A I : M) :=
  ∃ a b c e, s.mem a b ∧ s.mem b c ∧ s.mem c e ∧ s.mem e n ∧
    ∀ D E S P, Presents s D E S P U A I (key s a b c) (key s b c e) →
    ∃ W, Play.Finite s D E S P m W

theorem result (h : Models s) (oN : Omega s N) (hm : s.mem m N)
    (cl : Clock.Clock s N f) (hd : Num s d) (top : Graph s f m d)
    (hn : Num s n) (play : Comparison s d n) (U A I : M) : Result s m n U A I := by
  obtain ⟨X,O,R,T,g,H,pos',start',obs,closed,moves',lad,gh,a,b,c,e,ab,bc,ce,en,same⟩ :=
    play U A I
  have atlas : Atlas s d n U A I X O R T g := ⟨pos',obs,closed,moves',lad⟩
  have cn := (numGood h hn).1 _ _ en ce
  have x := start' _ (show Index s n (key s a b c) from ⟨a,b,c,ab,bc,cn,rfl⟩)
  have y := start' _ (show Index s n (key s b c e) from ⟨b,c,e,bc,ce,en,rfl⟩)
  refine ⟨a,b,c,e,ab,bc,ce,en,?_⟩
  rintro D E S P ⟨F,J,G,L,left,right⟩
  exact family h oN hm cl hd top atlas left right x y gh same

end ZF.Compare

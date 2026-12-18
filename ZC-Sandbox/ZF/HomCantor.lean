import ZF.HomInj

/-!
# Equivariant Cantor–Bernstein inside ZC

Use the least subset of X containing X \\ K[Y] and closed under K ∘ F.
Its leastness is expressed by quantification over sets. Invariance follows
by pulling this subset back along a motion and applying leastness again.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 7000000
set_option maxRecDepth 26000
variable {M : Type} {s : Str M} {W T E X A Y B F K g k x y z : M}

/-- The existence of one automorphism supplies every vertex with a colour,
which suffices to make the diagonal an automorphism. -/
theorem Auto.unitComp (ag : Auto s W T E g) (h : Models s) (r : Reverse s g k) :
    ∃ p, Auto s W T E p ∧ Comp s g k p ∧ Fixes s p W := by
  obtain ⟨p,q,d⟩ := diagonal h W
  have fp : Fixes s p W := fun _ w => (d _ _).mpr ⟨w,rfl⟩
  refine ⟨p,⟨⟨q,?_,?_⟩,fun x w => ⟨x,fp _ w⟩,fun x w => ⟨x,fp _ w⟩⟩,?_,fp⟩
  · intro u v uv
    obtain ⟨wu,rfl⟩ := (d _ _).mp uv
    obtain ⟨m,um⟩ := ag.2.1 _ wu
    obtain ⟨_,_,_,_,_,_,_,n,_⟩ := ag.1.2.1 _ _ um
    exact ⟨_,_,_,_,_,_,_,n,n⟩
  · intro u v a b uv ab
    obtain rfl := ((d _ _).mp uv).2
    obtain rfl := ((d _ _).mp ab).2
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro u v a uv va
    exact (d _ _).mpr ⟨(ag.1.1.ends h uv).1,ag.inj uv ((r _ _).mp va)⟩

theorem Action.undo (ax : Action s W T E X A) (h : Models s)
    (ag : Auto s W T E g) (ak : Auto s W T E k) (r : Reverse s g k)
    (xx : s.mem x X) (u : Acts s A g x y) : Acts s A k y x := by
  obtain ⟨p,ap,c,fp⟩ := ag.unitComp h r
  obtain ⟨v,_,m⟩ := ax.hit ak (ax.mem ag xx u)
  have eq := ax.one ap xx (ax.2.1 _ _ _ ag ak ap c _ _ _ xx u m) (ax.2.2 _ ap fp _ xx)
  exact eq ▸ m

namespace CB

def Step (s : Str M) (X Y F K U x : M) :=
  ∀ y, s.mem y Y → Graph s K y x → ∃ a, s.mem a X ∧ s.mem a U ∧ Graph s F a y

def Ideal (s : Str M) (X Y F K U : M) :=
  ∀ x, s.mem x X → Step s X Y F K U x → s.mem x U

def Least (s : Str M) (X Y F K L : M) :=
  ∀ x, s.mem x L ↔ s.mem x X ∧ ∀ U, Ideal s X Y F K U → s.mem x U

def Piece (s : Str M) (F K L x y : M) :=
  (s.mem x L ∧ Graph s F x y) ∨ (¬s.mem x L ∧ Graph s K y x)

variable {L : M}

theorem ideal (l : Least s X Y F K L) : Ideal s X Y F K L := by
  intro x xx p
  refine (l _).mpr ⟨xx,fun U u => u _ xx ?_⟩
  intro y yy q
  obtain ⟨a,ax,al,v⟩ := p _ yy q
  exact ⟨a,ax,((l _).mp al).2 U u,v⟩

theorem pred (h : Models s) (l : Least s X Y F K L) (xl : s.mem x L) :
    Step s X Y F K L x := by
  obtain ⟨U,w⟩ : ∃ U, ∀ x, s.mem x U ↔ s.mem x L ∧ Step s X Y F K L x := by separate_fo h
  have a : Ideal s X Y F K U := by
    intro z zx t
    have m : Step s X Y F K L z := by
      intro y yy q
      obtain ⟨b,bx,bu,r⟩ := t _ yy q
      exact ⟨b,bx,((w _).mp bu).1,r⟩
    exact (w _).mpr ⟨ideal l _ zx m,m⟩
  exact ((w _).mp (((l _).mp xl).2 U a)).2

theorem next (j : EquiInj s W T E Y B X A K) (l : Least s X Y F K L)
    (xl : s.mem x L) (yy : s.mem y Y) (xy : Graph s F x y) (yz : Graph s K y z) :
    s.mem z L := by
  apply ideal l z (j.mem yy yz)
  intro v vy vz
  obtain rfl := j.2.1 _ _ _ yy vy yz vz
  exact ⟨x,((l _).mp xl).1,xl,xy⟩

theorem move (h : Models s) (ax : Action s W T E X A) (ay : Action s W T E Y B)
    (f : EquiInj s W T E X A Y B F) (j : EquiInj s W T E Y B X A K)
    (l : Least s X Y F K L) (ag : Auto s W T E g) (xl : s.mem x L)
    (a : Acts s A g x z) : s.mem z L := by
  obtain ⟨k,ak,r⟩ := ag.inverse h
  obtain ⟨U,w⟩ : ∃ U, ∀ x, s.mem x U ↔ s.mem x X ∧
      ∀ x', Acts s A g x x' → s.mem x' L := by separate_fo h
  have u : Ideal s X Y F K U := by
    intro i ix t
    refine (w _).mpr ⟨ix,?_⟩
    intro i' ii
    apply ideal l _ (ax.mem ag ix ii)
    intro y' yy' yi'
    obtain ⟨y,yy,y'y⟩ := ay.hit ak yy'
    have yi := j.2.2 _ _ _ _ _ ak yy' yi' y'y (ax.undo h ag ak r ix ii)
    obtain ⟨b,bx,bu,by'⟩ := t _ yy yi
    obtain ⟨c,cx,bc⟩ := ax.hit ag bx
    exact ⟨c,cx,((w _).mp bu).2 _ bc,
      f.2.2 _ _ _ _ _ ag bx by' bc (ay.undo h ak ag r.symm yy' y'y)⟩
  exact ((w _).mp (((l _).mp xl).2 U u)).2 _ a

theorem total (f : EquiInj s W T E X A Y B F) (l : Least s X Y F K L)
    (xx : s.mem x X) : ∃ y, s.mem y Y ∧ Piece s F K L x y := by
  by_cases xl : s.mem x L
  · obtain ⟨y,yy,m⟩ := f.hit xx
    exact ⟨y,yy,.inl ⟨xl,m⟩⟩
  · apply Classical.byContradiction
    intro fail
    exact xl (ideal l _ xx (fun y yy m => (fail ⟨y,yy,.inr ⟨xl,m⟩⟩).elim))

theorem one (f : EquiInj s W T E X A Y B F) (j : EquiInj s W T E Y B X A K)
    (xx : s.mem x X) (yy : s.mem y Y) (zy : s.mem z Y)
    (u : Piece s F K L x y) (v : Piece s F K L x z) : y = z := by
  rcases u with ⟨m,a⟩|⟨m,a⟩ <;> rcases v with ⟨n,b⟩|⟨n,b⟩
  · exact f.one xx a b
  · exact (n m).elim
  · exact (m n).elim
  · exact j.2.1 _ _ _ yy zy a b

theorem inj (f : EquiInj s W T E X A Y B F) (j : EquiInj s W T E Y B X A K)
    (l : Least s X Y F K L) (xx : s.mem x X) (zx : s.mem z X) (yy : s.mem y Y)
    (u : Piece s F K L x y) (v : Piece s F K L z y) : x = z := by
  rcases u with ⟨m,a⟩|⟨m,a⟩ <;> rcases v with ⟨n,b⟩|⟨n,b⟩
  · exact f.2.1 _ _ _ xx zx a b
  · exact (n (next j l m yy a b)).elim
  · exact (m (next j l n yy b a)).elim
  · exact j.one yy a b

theorem onto (h : Models s) (j : EquiInj s W T E Y B X A K)
    (l : Least s X Y F K L) (yy : s.mem y Y) : ∃ x, s.mem x X ∧ Piece s F K L x y := by
  obtain ⟨z,zx,m⟩ := j.hit yy
  by_cases zl : s.mem z L
  · obtain ⟨x,xx,xl,v⟩ := pred h l zl _ yy m
    exact ⟨x,xx,.inl ⟨xl,v⟩⟩
  · exact ⟨z,zx,.inr ⟨zl,m⟩⟩

end CB

open CB in
theorem cantor (h : Models s) (ax : Action s W T E X A) (ay : Action s W T E Y B)
    (f : EquiInj s W T E X A Y B F) (j : EquiInj s W T E Y B X A K) :
    ∃ J, EquiInj s W T E X A Y B J ∧ ∀ y, s.mem y Y → ∃ x, s.mem x X ∧ Graph s J x y := by
  obtain ⟨L,l⟩ : ∃ L, CB.Least s X Y F K L := by unfold CB.Least; separate_fo h
  obtain ⟨P,q⟩ := product h X Y
  obtain ⟨J,w⟩ : ∃ J, ∀ t, s.mem t J ↔ s.mem t P ∧
      ∃ x y, t = s.pair x y ∧ Piece s F K L x y := by separate_fo h
  have read (x y) : Graph s J x y ↔ s.mem x X ∧ s.mem y Y ∧ Piece s F K L x y := by
    constructor
    · intro m
      obtain ⟨v,a,b,e,r⟩ := (w _).mp m
      obtain ⟨i,j,ix,jy,d⟩ := (q _).mp v
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp d
      exact ⟨ix,jy,r⟩
    · rintro ⟨xx,yy,t⟩
      exact (w _).mpr ⟨(q _).mpr ⟨x,y,xx,yy,rfl⟩,x,y,rfl,t⟩
  refine ⟨J,⟨?_,?_,?_⟩,?_⟩
  · intro x xx
    obtain ⟨y,yy,p⟩ := CB.total f l xx
    refine ⟨y,yy,fun z => ⟨fun m => ?_,?_⟩⟩
    · obtain ⟨_,zy,t⟩ := (read _ _).mp m
      exact CB.one f j xx zy yy t p
    · rintro rfl
      exact (read _ _).mpr ⟨xx,yy,p⟩
  · intro x z y xx zx a b
    obtain ⟨_,yy,u⟩ := (read _ _).mp a
    exact CB.inj f j l xx zx yy u ((read _ _).mp b).2.2
  · intro g x x' y y' ag xx a u v
    obtain ⟨_,yy,p⟩ := (read _ _).mp a
    refine (read _ _).mpr ⟨ax.mem ag xx u,ay.mem ag yy v,?_⟩
    rcases p with ⟨xl,t⟩|⟨xl,t⟩
    · exact .inl ⟨CB.move h ax ay f j l ag xl u,f.2.2 _ _ _ _ _ ag xx t u v⟩
    · obtain ⟨k,ak,r⟩ := ag.inverse h
      exact .inr ⟨fun m => xl (CB.move h ax ay f j l ak m (ax.undo h ag ak r xx u)),
        j.2.2 _ _ _ _ _ ag yy t v u⟩
  · intro y yy
    obtain ⟨x,xx,t⟩ := CB.onto h j l yy
    exact ⟨x,xx,(read _ _).mpr ⟨xx,yy,t⟩⟩

end ZF.Hom

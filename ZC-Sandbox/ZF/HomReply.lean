import ZF.HomBase

/-!
# Simultaneous fresh images

Each missing vertex of the prescribed time has a finite set of matched
neighbours by the sparsity invariant. A fresh image can be created with
exactly their images as contacts. Use the source vertex itself as the
address tag. Thus any two replies to distinct requests are distinct, even
before selecting a single reply for each request.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
variable {M : Type} {s : Str M} {N C H W T E K R n m f x y u v i j k g : M}

def Before (s : Str M) (T f m : M) :=
  ∀ x y i c b X j d a Y, Graph s f x y →
    Node s T x i c b X → Node s T y j d a Y → s.mem i m ∧ s.mem j m

theorem reply (h : Models s) (hn : Omega s N) (t : Table s N C H W T)
    (edges : Edges s T K E) (compat : Compatible s K R)
    (part : Part s N W T E R n j f) (nk : s.mem k N) (bd : Before s T f k)
    (want : Wanted s C T R n f x) : ∃ y, s.mem y W ∧ Reply s T E R k f x y := by
  obtain ⟨⟨c,b,X,d,nx,hc,r⟩,free⟩ := want
  obtain ⟨L,fl,ml⟩ := part.2.2.1 _ _ _ _ _ nx (.inl rfl) free
  obtain ⟨B,fb,mb⟩ := finiteRange h fl
    (f := f) (fun a u v au av => (part.1.2.2 a u a v au av).1.mp rfl)
  obtain ⟨Y,hy⟩ : ∃ Y, ∀ v, s.mem v Y ↔ s.mem v B ∧
      ∃ u, Graph s f u v ∧ Graph s E x u := by separate_fo h
  have fy := subfinite h fb (fun z hz => ((hy z).mp hz).1)
  have yh : Sub s Y H := by
    intro v hv
    obtain ⟨u,uv,_⟩ := ((hy _).mp hv).2
    exact t.1 _ (part.1.1.ends h uv).2
  obtain ⟨y,ny⟩ := t.2.2.2.2 _ _ _ _ nk hc (t.1 _ (t.mem nx)) fy yh
  refine ⟨y,t.mem ny,⟨_,_,_,_,_,_,_,_,nx,ny,r⟩,⟨_,_,ny⟩,?_,?_⟩
  · intro u v uv
    obtain ⟨_,_,_,_,_,_,_,_,pu,pv,l⟩ := part.1.2.1 u v uv
    rw [edges.older h hn t ny pv (bd _ _ _ _ _ _ _ _ _ _ uv pu pv).2]
    constructor
    · intro xu
      exact ⟨(compat _ _ _ _ r l).mp ((edges.contact h t nx pu).mp xu).1,
        (hy _).mpr ⟨mb u v (ml _ _ uv xu) uv,u,uv,xu⟩⟩
    · rintro ⟨_,vm⟩
      obtain ⟨a,av,xa⟩ := ((hy _).mp vm).2
      exact (part.1.2.2 _ _ _ _ av uv).1.mpr rfl ▸ xa
  · intro z i e a Z pz lt yz
    obtain ⟨u,uz,_⟩ := ((hy _).mp ((edges.older h hn t ny pz lt).mp yz).2).2
    exact ⟨u,uz⟩

/-- A definable subset of a product supplies all possible choices. -/
def New (s : Str M) (C W T E R n k f g : M) :=
  Pairs s W g ∧
  (∀ x y, Graph s g x y → Wanted s C T R n f x ∧ Reply s T E R k f x y) ∧
  (∀ x y z, Graph s g x y → Graph s g x z → y = z) ∧
  (∀ x, Wanted s C T R n f x → ∃ y, Graph s g x y)

theorem pick (h : Models s) (hn : Omega s N) (t : Table s N C H W T)
    (edges : Edges s T K E) (compat : Compatible s K R)
    (part : Part s N W T E R n j f) (nk : s.mem k N) (bd : Before s T f k) :
    ∃ g, New s C W T E R n k f g := by
  obtain ⟨D,hD⟩ : ∃ D, ∀ x, s.mem x D ↔ s.mem x W ∧ Wanted s C T R n f x := by separate_fo h
  have wd (x) (w : Wanted s C T R n f x) : s.mem x D := by
    obtain ⟨_,_,_,_,nx,_⟩ := w.1
    exact (hD x).mpr ⟨t.mem nx,w⟩
  obtain ⟨B,hB⟩ := product h D W
  obtain ⟨A,hA⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z B ∧
      ∃ x y, z = s.pair x y ∧ Reply s T E R k f x y := by separate_fo h
  have tot : Codes.Total s D W A := by
    intro x hx
    obtain ⟨y,wy,xy⟩ := reply h hn t edges compat part nk bd ((hD x).mp hx).2
    exact ⟨y,wy,(hA _).mpr ⟨(hB _).mpr ⟨_,_,hx,wy,rfl⟩,x,y,rfl,xy⟩⟩
  obtain ⟨G,sel⟩ := Codes.select h tot
  have facts (x y) (xy : Graph s G x y) : s.mem x D ∧ Reply s T E R k f x y := by
    obtain ⟨⟨u,v,du,_,e⟩,m⟩ := sel.1 _ xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    obtain ⟨a,b,eq,r⟩ := ((hA _).mp m).2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨du,r⟩
  refine ⟨G,?_,fun x y xy => ⟨((hD _).mp (facts x y xy).1).2,(facts x y xy).2⟩,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,dx,wy,e⟩ := (sel.1 _ hz).1
    exact ⟨x,y,((hD _).mp dx).1,wy,e⟩
  · intro x y z xy xz
    obtain ⟨_,_,_,e⟩ := sel.2 x (facts _ _ xy).1
    exact ((e y).mp xy).trans ((e z).mp xz).symm
  · intro x wx
    obtain ⟨y,_,_,e⟩ := sel.2 x (wd _ wx)
    exact ⟨y,(e _).mpr rfl⟩

theorem New.left {c b X} (a : New s C W T E R n k f g) (t : Table s N C H W T)
    (xy : Graph s g x y) (nx : Node s T x i c b X) : i = n := by
  obtain ⟨_,_,_,_,nx',_⟩ := (a.2.1 x y xy).1.1
  exact (t.unique nx nx').1

theorem New.right {c b X} (a : New s C W T E R n k f g) (t : Table s N C H W T)
    (xy : Graph s g x y) (ny : Node s T y i c b X) : i = k := by
  obtain ⟨_,_,ny'⟩ := (a.2.1 x y xy).2.2.1
  exact (t.unique ny ny').1

theorem New.old (a : New s C W T E R n k f g) (mf : Match s W T E R f)
    (h : Models s) (bd : Before s T f k) (xy : Graph s g x y) (uv : Graph s f u v) :
    (x = u ↔ y = v) ∧ (Graph s E x u ↔ Graph s E y v) := by
  obtain ⟨⟨_,free⟩,_,⟨_,_,ny⟩,e,_⟩ := a.2.1 x y xy
  refine ⟨⟨fun p => (free ⟨v,p.symm ▸ uv⟩).elim,?_⟩,e u v uv⟩
  rintro rfl
  obtain ⟨_,_,_,_,_,_,_,_,nu,_⟩ := mf.2.1 u y uv
  exact (h.mem_irrefl k (bd _ _ _ _ _ _ _ _ _ _ uv nu ny).2).elim

theorem New.agree (a : New s C W T E R n k f g) (h : Models s)
    (t : Table s N C H W T) (edges : Edges s T K E)
    (xy : Graph s g x y) (uv : Graph s g u v) :
    (x = u ↔ y = v) ∧ (Graph s E x u ↔ Graph s E y v) := by
  obtain ⟨_,_,_,_,nx,_⟩ := (a.2.1 x y xy).1.1
  obtain ⟨_,_,_,_,nu,_⟩ := (a.2.1 u v uv).1.1
  obtain ⟨_,_,ny⟩ := (a.2.1 x y xy).2.2.1
  obtain ⟨_,_,nv⟩ := (a.2.1 u v uv).2.2.1
  refine ⟨⟨fun p => a.2.2.1 _ _ _ xy (p.symm ▸ uv),?_⟩,
    ⟨fun e => (edges.same h t nx nu e).elim,fun e => (edges.same h t ny nv e).elim⟩⟩
  rintro rfl
  exact (t.unique ny nv).2.2.1

theorem New.combined {F : M} (a : New s C W T E R n k f g) (mf : Match s W T E R f)
    (h : Models s) (t : Table s N C H W T) (edges : Edges s T K E)
    (sym : Symmetric s E) (bd : Before s T f k) (join : Join s f g F) :
    Match s W T E R F := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact ((join _).mp hz).elim (mf.1 _) (a.1 _)
  · intro u v uv
    exact ((join _).mp uv).elim (mf.2.1 _ _) (fun m => (a.2.1 _ _ m).2.1)
  · intro x y u v xy uv
    rcases (join _).mp xy with l|l <;> rcases (join _).mp uv with r|r
    · exact mf.2.2 _ _ _ _ l r
    · have e := a.old mf h bd r l
      exact ⟨⟨fun p => (e.1.mp p.symm).symm, fun p => (e.1.mpr p.symm).symm⟩,fun p => sym _ _ (e.2.mp (sym _ _ p)),
        fun p => sym _ _ (e.2.mpr (sym _ _ p))⟩
    · exact a.old mf h bd l r
    · exact a.agree h t edges l r

end ZF.Hom

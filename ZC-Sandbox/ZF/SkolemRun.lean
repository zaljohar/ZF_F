import ZF.SkolemBase

/-!
A replacement-free closure principle. Any relation that expands every finite
subset of a fixed carrier to another finite subset has a countable domain
cofinal in its own finite demands. Here "cofinal" means that every finite part
of the domain lies inside one requested expansion still in the domain.
-/
namespace ZF.Skolem
open Stage Codes Window
set_option maxHeartbeats 4000000
variable {M : Type} (s : Str M)

def TotalStep (D R : M) :=
  ∀ X, FinIn s D X → ∃ Y, FinIn s D Y ∧ Sub s X Y ∧ Graph s R X Y

def PairOf (N D x : M) :=
  ∃ X e, x = s.pair X e ∧ Maps s N D X e

def NextPair (R x y : M) :=
  ∃ X e Y f, x = s.pair X e ∧ y = s.pair Y f ∧ Sub s X Y ∧ Sub s e f ∧ Graph s R X Y

def At (p i X e : M) := Graph s p i (s.pair X e)

def RunHull (N D R p : M) :=
  (∀ i, s.mem i N → ∃ X e, Maps s N D X e ∧ ∀ u, Graph s p i u ↔ u = s.pair X e) ∧
  ∀ i j X e Y f, s.mem i N → Succ s i j → At s p i X e → At s p j Y f →
    Sub s X Y ∧ Sub s e f ∧ Graph s R X Y

def During (N p X e : M) := ∃ i, s.mem i N ∧ At s p i X e

def Enumerated (N D R A g : M) :=
  Sub s A D ∧ Emb s N A g ∧
  ∀ L, FinIn s A L → ∃ X Y, FinIn s D X ∧ FinIn s D Y ∧ Sub s L X ∧
    Sub s X Y ∧ Sub s Y A ∧ Graph s R X Y

def Closure :=
  ∀ N D R, Omega s N → TotalStep s D R → ∃ A g, Enumerated s N D R A g

variable {s} {N D R X Y e f p : M}

theorem space (h : Models s) (N D : M) : ∃ A, ∀ x, s.mem x A ↔ PairOf s N D x := by
  obtain ⟨P,hP⟩ := h.power D
  obtain ⟨T,hT⟩ := product h D N
  obtain ⟨Q,hQ⟩ := h.power T
  obtain ⟨V,hV⟩ := product h P Q
  obtain ⟨A,hA⟩ : ∃ A, ∀ x, s.mem x A ↔ s.mem x V ∧ PairOf s N D x := by separate_fo h
  refine ⟨A,fun x => (hA _).trans ⟨And.right,fun m => ⟨?_,m⟩⟩⟩
  obtain ⟨X,e,rfl,hx⟩ := m
  refine (hV _).mpr ⟨X,e,(hP _).mpr hx.1.2,(hQ _).mpr ?_,rfl⟩
  intro t ht
  obtain ⟨u,v,hu,hv,rfl⟩ := hx.2.2 t ht
  exact (hT _).mpr ⟨u,v,hx.1.2 _ hu,hv,rfl⟩

theorem run (h : Models s) (hn : Omega s N) (tr : TotalStep s D R) :
    ∃ p, RunHull s N D R p := by
  obtain ⟨A,hA⟩ := space h N D
  obtain ⟨L,hL⟩ := product h N A
  obtain ⟨T,hT⟩ := product h L A
  obtain ⟨U,hU⟩ : ∃ U, ∀ z, s.mem z U ↔ s.mem z T ∧
      ∃ i x y, z = s.pair (s.pair i x) y ∧ NextPair s R x y := by separate_fo h
  have total : ∀ i x, s.mem i N → s.mem x A → ∃ y, s.mem y A ∧ Run.Step s U i x y := by
    intro i x hi hx
    obtain ⟨B,b,rfl,hb⟩ := (hA _).mp hx
    obtain ⟨C,hc,bc,step⟩ := tr B hb.1
    obtain ⟨c,mc,de⟩ := extend h hn hb hc bc
    have hy := (hA _).mpr ⟨C,c,rfl,mc⟩
    exact ⟨_,hy,(hU _).mpr ⟨(hT _).mpr ⟨_,_,(hL _).mpr ⟨_,_,hi,hx,rfl⟩,hy,rfl⟩,
      i,_,_,rfl,B,b,C,c,rfl,rfl,bc,de,step⟩⟩
  obtain ⟨q,hq⟩ := Run.dc h N A U _ hn
    ((hA _).mpr ⟨_,_,rfl,emptyMaps h N D⟩) total
  refine ⟨q,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy,v⟩ := hq.2.1 i hi
    obtain ⟨B,g,rfl,r⟩ := (hA _).mp hy
    exact ⟨B,g,r,v⟩
  · intro i j B g C l hi ij ib jc
    obtain ⟨_,k,_,_,q',X',e',Y',f',rfl,rfl,r⟩ := (hU _).mp (hq.2.2.1 i j _ _ hi ij ib jc)
    obtain ⟨a,b⟩ := h.pair_inj.mp q'
    obtain ⟨_,t⟩ := h.pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp t
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp b
    exact r

theorem RunHull.maps (h : Models s) (r : RunHull s N D R p) (a : During s N p X e) : Maps s N D X e := by
  obtain ⟨i,hi,t⟩ := a
  obtain ⟨Y,f,m,v⟩ := r.1 i hi
  have eq := (v _).mp t
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact m

theorem RunHull.mono (h : Models s) (hn : Omega s N) (r : RunHull s N D R p)
    {j} (hj : s.mem j N) :
    ∀ i X e Y f, Up s j i → At s p i X e → At s p j Y f → Sub s X Y ∧ Sub s e f := by
  obtain ⟨B,w⟩ : ∃ B, ∀ j, s.mem j B ↔ s.mem j N ∧
      ∀ i X e Y f, Up s j i → At s p i X e → At s p j Y f → Sub s X Y ∧ Sub s e f := by
    separate_fo h
  have refl (k X e Y f) (hk : s.mem k N) (x : At s p k X e) (y : At s p k Y f) :
      Sub s X Y ∧ Sub s e f := by
    obtain ⟨_,_,_,ek⟩ := r.1 k hk
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (((ek _).mp x).trans ((ek _).mp y).symm)
    exact ⟨fun _ => id,fun _ => id⟩
  have ind : Ind s B := by
    constructor
    · have z := (hn _).mpr (numZero s)
      refine (w _).mpr ⟨z,?_⟩
      intro i X e Y f u x y
      rcases u with rfl|lt
      · exact refl _ _ _ _ _ z x y
      · exact (h.empty _ lt).elim
    intro k hk
    obtain ⟨nk,ih⟩ := (w _).mp hk
    obtain ⟨l,kl⟩ := h.adjoin k k
    have nl := (hn _).mpr (succNum h ((hn _).mp nk) kl)
    refine ⟨l,(w _).mpr ⟨nl,?_⟩,kl⟩
    intro i X e Y f u x y
    rcases u with rfl|lt
    · exact refl _ _ _ _ _ nl x y
    obtain ⟨Z,g,_,v⟩ := r.1 k nk
    have z := (v _).mpr rfl
    obtain ⟨a,b⟩ := ih i X e Z g ((kl i).mp lt).symm x z
    obtain ⟨c,d,_⟩ := r.2 k l Z g Y f nk kl z y
    exact ⟨fun t o => c _ (a t o),fun t o => d _ (b t o)⟩
  exact ((w j).mp (((hn j).mp hj) B ind)).2

theorem RunHull.directed (h : Models s) (hn : Omega s N) (r : RunHull s N D R p)
    (x : During s N p X e) (y : During s N p Y f) :
    ∃ Z g, During s N p Z g ∧ Sub s X Z ∧ Sub s Y Z ∧ Sub s e g ∧ Sub s f g := by
  obtain ⟨i,hi,xi⟩ := x
  obtain ⟨j,hj,yj⟩ := y
  rcases Window.compareNum h ((hn _).mp hi) ((hn _).mp hj) with le|lt
  · obtain ⟨u,v⟩ := r.mono h hn hi _ _ _ _ _ le yj xi
    exact ⟨X,e,⟨_,hi,xi⟩,fun _ => id,u,fun _ => id,v⟩
  · obtain ⟨u,v⟩ := r.mono h hn hj _ _ _ _ _ (.inr lt) xi yj
    exact ⟨Y,f,⟨_,hj,yj⟩,u,fun _ => id,v,fun _ => id⟩

theorem closure (h : Models s) : Closure s := by
  intro N D R hn tr
  obtain ⟨p,r⟩ := run h hn tr
  obtain ⟨A,hA⟩ : ∃ A, ∀ x, s.mem x A ↔ s.mem x D ∧
      ∃ X e, During s N p X e ∧ s.mem x X := by separate_fo h
  obtain ⟨V,hV⟩ := product h D N
  obtain ⟨g,hg⟩ : ∃ g, ∀ t, s.mem t g ↔ s.mem t V ∧
      ∃ X e, During s N p X e ∧ s.mem t e := by separate_fo h
  have reads (X e) (d : During s N p X e) (x) (hx : s.mem x X) (i) :
      Graph s g x i ↔ Graph s e x i := by
    have m := r.maps h d
    constructor
    · intro hi
      obtain ⟨_,Y,f,dy,hy⟩ := (hg _).mp hi
      obtain ⟨Z,j,dz,xz,_,ej,fj⟩ := r.directed h hn d dy
      obtain ⟨a,_,v⟩ := m.2.1.1 x hx
      obtain ⟨b,_,u⟩ := (r.maps h dz).2.1.1 x (xz _ hx)
      exact (v _).mpr (((u _).mp (fj _ hy)).trans ((u _).mp (ej _ ((v _).mpr rfl))).symm)
    · intro hi
      obtain ⟨a,ha,v⟩ := m.2.1.1 x hx
      obtain rfl := (v _).mp hi
      exact (hg _).mpr ⟨(hV _).mpr ⟨_,_,m.1.2 _ hx,ha,rfl⟩,X,e,d,hi⟩
  refine ⟨A,g,fun x hx => ((hA x).mp hx).1,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨_,X,e,d,a⟩ := (hA _).mp hx
    obtain ⟨i,hi,v⟩ := (r.maps h d).2.1.1 x a
    exact ⟨i,hi,fun j => (reads _ _ d _ a j).trans (v j)⟩
  · intro x y i hx hy ix iy
    obtain ⟨_,X,e,d,a⟩ := (hA _).mp hx
    obtain ⟨_,Y,f,u,b⟩ := (hA _).mp hy
    obtain ⟨Z,v,t,xz,yz,_,_⟩ := r.directed h hn d u
    exact (r.maps h t).2.1.2 x y i (xz _ a) (yz _ b)
      ((reads _ _ t _ (xz _ a) _).mp ix) ((reads _ _ t _ (yz _ b) _).mp iy)
  intro L fl
  obtain ⟨B,hB⟩ := h.power L
  obtain ⟨U,hU⟩ : ∃ U, ∀ q, s.mem q U ↔ s.mem q B ∧
      ∃ X e, During s N p X e ∧ Sub s q X := by separate_fo h
  have z : s.mem s.zero U := by
    have nz := (hn _).mpr (numZero s)
    obtain ⟨X,e,_,v⟩ := r.1 _ nz
    exact (hU _).mpr ⟨(hB _).mpr (emptySub h _),X,e,⟨_,nz,(v _).mpr rfl⟩,emptySub h _⟩
  have step : ClosedUnder s L U := by
    intro q x t hq hx a
    obtain ⟨b,X,e,d,qx⟩ := (hU _).mp hq
    obtain ⟨_,Y,f,u,xy⟩ := (hA _).mp (fl.2 _ hx)
    obtain ⟨Z,v,w,xz,yz,_,_⟩ := r.directed h hn d u
    exact (hU _).mpr ⟨(hB _).mpr (sub_add ((hB _).mp b) hx a),Z,v,w,
      sub_add (fun _ k => xz _ (qx _ k)) (yz _ xy) a⟩
  obtain ⟨_,X,e,⟨i,hi,ix⟩,lx⟩ := (hU _).mp (fl.1 U z step)
  obtain ⟨j,ij⟩ := h.adjoin i i
  have hj := (hn _).mpr (succNum h ((hn _).mp hi) ij)
  obtain ⟨Y,f,my,v⟩ := r.1 _ hj
  have jy := (v _).mpr rfl
  obtain ⟨xy,_,st⟩ := r.2 _ _ _ _ _ _ hi ij ix jy
  exact ⟨X,Y,(r.maps h ⟨i,hi,ix⟩).1,my.1,lx,xy,
    fun y hy => (hA _).mpr ⟨my.1.2 _ hy,Y,f,⟨j,hj,jy⟩,hy⟩,st⟩

end ZF.Skolem

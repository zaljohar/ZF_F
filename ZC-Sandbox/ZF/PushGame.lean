import ZF.PushFrame
import ZF.SkolemBase

/-!
# Bounded images of game tables

All target boards are subsets of the same set of twice-tagged pairs of
naturals. Irrelevant values of a source relation outside its domain are
discarded. No uniform bound on the original board tables is assumed.
-/
namespace ZF.Relabel
open Stage Inc Play Codes
variable {M : Type} (s : Str M)

def Tag (t : M) := t = s.zero ∨ t = s.pair s.zero s.zero
def Box (N L : M) := ∀ z, s.mem z L ↔
  ∃ t x y, Tag s t ∧ s.mem x N ∧ s.mem y N ∧ z = s.pair t (s.pair x y)
def Push (D e b c : M) := ∀ z, s.mem z c ↔
  ∃ t x y u v, Tag s t ∧ s.mem x D ∧ s.mem y D ∧ Graph s e x u ∧ Graph s e y v ∧
    s.mem (s.pair t (s.pair x y)) b ∧ z = s.pair t (s.pair u v)

variable {s} {D E S P U F N L e b c d a W n : M} {f : M → M}

theorem box (h : Models s) (N : M) : ∃ L, Box s N L := by
  obtain ⟨T,g⟩ := h.pairing s.zero (s.pair s.zero s.zero)
  obtain ⟨R,r⟩ := product h N N
  obtain ⟨V,v⟩ := product h T R
  refine ⟨V,fun z => (v z).trans ?_⟩
  constructor
  · rintro ⟨t,u,ht,hu,rfl⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := (r u).mp hu
    exact ⟨t,x,y,(g t).mp ht,hx,hy,rfl⟩
  · rintro ⟨t,x,y,ht,hx,hy,rfl⟩
    exact ⟨t,_,(g t).mpr ht,(r _).mpr ⟨x,y,hx,hy,rfl⟩,rfl⟩

structure Realizes (s : Str M) (N D e : M) (f : M → M) : Prop where
  num : ∀ {x}, s.mem x D → s.mem (f x) N
  val : ∀ {x}, s.mem x D → ∀ y, Graph s e x y ↔ y = f x
  inj : ∀ {x y}, s.mem x D → s.mem y D → f x = f y → x = y

theorem realize (em : Skolem.Emb s N D e) : ∃ f, Realizes s N D e f := by
  have ex (x : M) : ∃ i, s.mem x D → s.mem i N ∧ ∀ j, Graph s e x j ↔ j = i := by
    by_cases hx : s.mem x D
    · obtain ⟨i,hi⟩ := em.1 x hx
      exact ⟨i,fun _ => hi⟩
    · exact ⟨s.zero,fun a => (hx a).elim⟩
  obtain ⟨g,r⟩ := Classical.axiomOfChoice ex
  refine ⟨g,⟨fun {x} hx => (r x hx).1,fun {x} hx => (r x hx).2,?_⟩⟩
  intro x y hx hy eq
  exact em.2 x y _ hx hy (((r x hx).2 _).mpr rfl) (((r y hy).2 _).mpr eq)

namespace Realizes
variable (r : Realizes s N D e f)
include r

theorem carrier (h : Models s) (E : M) :
    ∃ U F, Iso s D E U F f ∧ (∀ x, s.mem x U → s.mem x N) ∧
      ∀ z, s.mem z F → InProduct s N N z := by
  obtain ⟨U,u⟩ : ∃ U, ∀ x, s.mem x U ↔ s.mem x N ∧
      ∃ y, s.mem y D ∧ Graph s e y x := by separate_fo h
  obtain ⟨R,p⟩ := product h N N
  obtain ⟨F,g⟩ : ∃ F, ∀ z, s.mem z F ↔ s.mem z R ∧
    ∃ x y a b, s.mem x D ∧ s.mem y D ∧ Graph s e x a ∧ Graph s e y b ∧
      Graph s E x y ∧ z = s.pair a b := by separate_fo h
  refine ⟨U,F,⟨fun {x} hx => (u _).mpr ⟨r.num hx,x,hx,(r.val hx _).mpr rfl⟩,?_,
    fun hx hy => ⟨r.inj hx hy,congrArg f⟩,?_⟩,fun x hx => ((u _).mp hx).1,
    fun z hz => (p _).mp ((g _).mp hz).1⟩
  · intro y hy
    obtain ⟨_,x,hx,xy⟩ := (u y).mp hy
    exact ⟨x,hx,((r.val hx _).mp xy).symm⟩
  · intro x y hx hy
    constructor
    · intro ex
      obtain ⟨_,a,b,j,k,ha,hb,aj,bk,t,eq⟩ := (g _).mp ex
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      obtain rfl := r.inj hx ha ((r.val ha _).mp aj)
      obtain rfl := r.inj hy hb ((r.val hb _).mp bk)
      exact t
    · intro ex
      exact (g _).mpr ⟨(p _).mpr ⟨_,_,r.num hx,r.num hy,rfl⟩,x,y,_,_,hx,hy,
        (r.val hx _).mpr rfl,(r.val hy _).mpr rfl,ex,rfl⟩

theorem push (h : Models s) (q : Box s N L) (b : M) :
    ∃ c, Push s D e b c ∧ ∀ z, s.mem z c → s.mem z L := by
  obtain ⟨c,g⟩ : ∃ c, ∀ z, s.mem z c ↔ s.mem z L ∧
    ∃ t x y u v, Tag s t ∧ s.mem x D ∧ s.mem y D ∧ Graph s e x u ∧ Graph s e y v ∧
      s.mem (s.pair t (s.pair x y)) b ∧ z = s.pair t (s.pair u v) := by separate_fo h
  refine ⟨c,fun z => (g _).trans ⟨And.right,fun w => ⟨?_,w⟩⟩,fun z m => ((g z).mp m).1⟩
  obtain ⟨t,x,y,u,v,ht,hx,hy,xu,yv,_,eq⟩ := w
  rw [(r.val hx _).mp xu,(r.val hy _).mp yv] at eq
  exact (q z).mpr ⟨t,_,_,ht,r.num hx,r.num hy,eq⟩

theorem unpack (h : Models s) (p : Push s D e b c) {u v t}
    (m : s.mem (s.pair t (s.pair u v)) c) :
    ∃ x y, s.mem x D ∧ s.mem y D ∧ s.mem (s.pair t (s.pair x y)) b ∧ f x = u ∧ f y = v := by
  obtain ⟨j,x,y,k,l,_,hx,hy,xk,yl,m',eq⟩ := (p _).mp m
  obtain ⟨rfl,a⟩ := h.pair_inj.mp eq
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp a
  exact ⟨x,y,hx,hy,m',((r.val hx _).mp xk).symm,((r.val hy _).mp yl).symm⟩

theorem pack (p : Push s D e b c) {t x y} (ht : Tag s t) (hx : s.mem x D)
    (hy : s.mem y D) (m : s.mem (s.pair t (s.pair x y)) b) :
    s.mem (s.pair t (s.pair (f x) (f y))) c :=
  (p _).mpr ⟨t,x,y,_,_,ht,hx,hy,(r.val hx _).mpr rfl,(r.val hy _).mpr rfl,m,rfl⟩

theorem valid (h : Models s) (i : Iso s D E U F f) (hs : s.mem S D) (hp : s.mem P D)
    (p : Push s D e b c) (vb : Valid s D E S P b) : Valid s U F (f S) (f P) c := by
  refine ⟨?_,?_,?_⟩
  · intro x y m
    obtain ⟨u,v,_,_,m',rfl,rfl⟩ := r.unpack h p m
    exact ⟨i.onMap (vb.1 u v m').1 hs,i.onMap (vb.1 u v m').2 hp⟩
  · intro x y a b' m l
    obtain ⟨u,v,hu,hv,m',rfl,rfl⟩ := r.unpack h p m
    obtain ⟨j,k,hj,hk,l',rfl,rfl⟩ := r.unpack h p l
    exact (i.eq hu hj).trans ((vb.2.1 _ _ _ _ m' l').trans (i.eq hv hk).symm)
  · intro R Q x y a b' j m l
    obtain ⟨g,t,hg,ht,j',rfl,rfl⟩ := r.unpack h p j
    obtain ⟨u,v,hu,hv,m',rfl,rfl⟩ := r.unpack h p m
    obtain ⟨c',k,hc,hk,l',rfl,rfl⟩ := r.unpack h p l
    exact (i.edge hg hu hc).trans ((vb.2.2 _ _ _ _ _ _ j' m' l').trans (i.edge ht hv hk).symm)

theorem answers (i : Iso s D E U F f) (hs : s.mem S D) (hp : s.mem P D)
    (p : Push s D e b c) (vb : Valid s D E S P b) {x} (hx : s.mem x D)
    (ab : Answers s D E S P b x) : Answers s U F (f S) (f P) c (f x) := by
  obtain ⟨a1,a2,⟨y,hy,xy⟩,⟨z,hz,zx⟩⟩ := ab
  refine ⟨?_,?_,⟨_,i.go hy,r.pack p (.inr rfl) hx hy xy⟩,
    ⟨_,i.go hz,r.pack p (.inr rfl) hz hx zx⟩⟩
  · intro m
    obtain ⟨u,mu⟩ := a1 ⟨hx,(i.test hx hs).mp m.2⟩
    exact ⟨_,r.pack p (.inl rfl) hx (vb.1 _ _ mu).2.1 mu⟩
  · intro m
    obtain ⟨u,mu⟩ := a2 ⟨hx,(i.test hx hp).mp m.2⟩
    exact ⟨_,r.pack p (.inl rfl) (vb.1 _ _ mu).1.1 hx mu⟩

theorem game (h : Models s) (oN : Omega s N) (nn : s.mem n N)
    (q : Box s N L) (i : Iso s D E U F f) (hs : s.mem S D) (hp : s.mem P D)
    (fin : Play.Finite s D E S P n W) {B} (pow : Power s L B) :
    ∃ V, Play.Finite s U F (f S) (f P) n V ∧ ∀ z, s.mem z V → InProduct s N B z := by
  obtain ⟨R,g⟩ := product h N B
  obtain ⟨V,v⟩ : ∃ V, ∀ z, s.mem z V ↔ s.mem z R ∧
      ∃ k b c, z = s.pair k c ∧ Graph s W k b ∧ Push s D e b c := by separate_fo h
  have read {k c} (m : Graph s V k c) : ∃ b, Graph s W k b ∧ Push s D e b c := by
    obtain ⟨_,j,b,c',eq,bj,p⟩ := (v _).mp m
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨b,bj,p⟩
  have write {k b} (m : Graph s W k b) :
      ∃ c, Graph s V k c ∧ Push s D e b c := by
    have kn : s.mem k N := by
      rcases (fin.2.1 _ _ m).1 with rfl|lt
      · exact nn
      · exact (oN k).mpr (numLt h ((oN _).mp nn) lt)
    obtain ⟨c,p,u⟩ := r.push h q b
    exact ⟨c,(v _).mpr ⟨(g _).mpr ⟨k,c,kn,(pow c).mpr u,rfl⟩,k,b,c,rfl,m,p⟩,p⟩
  refine ⟨V,⟨?_,?_,?_⟩,fun z m => (g _).mp ((v _).mp m).1⟩
  · obtain ⟨b,m⟩ := fin.1
    obtain ⟨c,cm,_⟩ := write m
    exact ⟨c,cm⟩
  · intro k c m
    obtain ⟨b,bm,p⟩ := read m
    obtain ⟨up,vb⟩ := fin.2.1 _ _ bm
    exact ⟨up,r.valid h i hs hp p vb⟩
  · intro k l c x kl m hx
    obtain ⟨b,bm,p⟩ := read m
    obtain ⟨y,hy,rfl⟩ := i.onto x hx
    obtain ⟨d,dm,sb,ad⟩ := fin.2.2 k l b y kl bm hy
    obtain ⟨a,am,pa⟩ := write dm
    refine ⟨a,am,?_,r.answers i hs hp pa (fin.2.1 _ _ dm).2 hy ad⟩
    intro z hz
    obtain ⟨t,j,u,w,l',ht,hj,hu,jw,ul,mz,eq⟩ := (p _).mp hz
    exact (pa _).mpr ⟨t,j,u,w,l',ht,hj,hu,jw,ul,sb _ mz,eq⟩

end Realizes
end ZF.Relabel

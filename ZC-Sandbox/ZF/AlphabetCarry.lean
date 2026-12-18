import ZF.RecordChart
import ZF.RecordAction

/-!
# Invariance of labelled descriptions under automorphisms

The old labels can be reused. Only the vertices attached to them are
changed. The same movement carries the support and the set of names.
-/
namespace ZF.Record
open Stage Window Codes Hom
variable {M : Type} {s : Str M} {N V T E e x t c g l r q a C H W k d y w w' j : M}

theorem Printed.change (p : Printed s w a j e) (ak : Auto s W T E k)
    (mw : WordMove s k w w') (me : WordMove s k e d) : Printed s w' a j d := by
  constructor
  · intro i u di
    obtain ⟨v,vu,ei⟩ := me.2 _ _ di
    obtain ⟨z,wv,pz⟩ := p.1 _ _ ei
    obtain ⟨b,vb,wb⟩ := mw.1 _ _ wv
    obtain rfl := ak.one vu vb
    exact ⟨z,wb,pz⟩
  · intro i z pz
    obtain ⟨v,wv,ei⟩ := p.2 _ _ pz
    obtain ⟨u,vu,wu⟩ := mw.1 _ _ wv
    obtain ⟨b,vb,db⟩ := me.1 _ _ ei
    obtain rfl := ak.one vu vb
    exact ⟨u,wu,db⟩

theorem Chart.change (b : Chart s N V T E e x t c g l r q a) (h : Models s)
    (tb : Ray.Table s N C H W T) (iv : Invariant s W T E V)
    (ak : Auto s W T E k) (we : WordMove s k e d) (act : Move s k x y) :
    Chart s N V T E d y t c g l r q a := by
  obtain ⟨A,w,D,rfl,fd,ww,inj,sh,edges,over,read,back⟩ := b
  obtain ⟨t',A',B,eq,rfl,mv⟩ := act
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  obtain ⟨w',ww',mw⟩ := ww.image h (maps iv ak) (fun _ => id) (maps iv ak).2.1
  refine ⟨B,w',D,rfl,fd,ww',?_,?_,?_,?_,?_,?_⟩
  · intro i j v iv jv
    obtain ⟨x,xv,ix⟩ := mw.2 _ _ iv
    obtain ⟨y,yv,jy⟩ := mw.2 _ _ jv
    obtain rfl := ak.inj xv yv
    exact inj _ _ _ ix jy
  · intro i u
    apply (sh i u).trans
    constructor
    · rintro ⟨x,ix,_,_,_,nx⟩
      obtain ⟨y,xy,iy⟩ := mw.1 _ _ ix
      obtain ⟨_,_,_,_,_,_,_,nx',ny⟩ := ak.1.2.1 _ _ xy
      obtain rfl := (tb.unique nx nx').2.1
      exact ⟨y,iy,_,_,_,ny⟩
    · rintro ⟨y,iy,_,_,_,ny⟩
      obtain ⟨x,xy,ix⟩ := mw.2 _ _ iy
      obtain ⟨_,_,_,_,_,_,_,nx,ny'⟩ := ak.1.2.1 _ _ xy
      obtain rfl := (tb.unique ny ny').2.1
      exact ⟨x,ix,_,_,_,nx⟩
  · intro i j u v iu jv
    obtain ⟨x,xu,ix⟩ := mw.2 _ _ iu
    obtain ⟨y,yv,jy⟩ := mw.2 _ _ jv
    exact (edges _ _ _ _ ix jy).trans (ak.1.2.2 _ _ _ _ xu yv).2
  · intro i j u v iu jv
    obtain ⟨x,xu,ix⟩ := mw.2 _ _ iu
    obtain ⟨y,yv,jy⟩ := we.2 _ _ jv
    obtain ⟨l',r'⟩ := over _ _ _ _ ix jy
    obtain ⟨eq,edge⟩ := ak.1.2.2 _ _ _ _ xu yv
    exact ⟨l'.trans eq,r'.trans edge⟩
  · intro z hz
    obtain ⟨p,hp,m⟩ := mv.2 _ hz
    obtain ⟨j,hj,pr⟩ := read _ hp
    exact ⟨j,hj,pr.change ak mw m⟩
  · intro j hj
    obtain ⟨p,hp,pr⟩ := back _ hj
    obtain ⟨z,hz,m⟩ := mv.1 _ hp
    exact ⟨z,hz,pr.change ak mw m⟩

end ZF.Record

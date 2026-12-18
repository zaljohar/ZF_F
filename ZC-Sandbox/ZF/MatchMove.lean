import ZF.MatchView

/-! One matched move decreases the internal budget by one. -/
namespace ZF.Compare
open Stage Clock Window Arena
set_option maxHeartbeats 1500000
variable {M : Type} {s : Str M} {D E S P F J G L d n U A I X O R T g k l v u p r q t i j H : M}

theorem replies (h : Models s) (hd : Num s d) (a : Atlas s d n U A I X O R T g)
    {x y} (hx : s.mem x X) (hy : s.mem y X) (uv : Succ s u v) (vd : Up s d v)
    (gv : Graph s g v H) (same : Same s H x y) :
    ∃ K, Graph s g u K ∧
      (∀ x', PointMove s d U x x' → ∃ y', PointMove s d U y y' ∧ Same s K x' y') ∧
      (∀ x', CodeMove s d A x x' → ∃ y', CodeMove s d A y y' ∧ Same s K x' y') := by
  have ud := strip (numGood h hd).1 vd (succMem uv)
  have ladder := a.2.2.2.2
  obtain ⟨K,gk,_⟩ := ladder.1 u (.inr ud)
  obtain ⟨toP,_,toR,_⟩ := ladder.2.2 _ _ _ _ _ _ ud uv gk gv hx hy same
  refine ⟨K,gk,?_,?_⟩
  · intro x' step
    have hx' := a.2.2.1 _ _ hx (.inl step)
    obtain ⟨y',hy',m,m'⟩ := toP _ hx' ((a.2.2.2.1.1 _ _ hx hx').mpr step)
    exact ⟨y',(a.2.2.2.1.1 _ _ hy hy').mp m,m'⟩
  · intro x' step
    have hx' := a.2.2.1 _ _ hx (.inr step)
    obtain ⟨y',hy',m,m'⟩ := toR _ hx' ((a.2.2.2.1.2 _ _ hx hx').mpr step)
    exact ⟨y',(a.2.2.2.1.2 _ _ hy hy').mp m,m'⟩

theorem point_step (h : Models s) (view : View s D E S U A I k F J) (x p i : M) :
    ∃ p', (p' = p ∨ ∃ z, Graph s U k z ∧ AddOne s p (s.pair i z) p') ∧
      Play.Sub s p p' ∧ (Inc.On s D E S x → ∃ z, Point s D E S U k F x z ∧ Graph s p' i z) := by
  by_cases hx : Inc.On s D E S x
  · obtain ⟨z,e⟩ := view.1 x hx
    obtain ⟨p',g⟩ := h.adjoin p (s.pair i z)
    exact ⟨p',.inr ⟨z,e.2.1,g⟩,fun a ha => (g _).mpr (.inl ha),
      fun _ => ⟨z,e,(g _).mpr (.inr rfl)⟩⟩
  · exact ⟨p,.inl rfl,fun _ => id,fun e => (hx e).elim⟩

theorem Together.leftPoint (h : Models s) (hd : Num s d) (a : Atlas s d n U A I X O R T g)
    (w : Together s d X g k l v p r q t)
    (left : View s D E S U A I k F J) (right : View s D E P U A I l G L)
    (uv : Succ s u v) (x : M) :
    ∃ p' q', Together s d X g k l u p' r q' t ∧ Play.Sub s p p' ∧ Play.Sub s q q' ∧
      (Inc.On s D E S x → ∃ y z z',
        Point s D E S U k F x z ∧ Point s D E P U l G y z' ∧ Played s p' q' z z') := by
  obtain ⟨vd,i,j,H,ri,rj,hx,hy,gv,same⟩ := w
  have nv := vd.elim (fun e => e.symm ▸ hd) (numLt h hd)
  obtain ⟨id',i',ii',ri'⟩ := ri.advance h hd nv uv
  obtain ⟨p',move,sub,used⟩ := point_step h left x p i
  have m : PointMove s d U (pos s k i p j r) (pos s k i' p' j r) :=
    ⟨k,i,p,j,r,i',p',rfl,rfl,id',ii',move⟩
  have hx' := a.2.2.1 _ _ hx (.inl m)
  obtain ⟨K,gk,matchP,_⟩ := replies h hd a hx hy uv vd gv same
  obtain ⟨y,m',same'⟩ := matchP _ m
  have hy' := a.2.2.1 _ _ hy (.inl m')
  obtain ⟨_,_,_,_,_,l',q',e,rfl,_,il,act⟩ := m'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := pos_inj h e
  obtain rfl := succEq h ii' il
  have sub' : Play.Sub s q q' := by
    rcases act with rfl|⟨_,_,add⟩
    · exact fun _ => id
    · exact fun _ m => (add _).mpr (.inl m)
  refine ⟨p',q',⟨.inr (strip (numGood h hd).1 vd (succMem uv)),
    i',j,K,ri',rj.idle uv,hx',hy',gk,same'⟩,sub,sub',?_⟩
  intro onS
  obtain ⟨z,zp,pz⟩ := used onS
  obtain ⟨z',qz⟩ := ((read h a hx' hy' gk same').1 i).mp ⟨z,pz⟩
  obtain ⟨u',image⟩ := right.2.1 _ (atKey h (parts h a hy').1 qz)
  exact ⟨u',z,z',zp,image,i,pz,qz⟩

theorem Together.leftCode (h : Models s) (hd : Num s d) (a : Atlas s d n U A I X O R T g)
    (w : Together s d X g k l v p r q t)
    (left : View s D E S U A I k F J) (right : View s D E P U A I l G L)
    (uv : Succ s u v) {x : M} (nx : s.mem x D) :
    ∃ r' t', Together s d X g k l u p r' q t' ∧ Play.Sub s r r' ∧ Play.Sub s t t' ∧
      ∃ y z z', Code s D A k J x z ∧ Code s D A l L y z' ∧ Played s r' t' z z' := by
  obtain ⟨vd,i,j,H,ri,rj,hx,hy,gv,same⟩ := w
  have nv := vd.elim (fun e => e.symm ▸ hd) (numLt h hd)
  obtain ⟨jd,j',jj',rj'⟩ := rj.advance h hd nv uv
  obtain ⟨z,zp⟩ := left.2.2.2.1 _ nx
  obtain ⟨r',add⟩ := h.adjoin r (s.pair j z)
  have m : CodeMove s d A (pos s k i p j r) (pos s k i p j' r') :=
    ⟨k,i,p,j,r,j',r',rfl,rfl,jd,jj',z,zp.2.1,add⟩
  have hx' := a.2.2.1 _ _ hx (.inr m)
  obtain ⟨K,gk,_,matchC⟩ := replies h hd a hx hy uv vd gv same
  obtain ⟨y,m',same'⟩ := matchC _ m
  have hy' := a.2.2.1 _ _ hy (.inr m')
  obtain ⟨_,_,_,_,_,l',t',e,rfl,_,jl,z',hz,act⟩ := m'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := pos_inj h e
  obtain rfl := succEq h jj' jl
  obtain ⟨w,image⟩ := right.2.2.2.2.1 _ hz
  exact ⟨r',t',⟨.inr (strip (numGood h hd).1 vd (succMem uv)),
    i,j',K,ri.idle uv,rj',hx',hy',gk,same'⟩,
    fun _ m => (add _).mpr (.inl m),fun _ m => (act _).mpr (.inl m),
    w,z,z',zp,image,j,(add _).mpr (.inr rfl),(act _).mpr (.inr rfl)⟩

theorem Played.transport {p' q' x y} (m : Played s p q x y)
    (a : Play.Sub s p p') (b : Play.Sub s q q') : Played s p' q' x y := by
  obtain ⟨i,ix,iy⟩ := m
  exact ⟨i,a _ ix,b _ iy⟩

theorem Played.symm {x y} (m : Played s p q x y) : Played s q p y x := by
  obtain ⟨i,ix,iy⟩ := m
  exact ⟨i,iy,ix⟩

end ZF.Compare

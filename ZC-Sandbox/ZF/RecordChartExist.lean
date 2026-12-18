import ZF.RecordChart

/-! Internal construction of a finite chart. A bijection indexes the vertices
mentioned in all names, and another indexes the names themselves. -/
namespace ZF.Record
open Stage Window Codes Hom Ray
set_option maxHeartbeats 9000000
set_option maxRecDepth 36000
variable {M : Type} {s : Str M} {N C H W V U T P e x I D D' L L' w A : M}

theorem Names.finite (n : Names s N V A) (h : Models s) : KFinite s A := by
  obtain ⟨D,L,d,l,f⟩ := n
  obtain ⟨B,b⟩ := product h D L
  obtain ⟨Q,q⟩ := h.power B
  apply subsetFin h (powerFin h (productFin h d.1 l.1 b) q)
  exact fun _ a => (q _).mpr (fun _ t => (b _).mpr ((f _ a).1 _ t))

namespace Build

theorem compare (h : Models s) (d : Small s N D) (d' : Small s N D')
    (a : Word s D L w) (b : Word s D' L' e) (R : M → M → Prop)
    (sep : ∀ Z, ∃ g, ∀ t, s.mem t g ↔ s.mem t Z ∧
      ∃ i j x y, t = s.pair i j ∧ Graph s w i x ∧ Graph s e j y ∧ R x y) :
    ∃ g, (KFinite s g ∧ ∀ t, s.mem t g → InProduct s N N t) ∧
      ∀ i j x y, Graph s w i x → Graph s e j y → (Graph s g i j ↔ R x y) := by
  obtain ⟨Z,z⟩ := product h D D'
  obtain ⟨g,f⟩ := sep Z
  refine ⟨g,⟨subsetFin h (productFin h d.1 d'.1 z) (fun _ m => ((f _).mp m).1),?_⟩,?_⟩
  · intro t ht
    obtain ⟨i,j,u,v,q⟩ := (z _).mp ((f _).mp ht).1
    exact ⟨i,j,d.2 _ u,d'.2 _ v,q⟩
  · intro i j x y ix jy
    refine (f _).trans ⟨?_,fun r => ⟨(z _).mpr
      ⟨_,_,(a.ends h ix).1,(b.ends h jy).1,rfl⟩,i,j,x,y,rfl,ix,jy,r⟩⟩
    rintro ⟨_,k,l,u,v,p,ku,lv,r⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp p
    obtain rfl := a.2 _ _ _ ix ku
    obtain rfl := b.2 _ _ _ jy lv
    exact r

theorem table (h : Models s) (tb : Table s N C H W T)
    (colors : Colors s T V P) (d : Small s N D) (a : Word s D V w) :
    ∃ c, (KFinite s c ∧ ∀ z, s.mem z c → InProduct s N P z) ∧
      ∀ i u, Graph s c i u ↔ ∃ x, Graph s w i x ∧ Shade s T x u := by
  obtain ⟨Z,z⟩ := product h D P
  obtain ⟨c,f⟩ : ∃ c, ∀ t, s.mem t c ↔ s.mem t Z ∧
      ∃ i u x, t = s.pair i u ∧ Graph s w i x ∧ Shade s T x u := by separate_fo h
  have read (i u) : Graph s c i u ↔ ∃ x, Graph s w i x ∧ Shade s T x u := by
    refine (f _).trans ⟨?_,?_⟩
    · rintro ⟨_,j,v,x,q,r⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp q
      exact ⟨x,r⟩
    · rintro ⟨x,ix,sh⟩
      obtain ⟨id',xv⟩ := a.ends h ix
      exact ⟨(z _).mpr ⟨i,u,id',colors _ _ xv sh,rfl⟩,i,u,x,rfl,ix,sh⟩
  have one (i u v) (iu : Graph s c i u) (iv : Graph s c i v) : u = v := by
    obtain ⟨x,ix,_,_,_,sx⟩ := (read _ _).mp iu
    obtain ⟨y,iy,_,_,_,sy⟩ := (read _ _).mp iv
    obtain rfl := a.2 _ _ _ ix iy
    exact (tb.unique sx sy).2.1
  obtain ⟨Q,fin,bd⟩ := finiteRange h d.1 one
  obtain ⟨R,r⟩ := product h D Q
  refine ⟨c,⟨subsetFin h (productFin h d.1 fin r) ?_,?_⟩,read⟩
  · intro t ht
    obtain ⟨i,u,id',_,rfl⟩ := (z _).mp ((f _).mp ht).1
    exact (r _).mpr ⟨i,u,id',bd _ _ id' ht,rfl⟩
  · intro t ht
    obtain ⟨i,u,id',up,rfl⟩ := (z _).mp ((f _).mp ht).1
    exact ⟨i,u,d.2 _ id',up,rfl⟩

theorem printed (h : Models s) (hn : Omega s N) (fa : KFinite s A)
    (sd : Small s N D) (sd' : Small s N D') (ww : Word s D L w)
    (sur : ∀ x, s.mem x L → ∃ k, Graph s w k x)
    (wa : ∀ d, s.mem d A → Word s D' L d) :
    ∃ q a, Small s N q ∧ (KFinite s a ∧ ∀ z, s.mem z a → ∃ i j k,
      s.mem i N ∧ s.mem j N ∧ s.mem k N ∧ z = s.pair i (s.pair j k)) ∧
      (∀ d, s.mem d A → ∃ j, s.mem j q ∧ Printed s w a j d) ∧
      ∀ j, s.mem j q → ∃ d, s.mem d A ∧ Printed s w a j d := by
  obtain ⟨q,p,nq,_,wp,tot,onto,_⟩ := listing h fa
  have sq : Small s N q := ⟨numFin h nq,fun _ m => (hn _).mpr (numLt h nq m)⟩
  obtain ⟨R,r⟩ := product h D' D
  obtain ⟨Z,z⟩ := product h q R
  obtain ⟨a,f⟩ : ∃ a, ∀ t, s.mem t a ↔ s.mem t Z ∧
      ∃ j i k d x, t = s.pair j (s.pair i k) ∧ Graph s p j d ∧
        Graph s d i x ∧ Graph s w k x := by separate_fo h
  have printOne (j d) (jd : Graph s p j d) : Printed s w a j d := by
    obtain ⟨jq,da⟩ := wp.ends h jd
    constructor
    · intro i x ix
      obtain ⟨id',xl⟩ := (wa _ da).ends h ix
      obtain ⟨k,kx⟩ := sur _ xl
      have ik := (r _).mpr ⟨_,_,id',(ww.ends h kx).1,rfl⟩
      exact ⟨k,kx,(f _).mpr ⟨(z _).mpr ⟨_,_,jq,ik,rfl⟩,j,i,k,d,x,rfl,jd,ix,kx⟩⟩
    · intro i k q'
      obtain ⟨_,j',i',k',d',x,eq,jd',ix,kx⟩ := (f _).mp q'
      obtain ⟨rfl,v⟩ := h.pair_inj.mp eq
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp v
      obtain rfl := wp.2 _ _ _ jd jd'
      exact ⟨x,kx,ix⟩
  have fz := productFin h sq.1 (productFin h sd'.1 sd.1 r) z
  refine ⟨q,a,sq,⟨subsetFin h fz (fun _ m => ((f _).mp m).1),?_⟩,?_,?_⟩
  · intro t ht
    obtain ⟨j,u,jq,ur,rfl⟩ := (z _).mp ((f _).mp ht).1
    obtain ⟨i,k,id',kd,rfl⟩ := (r _).mp ur
    exact ⟨j,i,k,sq.2 _ jq,sd'.2 _ id',sd.2 _ kd,rfl⟩
  · intro d da
    obtain ⟨j,jd⟩ := onto _ da
    exact ⟨j,(wp.ends h jd).1,printOne j d jd⟩
  · intro j jq
    obtain ⟨d,jd⟩ := tot _ jq
    exact ⟨d,(wp.ends h jd).2,printOne j d jd⟩

end Build

theorem chart (h : Models s) (hn : Omega s N) (tb : Ray.Table s N C H W T)
    (_vw : Sub s V W) (colors : Colors s T V P)
    (he : ∃ D L, Small s N D ∧ Small s U L ∧ Word s D L e)
    (hx : Valid s N V I x) (E : M) :
    ∃ t c g l r q a, Alphabet.Diagram s N I P t c g l r q a ∧
      Chart s N V T E e x t c g l r q a := by
  obtain ⟨t,A,rfl,ti,names⟩ := hx
  have fa := names.finite h
  obtain ⟨D',L,sd',sl,wa⟩ := names
  obtain ⟨F,J,sf,_,we⟩ := he
  obtain ⟨D,w,nd,_,ww,_,sur,inj⟩ := listing h sl.1
  have sd : Small s N D := ⟨numFin h nd,fun _ m => (hn _).mpr (numLt h nd m)⟩
  have wv := ww.weaken (N := D) (fun _ => id) sl.2
  obtain ⟨c,fc,rc⟩ := Build.table h tb colors sd wv
  obtain ⟨g,fg,rg⟩ := Build.compare h sd sd ww ww (Graph s E) (by intro Z; separate_fo h)
  obtain ⟨l,fl,rl⟩ := Build.compare h sd sf ww we Eq (by intro Z; separate_fo h)
  obtain ⟨r,fr,rr⟩ := Build.compare h sd sf ww we (Graph s E) (by intro Z; separate_fo h)
  obtain ⟨q,a,sq,qa,ap,pa⟩ := Build.printed h hn fa sd sd' ww sur wa
  exact ⟨t,c,g,l,r,q,a,⟨ti,fc,fg,fl,fr,sq,qa⟩,A,w,D,rfl,sd,wv,inj,rc,rg,
    fun _ _ _ _ ix jy => ⟨rl _ _ _ _ ix jy,rr _ _ _ _ ix jy⟩,ap,pa⟩

end ZF.Record

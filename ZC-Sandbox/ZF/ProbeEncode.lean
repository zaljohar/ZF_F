import ZF.ProbeTest

/-! The lower map on records. Empty tags select coordinate tests.
Nonempty tags select the colour of a single entry. -/
namespace ZF.Record.Probe
open Stage Window Codes Hom Ray
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000
variable {M : Type} (s : Str M)

def Mark (T b i d : M) :=
  ∃ j x l p F, Graph s d j x ∧ Node s T x l (tip s b i) p F

def Read (T E b t A p B : M) :=
  (p = s.zero ∧ ∃ d e, s.mem d B ∧ s.mem e A ∧ Hits s E d e) ∨
  (p ≠ s.zero ∧ ∃ d i, s.mem d B ∧ s.mem i t ∧ Mark s T b i d)

def Eval (T E b r x : M) :=
  ∃ t A p B, r = s.pair t A ∧ x = s.pair p B ∧ Read s T E b t A p B

def Markers (T V b J : M) :=
  ∀ i, s.mem i J → ∃ x l p F, s.mem x V ∧ Node s T x l (tip s b i) p F

variable {s} {N C K H W T E U V I J X A Y B Z R b g k : M}
variable {i x y z a m e d D L F L' D' t p q r u v w : M}

theorem eval (h : Models s) :
    Eval s T E b (s.pair t A) (s.pair p B) ↔ Read s T E b t A p B := by
  refine ⟨?_,fun z => ⟨_,_,_,_,rfl,rfl,z⟩⟩
  rintro ⟨_,_,_,_,eq,eq',z⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
  exact z

theorem hitMove (ag : Auto s W T E g) (md : WordMove s g d p) (me : WordMove s g e q)
    (hit : Hits s E d e) : Hits s E p q := by
  constructor
  · intro i x ix
    obtain ⟨a,ax,ia⟩ := me.2 _ _ ix
    obtain ⟨c,ic,ca⟩ := hit.1 _ _ ia
    obtain ⟨y,cy,iy⟩ := md.1 _ _ ic
    exact ⟨y,iy,(ag.1.2.2 _ _ _ _ cy ax).2.mp ca⟩
  · intro i y iy
    obtain ⟨c,cy,ic⟩ := md.2 _ _ iy
    obtain ⟨a,ia,ca⟩ := hit.2 _ _ ic
    obtain ⟨x,ax,ix⟩ := me.1 _ _ ia
    exact ⟨x,ix,(ag.1.2.2 _ _ _ _ cy ax).2.mp ca⟩

theorem markMove (tab : Table s N C H W T) (ag : Auto s W T E g)
    (md : WordMove s g d p) (mark : Mark s T b i d) : Mark s T b i p := by
  obtain ⟨j,x,l,w,F,jx,nx⟩ := mark
  obtain ⟨y,xy,jy⟩ := md.1 _ _ jx
  obtain ⟨_,_,_,_,_,_,_,nx',ny⟩ := ag.1.2.1 _ _ xy
  obtain rfl := (tab.unique nx nx').2.1
  exact ⟨j,y,_,_,_,jy,ny⟩

theorem readMove (h : Models s) (tab : Table s N C H W T) (ag : Auto s W T E g)
    (mr : Move s g r u) (mx : Move s g x y) (er : Eval s T E b r x) : Eval s T E b u y := by
  obtain ⟨t,A,A',rfl,rfl,ma⟩ := mr
  obtain ⟨p,B,B',rfl,rfl,mb⟩ := mx
  apply (eval h).mpr
  rcases (eval h).mp er with ⟨pz,d,e,db,ea,m⟩|⟨pn,d,i,db,it,mi⟩
  · obtain ⟨d',d'b',md⟩ := mb.1 _ db
    obtain ⟨e',e'a',me⟩ := ma.1 _ ea
    exact .inl ⟨pz,d',e',d'b',e'a',hitMove ag md me m⟩
  · obtain ⟨d',d'b',md⟩ := mb.1 _ db
    exact .inr ⟨pn,d',i,d'b',it,markMove tab ag md mi⟩

theorem moved (h : Models s) (tab : Table s N C H W T) (ag : Auto s W T E g)
    (mr : Move s g r u) (mx : Move s g x y) : Eval s T E b r x ↔ Eval s T E b u y := by
  obtain ⟨k,ak,inv⟩ := ag.inverse h
  exact ⟨readMove h tab ag mr mx,readMove h tab ak (mr.reverse inv) (mx.reverse inv)⟩

theorem one (h : Models s) (x : M) : ∃ D, KFinite s D ∧ ∀ y, s.mem y D ↔ y = x := by
  obtain ⟨D,d⟩ := h.adjoin s.zero x
  exact ⟨D,addFin (emptyFin s) d,fun y => (d y).trans
    ⟨fun a => a.resolve_left (h.empty y),.inr⟩⟩

theorem sample (h : Models s) (sp : Space s N V I X) (g : Sub s p I)
    (dn : Small s N D) (lv : Small s V L) (d : Word s D L e) :
    ∃ B, s.mem (s.pair p B) X ∧ ∀ y, s.mem y B ↔ y = e := by
  obtain ⟨B,_,v⟩ := one h e
  exact ⟨B,(sp _).mpr ⟨p,B,rfl,g,D,L,dn,lv,fun y hy => (v _).mp hy ▸ d⟩,v⟩

theorem readTag (h : Models s) (hn : Omega s N) (tab : Table s N C H W T)
    (sp : Space s N V I X) (mark : Markers s T V b J) (ne : I ≠ s.zero)
    (ij : s.mem i J) :
    ∃ x, s.mem x X ∧ ∀ t A, Eval s T E b (s.pair t A) x ↔ s.mem i t := by
  obtain ⟨x,l,p,F,hx,nx⟩ := mark _ ij
  obtain ⟨D,fd,vd⟩ := one h s.zero
  obtain ⟨L,fl,vl⟩ := one h x
  obtain ⟨e,_,ve⟩ := one h (s.pair s.zero x)
  have r {j z} (jz : Graph s e j z) := h.pair_inj.mp ((ve _).mp jz)
  have d : Word s D L e := by
    refine ⟨fun z hz => ⟨_,_,(vd _).mpr rfl,(vl _).mpr rfl,(ve _).mp hz⟩,?_⟩
    exact fun _ _ _ u v => (r u).2.trans (r v).2.symm
  have td : Small s N D := ⟨fd,fun j jD => (vd _).mp jD ▸ (hn _).mpr (numZero s)⟩
  have tl : Small s V L := ⟨fl,fun y yL => (vl _).mp yL ▸ hx⟩
  obtain ⟨B,g,v⟩ := sample h sp (p:=I) (fun _ => id) td tl d
  refine ⟨_,g,fun t A => (eval h).trans ⟨?_,?_⟩⟩
  · rintro (⟨eq,_⟩|⟨_,d',k,db,kt,j,z,_,_,_,jz,nz⟩)
    · exact (ne eq).elim
    obtain rfl := (v _).mp db
    obtain rfl := (r jz).2
    have eq := (h.pair_inj.mp (h.pair_inj.mp (tab.unique nz nx).2.1).2).2
    exact eq ▸ kt
  · exact fun it => .inr ⟨ne,e,i,(v _).mpr rfl,it,s.zero,x,l,p,F,(ve _).mpr rfl,nx⟩

theorem recover (h : Models s) (sp : Space s N V I X) (pb : Probes s U V E)
    (a : Names s N U A) (a' : Names s N U B)
    (same : ∀ x, s.mem x X → Eval s T E b (s.pair t A) x → Eval s T E b (s.pair p B) x) :
    Sub s A B := by
  intro e he
  obtain ⟨D,L,dn,l,a⟩ := a
  obtain ⟨D',L',_,l',a'⟩ := a'
  obtain ⟨G,g⟩ := h.binUnion L L'
  have u := l.join h l' g
  have v := (a _ he).weaken (D:=D) (N:=D) (fun _ => id)
    (V:=G) (fun _ hz => (g _).mpr (.inl hz))
  obtain ⟨d,F,f,w,k,read⟩ := detectWord h pb u dn.1 v
  obtain ⟨R,mem,vr⟩ := sample h sp (p:=s.zero) (fun _ ep => (h.empty _ ep).elim) dn f w
  have test := same _ mem ((eval h).mpr (.inl ⟨rfl,d,e,(vr _).mpr rfl,he,k⟩))
  rcases (eval h).mp test with ⟨_,d',e',dr,eb,hit⟩|⟨bad,_⟩
  · obtain rfl := (vr _).mp dr
    have v' := (a' _ eb).weaken (N:=D') (fun _ => id)
      (V:=G) (fun _ hz => (g _).mpr (.inr hz))
    exact (read _ _ v' hit) ▸ eb
  · exact (bad rfl).elim

theorem injective (h : Models s) (hn : Omega s N) (tab : Table s N C H W T)
    (sp : Space s N V I X) (mark : Markers s T V b J) (ne : I ≠ s.zero)
    (pb : Probes s U V E) (vr : Valid s N U J r) (vu : Valid s N U J u)
    (eq : ∀ x, s.mem x X → (Eval s T E b r x ↔ Eval s T E b u x)) : r = u := by
  obtain ⟨t,A,rfl,tj,na⟩ := vr
  obtain ⟨p,B,rfl,pj,nb⟩ := vu
  have f : t = p := by
    apply h.ext
    intro i
    by_cases ij : s.mem i J
    · obtain ⟨x,hx,k⟩ := readTag (E:=E) h hn tab sp mark ne ij
      exact (k t A).symm.trans ((eq x hx).trans (k p B))
    · exact ⟨fun m => (ij (tj _ m)).elim,fun m => (ij (pj _ m)).elim⟩
  have ab := recover h sp pb na nb (fun _ hx => (eq _ hx).mp)
  have ba := recover h sp pb nb na (fun _ hx => (eq _ hx).mpr)
  exact congrArg₂ s.pair f (h.ext fun i => ⟨ab i,ba i⟩)

end ZF.Record.Probe

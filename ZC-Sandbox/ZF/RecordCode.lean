import ZF.RecordTag

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)
variable {s} {N W T E V U D L B A I J X Y H R F f g k p e d c t x y z a b i
    C K O Z Q w u v j r l q m n S : M}

variable (r' : Enums s N W T E U X A Y B R) (o : Options s N W T E U X A J O)
    (ps : PowerStep s W T E X A Y B)
include r' o ps

theorem read (hy : s.mem y Y) (e' : Graph s R y e) (m : Mark s J O y e t)
    (hx : s.mem x X) (hj : s.mem j J) (v' : Graph s O (s.pair e x) j) :
    s.mem j t ↔ s.mem x y := by
  constructor
  · intro l'
    obtain ⟨_,z,hz,b⟩ := (m _).mp l'
    have zx := ((ps.1 y).mp hy).1 _ hz
    obtain ⟨g,ag,a,hg⟩ := o.2.2 _ _ _ _ (r'.small hy e') zx hx b v'
    exact (r'.2.2 _ _ hy e' _ ag a _ _ zx hg).mp hz
  · exact fun a => (m _).mpr ⟨hj,x,a,v'⟩

theorem injective (h : Models s) (ch : Choice s R J O Y p)
    (hy : s.mem y Y) (hz : s.mem z Y) (cy : Code s R J O p y a)
    (cz : Code s R J O p z a) : y = z := by
  obtain ⟨t,D,rfl,s',f⟩ := cy
  obtain ⟨t',D',eq,_,l'⟩ := cz
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  obtain ⟨u,⟨e,b,m⟩,j'⟩ := ch _ hy
  obtain rfl := (j' _).mp s'
  obtain ⟨c,v'⟩ := (l' _).mp ((f _).mpr ⟨b,m⟩)
  apply h.ext
  intro x
  by_cases hx : s.mem x X
  · obtain ⟨j,hj,w⟩ := o.1 _ _ (r'.small hy b) hx
    exact (read r' o ps hy b m hx hj w).symm.trans (read r' o ps hz c v' hx hj w)
  · exact iff_of_false (fun a => hx (((ps.1 _).mp hy).1 _ a))
      (fun a => hx (((ps.1 _).mp hz).1 _ a))

variable (h : Models s) (tb : Ray.Table s N C H W T) (ax : Action s W T E X A)
    (iu : Invariant s W T E U)
include h tb ax

theorem mark_move (ag : Auto s W T E g) (hy : s.mem y Y)
    (m : Acts s B g y z) (e' : Graph s R y e) (we : WordMove s g e d)
    (wd : Word s N U d) : Mark s J O y e t ↔ Mark s J O z d t := by
  have u' := ((ps.2.2.1 _ _ _ ag hy).mp m).2
  have ew := r'.word hy e'
  obtain ⟨k,ak,q⟩ := ag.inverse h
  unfold Mark
  apply forall_congr'
  intro i
  apply iff_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨x,hx,j⟩
    have xx := ((ps.1 y).mp hy).1 _ hx
    obtain ⟨w,_,b⟩ := ax.hit ag xx
    exact ⟨w,(u'.2 _ _ xx b).mp hx,o.2.1 _ _ _ _ _ ag ew wd we xx b _ j⟩
  · rintro ⟨w,hw,j⟩
    obtain ⟨x,xx,b⟩ := ax.onto h tb ag (u'.1 _ hw)
    exact ⟨x,(u'.2 _ _ xx b).mpr hw,o.2.1 _ _ _ _ _ ak wd ew (we.rev q)
      (u'.1 _ hw) (ax.back h tb ag ak q xx b) _ j⟩

include iu
theorem offer_move (ag : Auto s W T E g) (hy : s.mem y Y)
    (m : Acts s B g y z) : Select s R J O p y t ↔ Select s R J O p z t := by
  have same (t) : (∃ e, Graph s R y e ∧ Mark s J O y e t) ↔
      ∃ d, Graph s R z d ∧ Mark s J O z d t := by
    constructor
    · rintro ⟨e,b,c⟩
      have f := maps iu ag
      obtain ⟨d,wd,a⟩ := (r'.word hy b).image h f (fun _ => id) f.2.1
      exact ⟨d,(r'.2.1 _ _ _ ag hy m _).mpr ⟨e,b,a,wd⟩,
        (mark_move r' o ps h tb ax ag hy m b a wd).mp c⟩
    · rintro ⟨d,b,c⟩
      obtain ⟨e,b,a,wd⟩ := (r'.2.1 _ _ _ ag hy m _).mp b
      exact ⟨e,b,(mark_move r' o ps h tb ax ag hy m b a wd).mpr c⟩
  unfold Select Offered
  simp only [same]

theorem code_move (ag : Auto s W T E g) (hy : s.mem y Y)
    (m : Acts s B g y z) (q' : Choice s R J O Y p) (u' : Code s R J O p y a)
    (v' : Code s R J O p z b) : Move s g a b := by
  obtain ⟨t,D,rfl,c0,c1⟩ := u'
  obtain ⟨u,F,rfl,b0,b1⟩ := v'
  obtain ⟨_,_,one⟩ := q' _ hy
  obtain rfl : t = u := ((one _).mp c0).trans
    ((one _).mp ((offer_move r' o ps h tb ax iu ag hy m).mpr b0)).symm
  refine ⟨_,_,_,rfl,rfl,?_,?_⟩
  · intro e he
    obtain ⟨b,c⟩ := (c1 _).mp he
    have f := maps iu ag
    obtain ⟨d,wd,a⟩ := (r'.word hy b).image h f (fun _ => id) f.2.1
    exact ⟨d,(b1 _).mpr ⟨(r'.2.1 _ _ _ ag hy m _).mpr ⟨e,b,a,wd⟩,
      (mark_move r' o ps h tb ax ag hy m b a wd).mp c⟩,a⟩
  · intro d hd
    obtain ⟨b,c⟩ := (b1 _).mp hd
    obtain ⟨e,b,a,wd⟩ := (r'.2.1 _ _ _ ag hy m _).mp b
    exact ⟨e,(c1 _).mpr ⟨b,(mark_move r' o ps h tb ax ag hy m b a wd).mpr c⟩,a⟩

theorem upper_injection (sp : Space s N U J Z) (az : Act s W T E Z Q) :
    ∃ f, EquiInj s W T E Y B Z Q f := by
  obtain ⟨p,c⟩ := choice h r' J O
  obtain ⟨L,l⟩ := product h Y Z
  obtain ⟨f,e⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z L ∧
      ∃ y x, z = s.pair y x ∧ Code s R J O p y x := by separate_fo h
  have iff' (y x) (hy : s.mem y Y) : Graph s f y x ↔ s.mem x Z ∧ Code s R J O p y x := by
    apply (e _).trans
    constructor
    · rintro ⟨a,_,_,q,b⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp q
      obtain ⟨_,_,_,hx,t⟩ := (l _).mp a
      obtain ⟨_,rfl⟩ := h.pair_inj.mp t
      exact ⟨hx,b⟩
    · exact fun ⟨hx,q⟩ => ⟨(l _).mpr ⟨_,_,hy,hx,rfl⟩,_,_,rfl,q⟩
  refine ⟨f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,v',a⟩ := c.code h r' hy
    have hx := (sp _).mpr v'
    exact ⟨x,hx,fun z => (iff' _ _ hy).trans ⟨fun b => (a _).mp b.2,
      by rintro rfl; exact ⟨hx,(a _).mpr rfl⟩⟩⟩
  · intro y z x hy hz m n
    exact injective r' o ps h c hy hz ((iff' _ _ hy).mp m).2 ((iff' _ _ hz).mp n).2
  · intro g y z x w ag hy yx yz xw
    obtain ⟨hx,a⟩ := (iff' _ _ hy).mp yx
    have hz := ps.2.1.mem ag hy yz
    obtain ⟨u,v',d⟩ := c.code h r' hz
    have b := (d _).mpr rfl
    obtain rfl := az.1.one ag hx xw ((az.2 _ _ _ ag hx).mpr
      ⟨(sp _).mpr v',code_move r' o ps h tb ax iu ag hy yz c a b⟩)
    exact (iff' _ _ hz).mpr ⟨(sp _).mpr v',b⟩

end ZF.Record

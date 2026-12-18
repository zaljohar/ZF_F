import ZF.RecordImage
import ZF.HomAction

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)

def Act (W T E X A : M) :=
  Action s W T E X A ∧ ∀ g x y, Auto s W T E g → s.mem x X →
    (Acts s A g x y ↔ s.mem y X ∧ Move s g x y)

variable {s} {N W T E V U D L B A I J X Y H R F f g k p e d c t x y z a b i : M}

theorem maps (v : Invariant s W T E V) (a : Auto s W T E g) : Maps s V V g :=
  ⟨fun _ hx => a.2.1 _ (v.1 _ hx),fun _ _ => v.2 _ _ _ a,fun _ _ _ _ => a.one⟩

theorem fixed (h : Models s) (v : Valid s N V I x) :
    ∃ L, Small s V L ∧ ∀ g, Fixes s g L → Move s g x x := by
  obtain ⟨t,A,rfl,_,D,L,_,l,w⟩ := v
  refine ⟨L,l,?_⟩
  intro g f
  have one (e) (he : s.mem e A) : WordMove s g e e :=
    ⟨fun i x a => ⟨x,f _ ((w _ he).ends h a).2,a⟩,
      fun i x a => ⟨x,f _ ((w _ he).ends h a).2,a⟩⟩
  exact ⟨_,_,_,rfl,rfl,fun e a => ⟨e,a,one _ a⟩,fun e a => ⟨e,a,one _ a⟩⟩

theorem Act.covered (a : Act s W T E X A) (h : Models s) (sp : Space s N V I X) :
    Covered s W T E X A V := by
  intro x hx
  obtain ⟨L,l,b⟩ := fixed h ((sp _).mp hx)
  exact ⟨L,l,fun g ag f => (a.2 _ _ _ ag hx).mpr ⟨hx,b g f⟩⟩

theorem action (h : Models s) (v : Invariant s W T E V) (sp : Space s N V I X) :
    ∃ A, Act s W T E X A := by
  obtain ⟨D,d⟩ := autoBound h W T E
  obtain ⟨L,l⟩ := product h D X
  obtain ⟨P,p⟩ := product h L X
  obtain ⟨A,e⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z P ∧
      ∃ g x y, z = s.pair (s.pair g x) y ∧ Move s g x y := by separate_fo h
  have eq (g x y) (ag : Auto s W T E g) (hx : s.mem x X) :
      Acts s A g x y ↔ s.mem y X ∧ Move s g x y := by
    apply (e _).trans
    constructor
    · rintro ⟨z,k,u,w,m,b⟩
      obtain ⟨t,rfl⟩ := h.pair_inj.mp m
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp t
      obtain ⟨_,_,_,hy,q⟩ := (p _).mp z
      obtain ⟨_,rfl⟩ := h.pair_inj.mp q
      exact ⟨hy,b⟩
    · exact fun ⟨hy,a⟩ => ⟨(p _).mpr ⟨_,_,(l _).mpr ⟨_,_,d _ ag,hx,rfl⟩,hy,rfl⟩,_,_,_,rfl,a⟩
  refine ⟨A,⟨?_,?_,?_⟩,eq⟩
  · intro g x ag hx
    obtain ⟨y,yv,m⟩ := Move.exists h (maps v ag) ((sp _).mp hx)
    refine ⟨y,(sp _).mpr yv,fun z => (eq _ _ _ ag hx).trans ?_⟩
    exact ⟨fun ⟨hz,n⟩ => n.unique h (maps v ag) ((sp _).mp hx) ((sp _).mp hz) yv m,
      by rintro rfl; exact ⟨(sp _).mpr yv,m⟩⟩
  · intro g k r ag ak ar u x y z hx m n
    obtain ⟨hy,m⟩ := (eq _ _ _ ag hx).mp m
    obtain ⟨hz,n⟩ := (eq _ _ _ ak hy).mp n
    exact (eq _ _ _ ar hx).mpr ⟨hz,m.comp h u n⟩
  · intro g ag f x hx
    obtain ⟨_,l',b⟩ := fixed h ((sp _).mp hx)
    exact (eq _ _ _ ag hx).mpr ⟨hx,b _ fun _ m => f _ (v.1 _ (l'.2 _ m))⟩

end ZF.Record

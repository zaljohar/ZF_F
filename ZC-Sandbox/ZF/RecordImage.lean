import ZF.RecordMove

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)
variable {s} {N W T E V U D L B A I J X Y H R F f g k p e d c t x y z a b i : M}

theorem Maps.image (f : Maps s V U g) (h : Models s) (l : Small s V L) :
    ∃ H, Small s U H ∧ ∀ x y, s.mem x L → Graph s g x y → s.mem y H := by
  obtain ⟨F,r⟩ := product h L U
  obtain ⟨d,e⟩ : ∃ d, ∀ z, s.mem z d ↔ s.mem z F ∧ s.mem z g := by separate_fo h
  have ok (x y) (m : Graph s d x y) : s.mem x V ∧ Graph s g x y := by
    obtain ⟨a,b,u,_,eq⟩ := (r _).mp ((e _).mp m).1
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨l.2 _ u,((e _).mp m).2⟩
  obtain ⟨J,j,t⟩ := finiteRange (f:=d) h l.1
    (fun _ _ _ m n => f.2.2 _ _ _ (ok _ _ m).1 (ok _ _ m).2 (ok _ _ n).2)
  obtain ⟨H,q⟩ : ∃ H, ∀ z, s.mem z H ↔ s.mem z J ∧ s.mem z U := by separate_fo h
  refine ⟨H,⟨subsetFin h j (fun _ m => ((q _).mp m).1),fun _ m => ((q _).mp m).2⟩,?_⟩
  intro x y hx gxy
  have hy := f.2.1 _ _ (l.2 _ hx) gxy
  exact (q _).mpr ⟨t _ _ hx ((e _).mpr ⟨(r _).mpr ⟨x,y,hx,hy,rfl⟩,gxy⟩),hy⟩

theorem Word.image (w : Word s D L e) (h : Models s) (f : Maps s V U g)
    (l : Sub s L V) (t : ∀ x y, s.mem x L → Graph s g x y → s.mem y H) :
    ∃ d, Word s D H d ∧ WordMove s g e d := by
  obtain ⟨F,r⟩ := product h D H
  obtain ⟨d,a⟩ : ∃ d, ∀ z, s.mem z d ↔ s.mem z F ∧
      ∃ i x y, z = s.pair i y ∧ Graph s e i x ∧ Graph s g x y := by separate_fo h
  have back (i y) (m : Graph s d i y) : ∃ x, Graph s g x y ∧ Graph s e i x := by
    obtain ⟨_,_,x,_,b,c,p⟩ := (a _).mp m
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp b
    exact ⟨x,p,c⟩
  refine ⟨d,⟨fun _ m => (r _).mp ((a _).mp m).1,?_⟩,?_,back⟩
  · intro i x y m n
    obtain ⟨u,p,q⟩ := back _ _ m
    obtain ⟨v,c,j⟩ := back _ _ n
    obtain rfl := w.2 _ _ _ q j
    exact f.2.2 _ _ _ (l _ (w.ends h q).2) p c
  · intro i x m
    obtain ⟨hi,hx⟩ := w.ends h m
    obtain ⟨y,q⟩ := f.1 _ (l _ hx)
    exact ⟨y,q,(a _).mpr ⟨(r _).mpr ⟨_,_,hi,t _ _ hx q,rfl⟩,_,_,_,rfl,m,q⟩⟩

theorem Move.exists (h : Models s) (f : Maps s V U g) (v : Valid s N V I x) :
    ∃ y, Valid s N U I y ∧ Move s g x y := by
  obtain ⟨a,A,rfl,sa,D,L,d,l,w⟩ := v
  obtain ⟨H,u,t⟩ := f.image h l
  obtain ⟨F,r⟩ := product h D H
  obtain ⟨P,p⟩ := h.power F
  obtain ⟨B,b⟩ : ∃ B, ∀ z, s.mem z B ↔ s.mem z P ∧ Word s D H z ∧
      ∃ e, s.mem e A ∧ WordMove s g e z := by separate_fo h
  refine ⟨s.pair a B,⟨a,B,rfl,sa,D,H,d,u,fun _ m => ((b _).mp m).2.1⟩,
    a,A,B,rfl,rfl,?_,fun _ m => ((b _).mp m).2.2⟩
  intro e he
  obtain ⟨y,wy,ey⟩ := (w _ he).image h f l.2 t
  exact ⟨y,(b _).mpr ⟨(p _).mpr fun _ m => (r _).mpr (wy.1 _ m),wy,e,he,ey⟩,ey⟩

end ZF.Record

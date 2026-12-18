import ZF.RecordBase

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)
variable {s} {N W T E V U D L B A I J X Y H R F f g k p e d c t x y z a b i : M}

theorem Word.ends (w : Word s D L e) (h : Models s) (m : Graph s e i x) :
    s.mem i D ∧ s.mem x L := by
  obtain ⟨u,v,a,b,eq⟩ := w.1 _ m
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨a,b⟩

theorem Word.weaken (w : Word s D L e) (d : Sub s D N) (l : Sub s L V) :
    Word s N V e := by
  refine ⟨?_,w.2⟩
  intro z hz
  obtain ⟨u,v,a,b,eq⟩ := w.1 _ hz
  exact ⟨u,v,d _ a,l _ b,eq⟩

theorem Names.word (w : Names s N V A) (he : s.mem e A) : Word s N V e := by
  obtain ⟨_,_,d,l,r⟩ := w
  exact (r e he).weaken d.2 l.2

theorem space (h : Models s) (N V I : M) : ∃ X, Space s N V I X := by
  obtain ⟨F,f⟩ := product h N V
  obtain ⟨P,p⟩ := h.power F
  obtain ⟨Q,q⟩ := h.power P
  obtain ⟨T,t⟩ := h.power I
  obtain ⟨R,r⟩ := product h T Q
  obtain ⟨X,d⟩ : ∃ X, ∀ x, s.mem x X ↔ s.mem x R ∧ Valid s N V I x := by separate_fo h
  refine ⟨X,fun x => (d x).trans ⟨And.right,fun v => ⟨?_,v⟩⟩⟩
  obtain ⟨a,B,rfl,sa,w⟩ := v
  exact (r _).mpr ⟨a,B,(t _).mpr sa,(q _).mpr (fun e he => (p _).mpr
    fun z hz => (f _).mpr ((w.word he).1 _ hz)),rfl⟩

theorem WordMove.comp (a : WordMove s g e d) (c' : Comp s g k p) (b : WordMove s k d c) :
    WordMove s p e c := by
  constructor
  · intro i x m
    obtain ⟨y,xy,iy⟩ := a.1 _ _ m
    obtain ⟨z,yz,iz⟩ := b.1 _ _ iy
    exact ⟨z,c' _ _ _ xy yz,iz⟩
  · intro i z m
    obtain ⟨y,yz,iy⟩ := b.2 _ _ m
    obtain ⟨x,xy,ix⟩ := a.2 _ _ iy
    exact ⟨x,c' _ _ _ xy yz,ix⟩

theorem Move.comp (a : Move s g x y) (h : Models s) (c' : Comp s g k p)
    (b : Move s k y z) : Move s p x z := by
  obtain ⟨t,A,B,rfl,rfl,f⟩ := a
  obtain ⟨t',B',C,eq,rfl,j⟩ := b
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  refine ⟨_,_,_,rfl,rfl,?_,?_⟩
  · intro e m
    obtain ⟨d,l,v⟩ := f.1 _ m
    obtain ⟨c,o,w⟩ := j.1 _ l
    exact ⟨c,o,v.comp c' w⟩
  · intro c m
    obtain ⟨d,l,v⟩ := j.2 _ m
    obtain ⟨e,o,w⟩ := f.2 _ l
    exact ⟨e,o,w.comp c' v⟩

theorem WordMove.rev (a : WordMove s g e d) (r : Reverse s g k) : WordMove s k d e := by
  constructor
  · intro i y m
    obtain ⟨x,p,q⟩ := a.2 _ _ m
    exact ⟨x,(r _ _).mpr p,q⟩
  · intro i x m
    obtain ⟨y,p,q⟩ := a.1 _ _ m
    exact ⟨y,(r _ _).mpr p,q⟩

theorem Move.reverse (a : Move s g x y) (r : Reverse s g k) : Move s k y x := by
  obtain ⟨_,_,_,rfl,rfl,m⟩ := a
  refine ⟨_,_,_,rfl,rfl,?_,?_⟩
  · intro d hd; obtain ⟨e,he,w⟩ := m.2 _ hd; exact ⟨e,he,w.rev r⟩
  · intro e he; obtain ⟨d,hd,w⟩ := m.1 _ he; exact ⟨d,hd,w.rev r⟩

theorem WordMove.sub (m : WordMove s g e d) (h : Models s) (f : Maps s V U g)
    (w : Word s N V e) (wd : Word s N U d) (n : WordMove s g e c) : Sub s d c := by
  intro z hz
  obtain ⟨i,y,_,_,rfl⟩ := wd.1 _ hz
  obtain ⟨x,a,b⟩ := m.2 i y hz
  obtain ⟨u,q,p⟩ := n.1 _ _ b
  obtain rfl := f.2.2 _ _ _ (w.ends h b).2 a q
  exact p

theorem WordMove.unique (m : WordMove s g e d) (h : Models s) (f : Maps s V U g)
    (w : Word s N V e) (wd : Word s N U d) (wc : Word s N U c)
    (n : WordMove s g e c) : d = c :=
  h.ext fun _ => ⟨m.sub h f w wd n _,n.sub h f w wc m _⟩

theorem NamesMove.sub (m : NamesMove s g A B) (h : Models s) (f : Maps s V U g)
    (w : Names s N V A) (wb : Names s N U B) (wc : Names s N U c)
    (n : NamesMove s g A c) : Sub s B c := by
  intro d hd
  obtain ⟨e,he,a⟩ := m.2 _ hd
  obtain ⟨z,hz,b⟩ := n.1 _ he
  obtain rfl := a.unique h f (w.word he) (wb.word hd) (wc.word hz) b
  exact hz

theorem Valid.names (w : Valid s N V I (s.pair t A)) (h : Models s) : Names s N V A := by
  obtain ⟨_,_,eq,_,m⟩ := w
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact m

theorem Move.unique (m : Move s g x y) (h : Models s) (f : Maps s V U g)
    (w : Valid s N V I x) (wb : Valid s N U I y) (wc : Valid s N U I z)
    (n : Move s g x z) : y = z := by
  obtain ⟨t,A,B,rfl,rfl,m⟩ := m
  obtain ⟨t',A',C,eq,rfl,n⟩ := n
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact congrArg (s.pair _) (h.ext fun _ =>
    ⟨m.sub h f (w.names h) (wb.names h) (wc.names h) n _,
     n.sub h f (w.names h) (wc.names h) (wb.names h) m _⟩)

end ZF.Record

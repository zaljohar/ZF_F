import ZF.HomSupport
import ZF.PairExistence

/-!
# Shifting the tail in the internally capped palette

All comparisons in this file use internal ordinals. On rays past d
the slide matches every positive level to its successor. No tip is
needed there. On all earlier rays every colour is left unchanged.
-/
namespace ZF.Hom.Tail
open Stage Ray Codes Code.Coding
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

def Low (b c i j : M) :=
  (j = s.zero → ¬ s.mem b i) ∧ (Succ s s.zero j → ¬ s.mem c i)

def High (b c d i j : M) :=
  Low s b c i j ∧ ∀ k, Succ s s.zero k → Succ s k j → ¬ s.mem d i

def Step (d i j k : M) :=
  (¬ s.mem d i ∧ j = k) ∨ (s.mem d i ∧ j ≠ s.zero ∧ Succ s j k)

def Slide (N n f d x y : M) :=
  ∃ i j k, Located s N n f x i j ∧ Located s N n f y i k ∧
    Step s d i j k ∧ (¬ s.mem d i → x = y)

def SlideGraph (N n f d R : M) := ∀ x y, Graph s R x y ↔ Slide s N n f d x y

variable {s} {N n f d b c i j k l m x y z w u v C K R : M}

theorem positive_unique (h : Models s) (t : Located s N n f x i j)
    (p : Located s N n f y i j) (nz : j ≠ s.zero) : x = y := by
  obtain ⟨a,_,ha,rfl⟩ := t.2.2.resolve_left (fun e => nz e.1)
  obtain ⟨b,_,hb,rfl⟩ := p.2.2.resolve_left (fun e => nz e.1)
  rw [succInj h ha hb]

theorem Slide.one (p : Slide s N n f d x y) (h : Models s) (q : Slide s N n f d x z) :
    y = z := by
  obtain ⟨i,j,k,a,b,g,e⟩ := p
  obtain ⟨i',j',l,t,u,v,r⟩ := q
  obtain ⟨rfl,rfl⟩ := a.unique h t
  by_cases di : s.mem d i
  · obtain ⟨_,_,sk⟩ := g.resolve_left (fun m => m.1 di)
    obtain ⟨_,_,sl⟩ := v.resolve_left (fun m => m.1 di)
    obtain rfl := succEq h sk sl
    exact positive_unique h b u (succNz h sk)
  · exact (e di).symm.trans (r di)

theorem Slide.inj (p : Slide s N n f d x z) (h : Models s) (q : Slide s N n f d y z) :
    x = y := by
  obtain ⟨i,j,k,a,b,g,e⟩ := p
  obtain ⟨i',l,k',t,u,v,r⟩ := q
  obtain ⟨rfl,rfl⟩ := b.unique h u
  by_cases di : s.mem d i
  · obtain ⟨_,nz,sk⟩ := g.resolve_left (fun m => m.1 di)
    obtain ⟨_,_,sl⟩ := v.resolve_left (fun m => m.1 di)
    obtain rfl := succInj h sk sl
    exact positive_unique h a t nz
  · exact (e di).trans (r di).symm

theorem Step.adj (p : Step s d i j k) (h : Models s) (q : Step s d i l m) :
    Succ s j l ↔ Succ s k m := by
  by_cases di : s.mem d i
  · obtain ⟨_,_,jk⟩ := p.resolve_left (fun a => a.1 di)
    obtain ⟨_,_,lm⟩ := q.resolve_left (fun a => a.1 di)
    constructor
    · intro jl
      obtain rfl := succEq h jl jk
      exact lm
    · intro km
      obtain rfl := succInj h km lm
      exact jk
  · obtain ⟨_,rfl⟩ := p.resolve_right (fun a => di a.1)
    obtain ⟨_,rfl⟩ := q.resolve_right (fun a => di a.1)
    exact Iff.rfl

theorem Slide.compat (p : Slide s N n f d x y) (h : Models s)
    (q : Slide s N n f d z w) (cg : ColourGraph s N n f K) :
    Graph s K x z ↔ Graph s K y w := by
  obtain ⟨i,j,k,a,b,g,_⟩ := p
  obtain ⟨i',l,m,t,u,v,_⟩ := q
  rw [cg.edge h,cg.edge h]
  constructor
  · rintro ⟨r,o,p,e,f',adj⟩
    obtain ⟨rfl,rfl⟩ := a.unique h e
    obtain ⟨rfl,rfl⟩ := f'.unique h t
    exact ⟨_,_,_,b,u,(or_congr (g.adj h v) (v.adj h g)).mp adj⟩
  · rintro ⟨r,o,p,e,f',adj⟩
    obtain ⟨rfl,rfl⟩ := b.unique h e
    obtain ⟨rfl,rfl⟩ := f'.unique h u
    exact ⟨_,_,_,a,t,(or_congr (g.adj h v) (v.adj h g)).mpr adj⟩

theorem graph (h : Models s) (pc : Palette s N n f C) (d : M) :
    ∃ R, Pairs s C R ∧ SlideGraph s N n f d R := by
  obtain ⟨B,hB⟩ := product h C C
  obtain ⟨R,e⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z B ∧
    ∃ x y, z = s.pair x y ∧ Slide s N n f d x y := by separate_fo h
  refine ⟨R,fun _ hz => (hB _).mp ((e _).mp hz).1,?_⟩
  intro x y
  refine (e _).trans ⟨?_,?_⟩
  · rintro ⟨_,x',y',eq,g⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact g
  · intro g
    refine ⟨(hB _).mpr ?_,x,y,rfl,g⟩
    obtain ⟨i,j,k,a,b,_⟩ := g
    exact ⟨x,y,(pc _).mpr ⟨_,_,a⟩,(pc _).mpr ⟨_,_,b⟩,rfl⟩

theorem left (h : Models s) (hn : Omega s N) (t : Located s N n f x i j)
    (pos : s.mem d i → j ≠ s.zero) : ∃ y, Slide s N n f d x y := by
  by_cases di : s.mem d i
  · obtain ⟨k,sk⟩ := h.adjoin j j
    have nk := (hn _).mpr (succNum h ((hn _).mp t.2.1) sk)
    exact ⟨high s i j,i,j,k,t,⟨t.1,nk,.inr ⟨j,t.2.1,sk,rfl⟩⟩,
      .inr ⟨di,pos di,sk⟩,fun e => (e di).elim⟩
  · exact ⟨x,i,j,j,t,t,.inl ⟨di,rfl⟩,fun _ => rfl⟩

theorem right (h : Models s) (hn : Omega s N) (t : Located s N n f y i k)
    (pos : s.mem d i → k ≠ s.zero ∧ ¬Succ s s.zero k) :
    ∃ x, Slide s N n f d x y := by
  by_cases di : s.mem d i
  · obtain ⟨j,nj,sj⟩ := (splitNum h ((hn _).mp t.2.1)).resolve_left (pos di).1
    have ne : j ≠ s.zero := fun e => (pos di).2 (e ▸ sj)
    obtain ⟨l,nl,sl⟩ := (splitNum h nj).resolve_left ne
    exact ⟨high s i l,i,j,k,⟨t.1,(hn _).mpr nj,.inr ⟨l,(hn _).mpr nl,sl,rfl⟩⟩,t,
      .inr ⟨di,ne,sj⟩,fun e => (e di).elim⟩
  · exact ⟨y,i,k,k,t,t,.inl ⟨di,rfl⟩,fun _ => rfl⟩

theorem Step.cuts (p : Step s d i j k) (h : Models s) (ti : Tr s i) (cd : s.mem c d) (b : M) :
    Low s b c i j ↔ High s b c d i k := by
  rcases p with ⟨n,rfl⟩|⟨di,nz,sk⟩
  · exact ⟨fun lo => ⟨lo,fun _ _ _ => n⟩,And.left⟩
  · constructor
    · intro lo
      refine ⟨⟨fun e => (succNz h sk e).elim,fun m => (nz (succInj h sk m)).elim⟩,?_⟩
      intro l sl lk _
      obtain rfl := succInj h sk lk
      exact lo.2 sl (ti _ _ di cd)
    · intro hi
      exact ⟨fun e => (nz e).elim,fun m _ => hi.2 _ m sk di⟩

end ZF.Hom.Tail

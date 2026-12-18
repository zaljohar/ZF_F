import ZF.MatchBase
/-!
Transport a weak frame along a bijective relabelling. The function here is
used only to prove invariance. PushGame uses first-order predicates when
collecting the new board table.
-/
namespace ZF.Relabel
open Stage Inc
variable {M : Type} {s : Str M} {D E S P U F x y z : M} {f : M → M}

structure Iso (s : Str M) (D E U F : M) (f : M → M) : Prop where
  go : ∀ {x}, s.mem x D → s.mem (f x) U
  onto : ∀ y, s.mem y U → ∃ x, s.mem x D ∧ f x = y
  eq : ∀ {x y}, s.mem x D → s.mem y D → (f x = f y ↔ x = y)
  test : ∀ {x y}, s.mem x D → s.mem y D → (Graph s F (f x) (f y) ↔ Graph s E x y)

namespace Iso
variable (i : Iso s D E U F f)
include i

theorem onMap (hx : On s D E S x) (hs : s.mem S D) : On s U F (f S) (f x) :=
  ⟨i.go hx.1,(i.test hx.1 hs).mpr hx.2⟩

theorem ontoOn (hs : s.mem S D) (hx : On s U F (f S) x) :
    ∃ a, On s D E S a ∧ f a = x := by
  obtain ⟨a,ha,rfl⟩ := i.onto x hx.1
  exact ⟨a,⟨ha,(i.test ha hs).mp hx.2⟩,rfl⟩

theorem pair (hx : s.mem x D) (hy : s.mem y D) (hz : s.mem z D) :
    Pair s U F (f x) (f y) (f z) ↔ Pair s D E x y z := by
  constructor
  · intro p a ha
    exact (i.test ha hz).symm.trans ((p _ (i.go ha)).trans (or_congr (i.eq ha hx) (i.eq ha hy)))
  · intro p b hb
    obtain ⟨a,ha,rfl⟩ := i.onto b hb
    exact (i.test ha hz).trans ((p _ ha).trans (or_congr (i.eq ha hx).symm (i.eq ha hy).symm))

theorem edge (hz : s.mem z D) (hx : s.mem x D) (hy : s.mem y D) :
    Edge s U F (f z) (f x) (f y) ↔ Edge s D E z x y := by
  constructor
  · rintro ⟨a,ha,e,p⟩
    obtain ⟨b,hb,rfl⟩ := i.onto a ha
    exact ⟨b,hb,(i.test hb hz).mp e,(i.pair hx hy hb).mp p⟩
  · rintro ⟨a,ha,e,p⟩
    exact ⟨f a,i.go ha,(i.test ha hz).mpr e,(i.pair hx hy ha).mpr p⟩

theorem overlaps (hx : s.mem x D) (hy : s.mem y D) :
    Overlap s U F (f x) (f y) ↔ Overlap s D E x y := by
  constructor
  · rintro ⟨a,ha,e,p⟩
    obtain ⟨b,hb,rfl⟩ := i.onto a ha
    exact ⟨b,hb,(i.test hb hx).mp e,(i.test hb hy).mp p⟩
  · rintro ⟨a,ha,e,p⟩
    exact ⟨f a,i.go ha,(i.test ha hx).mpr e,(i.test ha hy).mpr p⟩

theorem collects (hs : s.mem S D) (hp : s.mem P D) {p q : M → Prop}
    (h : Collect s D E S P p) (a : ∀ x, On s D E S x → (q (f x) ↔ p x)) :
    Collect s U F (f S) (f P) q := by
  obtain ⟨u,hu,r⟩ := h
  refine ⟨f u,i.onMap hu hp,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := i.ontoOn hs hy
  exact (i.test hx.1 hu.1).trans ((r x hx).trans (a x hx).symm)

theorem loops (hs : s.mem S D) {p q : M → Prop}
    (h : Loops s D E S p) (a : ∀ x, On s D E S x → (q (f x) ↔ p x)) :
    Loops s U F (f S) q := by
  obtain ⟨u,hu,r⟩ := h
  refine ⟨f u,i.go hu,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := i.ontoOn hs hy
  exact (i.edge hu hx.1 hx.1).trans ((r x hx).trans (a x hx).symm)

theorem read (hp : s.mem P D) (hz : s.mem z D) (hx : s.mem x D) (hy : s.mem y D) :
    ReadPair s U F (f P) (f z) (f x) (f y) ↔ ReadPair s D E P z x y := by
  constructor
  · rintro ⟨a,ha,e,p⟩
    obtain ⟨b,hb,rfl⟩ := i.ontoOn hp ha
    exact ⟨b,hb,(i.edge hz hb.1 hb.1).mp e,(i.pair hx hy hb.1).mp p⟩
  · rintro ⟨a,ha,e,p⟩
    exact ⟨f a,i.onMap ha hp,(i.edge hz ha.1 ha.1).mpr e,(i.pair hx hy ha.1).mpr p⟩

theorem weak (hs : s.mem S D) (hp : s.mem P D) (w : Weak s D E S P) :
    Weak s U F (f S) (f P) := by
  obtain ⟨⟨x,hx⟩,ext,sub,sh,one,diag,un,lo,co,rt,⟨R,hR,meet⟩⟩ := w
  refine ⟨⟨_,i.onMap hx hs⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨f R,i.go hR,?_⟩⟩
  · intro u v hu hv e
    obtain ⟨a,ha,rfl⟩ := i.ontoOn hp hu
    obtain ⟨b,hb,rfl⟩ := i.ontoOn hp hv
    apply congrArg f
    apply ext a b ha hb
    intro t ht
    exact (i.test ht ha.1).symm.trans ((e _ (i.go ht)).trans (i.test ht hb.1))
  · intro u hu t ht a
    obtain ⟨b,hb,rfl⟩ := i.ontoOn hp hu
    obtain ⟨z,hz,rfl⟩ := i.onto t ht
    exact (i.test hz hs).mpr (sub _ hb _ hz ((i.test hz hb.1).mp a))
  · intro u v hu hv
    obtain ⟨a,ha,rfl⟩ := i.ontoOn hp hu
    obtain ⟨b,hb,rfl⟩ := i.ontoOn hp hv
    apply i.collects hs hp (sh a b ha hb)
    exact fun _ hz => or_congr (not_congr (i.test hz.1 ha.1)) (not_congr (i.test hz.1 hb.1))
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := i.ontoOn hs hu
    apply i.collects hs hp (one a ha)
    exact fun _ hz => i.eq hz.1 ha.1
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := i.onto u hu
    apply i.collects hs hp (diag a ha)
    exact fun _ hz => i.edge ha hz.1 hz.1
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := i.onto q hq
    apply i.collects hs hp (un a ha)
    intro z hz
    constructor
    · rintro ⟨v,hv,e,g⟩
      obtain ⟨b,hb,rfl⟩ := i.ontoOn hp hv
      exact ⟨b,hb,(i.edge ha hb.1 hb.1).mp e,(i.test hz.1 hb.1).mp g⟩
    · rintro ⟨b,hb,e,g⟩
      exact ⟨_,i.onMap hb hp,(i.edge ha hb.1 hb.1).mpr e,(i.test hz.1 hb.1).mpr g⟩
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := i.ontoOn hp hu
    apply i.loops hs (lo a ha)
    exact fun _ hz => i.test hz.1 ha.1
  · intro q r hq hr
    obtain ⟨a,ha,rfl⟩ := i.onto q hq
    obtain ⟨b,hb,rfl⟩ := i.onto r hr
    apply i.loops hp (co a b ha hb)
    intro u hu
    constructor
    · rintro ⟨t,v,y,ht,hv,hy,p,c,d⟩
      obtain ⟨j,hj,rfl⟩ := i.ontoOn hs ht
      obtain ⟨k,hk,rfl⟩ := i.ontoOn hs hv
      obtain ⟨l,hl,rfl⟩ := i.ontoOn hs hy
      exact ⟨j,k,l,hj,hk,hl,(i.pair hj.1 hl.1 hu.1).mp p,
        (i.read hp ha hj.1 hk.1).mp c,(i.read hp hb hk.1 hl.1).mp d⟩
    · rintro ⟨j,k,l,hj,hk,hl,p,c,d⟩
      exact ⟨_,_,_,i.onMap hj hs,i.onMap hk hs,i.onMap hl hs,(i.pair hj.1 hl.1 hu.1).mpr p,
        (i.read hp ha hj.1 hk.1).mpr c,(i.read hp hb hk.1 hl.1).mpr d⟩
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := i.onto q hq
    apply i.loops hp (rt a ha)
    intro u hu
    constructor
    · rintro ⟨t,v,ht,hv,p,e⟩
      obtain ⟨j,hj,rfl⟩ := i.ontoOn hs ht
      obtain ⟨k,hk,rfl⟩ := i.ontoOn hs hv
      exact ⟨_,_,hj,hk,(i.pair hj.1 hk.1 hu.1).mp p,(i.edge ha hj.1 hk.1).mp e⟩
    · rintro ⟨j,k,hj,hk,p,e⟩
      exact ⟨_,_,i.onMap hj hs,i.onMap hk hs,(i.pair hj.1 hk.1 hu.1).mpr p,
        (i.edge ha hj.1 hk.1).mpr e⟩
  · intro u v hu hv
    obtain ⟨a,ha,rfl⟩ := i.ontoOn hp hu
    obtain ⟨b,hb,rfl⟩ := i.ontoOn hp hv
    exact (i.edge hR ha.1 hb.1).trans ((meet _ _ ha hb).trans (i.overlaps ha.1 hb.1).symm)

end Iso
end ZF.Relabel

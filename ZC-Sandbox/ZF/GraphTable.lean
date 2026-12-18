import ZF.GraphLists

/-!
# A bounded table of vertices
A vertex has a birth time i, colour c, address label b and a finite
contact set Y. The latter can contain arbitrary addresses. Only contacts
with actual vertices of lower birth time are tested for adjacency.
-/

namespace ZF.Ray
open Stage Window Code
variable {M : Type} (s : Str M)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def Cell (v i c b Y : M) := s.pair v (s.pair i (s.pair c (s.pair b Y)))

def Node (T v i c b Y : M) := s.mem (Cell s v i c b Y) T

def Table (N C H W T : M) :=
  Sub s W H ∧
  (∀ v, s.mem v W ↔ ∃ i c b Y, Node s T v i c b Y) ∧
  (∀ v i c b Y, Node s T v i c b Y →
    s.mem i N ∧ s.mem c C ∧ s.mem b H ∧ KFinite s Y ∧ Sub s Y H) ∧
  (∀ v i j c d b a X Y, Node s T v i c b X → Node s T v j d a Y →
    i = j ∧ c = d ∧ b = a ∧ X = Y) ∧
  (∀ i c b Y, s.mem i N → s.mem c C → s.mem b H → KFinite s Y →
    Sub s Y H → ∃ v, Node s T v i c b Y)

def Raw (N C H G L v i c b Y : M) :=
  s.mem i N ∧ s.mem c C ∧
  ∃ u x y p q, Graph s L u Y ∧ Atom s i x ∧ Atom s c y ∧
    Enc s H G b u p ∧ Enc s H G y p q ∧ Enc s H G x q v

variable {s} {N C H G L T W v i j c d a b X Y : M}

theorem atom_inj (h : Models s) {x} (hi : Atom s i x) (hj : Atom s j x) : i = j :=
  (h.pair_inj.mp ((hj _).mp ((hi _).mpr rfl))).1

theorem rawUnique (h : Models s) (ad : Admissible s H G)
    (cat : Catalogue s H G L) (hx : Raw s N C H G L v i c b X)
    (hy : Raw s N C H G L v j d a Y) : i = j ∧ c = d ∧ b = a ∧ X = Y := by
  obtain ⟨_,_,u,x,y,p,q,ux,ix,cy,bu,yp,xq⟩ := hx
  obtain ⟨_,_,w,t,z,r,k,wy,jt,dz,aw,zr,tk⟩ := hy
  obtain ⟨rfl,rfl⟩ := ad.2.2.2 _ _ _ _ _ xq tk
  obtain ⟨rfl,rfl⟩ := ad.2.2.2 _ _ _ _ _ yp zr
  obtain ⟨rfl,rfl⟩ := ad.2.2.2 _ _ _ _ _ bu aw
  exact ⟨atom_inj h ix jt,atom_inj h cy dz,rfl,cat.functional ux wy⟩

theorem rawBox (h : Models s) (N C H G L : M) (cat : Catalogue s H G L) :
    ∃ Q, ∀ v i c b Y, Raw s N C H G L v i c b Y → s.mem (Cell s v i c b Y) Q := by
  obtain ⟨P,hp⟩ := h.power H
  obtain ⟨U,hu⟩ := pairBox h H P
  obtain ⟨V,hv⟩ := pairBox h C U
  obtain ⟨Z,hz⟩ := pairBox h N V
  obtain ⟨Q,hq⟩ := pairBox h H Z
  refine ⟨Q,?_⟩
  rintro v i c b Y ⟨ni,hc,u,x,y,p,q,uy,_,_,bu,_,xq⟩
  exact hq _ _ xq.2.2.1 (hz _ _ ni (hv _ _ hc (hu _ _ bu.1
    ((hp _).mpr ((cat _ _).mp uy).2.1))))

theorem rawCells (h : Models s) (N C H G L : M) (cat : Catalogue s H G L) :
    ∃ T, ∀ v i c b Y, Node s T v i c b Y ↔ Raw s N C H G L v i c b Y := by
  obtain ⟨Q,hq⟩ := rawBox h N C H G L cat
  obtain ⟨T,ht⟩ : ∃ T, ∀ z, s.mem z T ↔ s.mem z Q ∧
      ∃ v i c b Y, z = Cell s v i c b Y ∧ Raw s N C H G L v i c b Y := by separate_fo h
  refine ⟨T,fun v i c b Y => (ht _).trans ⟨?_,fun r => ⟨hq _ _ _ _ _ r,_,_,_,_,_,rfl,r⟩⟩⟩
  rintro ⟨_,v',i',c',b',Y',he,r⟩
  obtain ⟨rfl,eq⟩ := h.pair_inj.mp he
  obtain ⟨rfl,eq₂⟩ := h.pair_inj.mp eq
  obtain ⟨rfl,eq₃⟩ := h.pair_inj.mp eq₂
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq₃
  exact r

theorem table (h : Models s) (hn : Omega s N) (C : M) :
    ∃ H W T, s.mem s.zero H ∧ Table s N C H W T := by
  obtain ⟨D,hD⟩ := h.binUnion N C
  obtain ⟨H,G,ad,big⟩ := Addr.big h ((hD _).mpr (.inl ((hn _).mpr (numZero s))))
  obtain ⟨L,cat⟩ := catalogue h H G
  obtain ⟨T,ht⟩ := rawCells h N C H G L cat
  obtain ⟨W,hw⟩ : ∃ W, ∀ v, s.mem v W ↔ s.mem v H ∧
      ∃ i c b Y, Node s T v i c b Y := by separate_fo h
  refine ⟨H,W,T,ad.1,fun v hv => ((hw _).mp hv).1,?_,?_,?_,?_⟩
  · intro v
    refine (hw _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨i,c,b,Y,m⟩ := e
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,xq⟩ := (ht _ _ _ _ _).mp m
    exact xq.2.2.1
  · intro v i c b Y m
    obtain ⟨ni,hc,u,_,_,_,_,uy,_,_,bu,_,_⟩ := (ht _ _ _ _ _).mp m
    obtain ⟨fin,sub,_⟩ := (cat _ _).mp uy
    exact ⟨ni,hc,bu.1,fin,sub⟩
  · intro v i j c d b a X Y m l
    exact rawUnique h ad cat ((ht _ _ _ _ _).mp m) ((ht _ _ _ _ _).mp l)
  · intro i c b Y ni hc hb fin sub
    obtain ⟨u,hu,uy⟩ := cat.code h ad fin sub
    obtain ⟨x,hx,ix⟩ := big i ((hD _).mpr (.inl ni))
    obtain ⟨y,hy,cy⟩ := big c ((hD _).mpr (.inr hc))
    obtain ⟨p,bu,_⟩ := ad.2.1 b u hb hu
    obtain ⟨q,yp,_⟩ := ad.2.1 y p hy bu.2.2.1
    obtain ⟨v,xq,_⟩ := ad.2.1 x q hx yp.2.2.1
    exact ⟨v,(ht _ _ _ _ _).mpr ⟨ni,hc,u,x,y,p,q,uy,ix,cy,bu,yp,xq⟩⟩

theorem Table.mem (t : Table s N C H W T) (m : Node s T v i c b X) : s.mem v W :=
  (t.2.1 _).mpr ⟨_,_,_,_,m⟩

theorem Table.unique (t : Table s N C H W T) (m : Node s T v i c b X)
    (l : Node s T v j d a Y) : i = j ∧ c = d ∧ b = a ∧ X = Y :=
  t.2.2.2.1 _ _ _ _ _ _ _ _ _ m l

theorem Table.spec (t : Table s N C H W T) (m : Node s T v i c b Y) :
    s.mem i N ∧ s.mem c C ∧ s.mem b H ∧ KFinite s Y ∧ Sub s Y H :=
  t.2.2.1 _ _ _ _ _ m

end ZF.Ray

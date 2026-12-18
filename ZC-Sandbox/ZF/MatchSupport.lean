import ZF.MatchFits
import ZF.HomAction
namespace ZF.Factor
open Stage Hom Window Ray
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000
variable {M : Type} (s : Str M)

/-! Finite support for the typed operations. Actions and supports use
the internal graph automorphisms and finite vertex sets of Hom. -/

def Perm (X A g : M) :=
  (∀ x, s.mem x X → ∃ y, s.mem y X ∧ Acts s A g x y) ∧
  (∀ y, s.mem y X → ∃ x, s.mem x X ∧ Acts s A g x y) ∧
  (∀ x y, s.mem x X → Acts s A g x y → s.mem y X) ∧
  ∀ x y u v, s.mem x X → s.mem u X → Acts s A g x y → Acts s A g u v →
    (x = u ↔ y = v)

def Respects (X A Y B g : M) :=
  ∀ x y u v, s.mem x X → s.mem u Y → Acts s A g x y → Acts s B g u v →
    (s.mem x u ↔ s.mem y v)

def Stable (W C E X A H : M) (f : M → M → Prop) :=
  ∀ g, Auto s W C E g → Fixes s g H →
    ∀ x y u v, s.mem x X → s.mem u X → Acts s A g x y → Acts s A g u v →
      (f x u ↔ f y v)

def Stable1 (W C E X A H : M) (f : M → Prop) :=
  ∀ g, Auto s W C E g → Fixes s g H →
    ∀ x y, s.mem x X → Acts s A g x y → (f x ↔ f y)

def Sets (W C E X A Y : M) :=
  ∀ u, s.mem u Y ↔ Sub s u X ∧ ∃ H, UnarySupport s W C E X A u H

def Graphs (W C E X A Y L : M) :=
  ∀ R, s.mem R L ↔ Sub s R Y ∧ ∃ H, Small s W H ∧ Stable s W C E X A H (Test s X Y R)

def PairsIn (X Y : M) := ∀ x y, s.mem x X → s.mem y X → ∃ p, s.mem p Y ∧ Cut s X x y p

variable {s} {W C E X Y A B L T H D F R Q g x y z u v w m n p q N J K : M}

theorem perm (h : Models s) (t : Table s N J K W C) (a : Action s W C E X A)
    (ag : Auto s W C E g) : Perm s X A g := by
  obtain ⟨k,ak,invg⟩ := ag.inverse h
  have inv {x y} (hx : s.mem x X) (m : Acts s A g x y) : Acts s A k y x := by
    obtain ⟨p,ap,c⟩ := compose h t ag ak
    have fix : Fixes s p W := by
      intro w hw
      obtain ⟨v,gv⟩ := ag.2.1 _ hw
      exact c _ _ _ gv ((invg _ _).mpr gv)
    obtain ⟨z,_,e,f⟩ := a.split ag ak ap c hx (a.2.2 p ap fix x hx)
    exact (a.one ag hx e m) ▸ f
  refine ⟨fun _ => a.hit ag,?_,fun _ _ => a.mem ag,?_⟩
  · intro x hx
    obtain ⟨p,ap,c⟩ := compose h t ak ag
    have fix : Fixes s p W := by
      intro w hw
      obtain ⟨v,kv⟩ := ak.2.1 _ hw
      exact c _ _ _ kv ((invg _ _).mp kv)
    obtain ⟨z,hz,_,f⟩ := a.split ak ag ap c hx (a.2.2 p ap fix x hx)
    exact ⟨z,hz,f⟩
  · intro x y u v hx hu m n
    constructor
    · rintro rfl
      exact a.one ag hx m n
    · rintro rfl
      exact a.one ak (a.mem ag hx m) (inv hx m) (inv hu n)

theorem Perm.ex (a : Perm s X A g) {f r : M → Prop}
    (e : ∀ x y, s.mem x X → Acts s A g x y → (f x ↔ r y)) :
    (∃ x, s.mem x X ∧ f x) ↔ ∃ y, s.mem y X ∧ r y := by
  constructor
  · rintro ⟨x,hx,m⟩
    obtain ⟨y,hy,xy⟩ := a.1 _ hx
    exact ⟨y,hy,(e _ _ hx xy).mp m⟩
  · rintro ⟨y,hy,m⟩
    obtain ⟨x,hx,xy⟩ := a.2.1 _ hy
    exact ⟨x,hx,(e _ _ hx xy).mpr m⟩

theorem Perm.cut (a : Perm s X A g) (b : Respects s X A Y B g)
    (hx : s.mem x X) (hu : s.mem u X) (hp : s.mem p Y)
    (m : Acts s A g x y) (n : Acts s A g u v) (r : Acts s B g p q) :
    Cut s X x u p ↔ Cut s X y v q := by
  have i {w z} (hw : s.mem w X) (wz : Acts s A g w z) :=
    iff_congr (b _ _ _ _ hw hp wz r) (or_congr
      (a.2.2.2 _ _ _ _ hw hx wz m) (a.2.2.2 _ _ _ _ hw hu wz n))
  constructor
  · intro c z hz
    obtain ⟨w,hw,wz⟩ := a.2.1 _ hz
    exact (i hw wz).mp (c _ hw)
  · intro c w hw
    obtain ⟨z,hz,wz⟩ := a.1 _ hw
    exact (i hw wz).mpr (c _ hz)

theorem Sets.trace (a : Sets s W C E X A Y)
    {f : M → Prop} (e : ∃ r, ∀ z, s.mem z r ↔ s.mem z X ∧ f z)
    (sh : Small s W H) (st : Stable1 s W C E X A H f)
    (pa : ∀ g, Auto s W C E g → Perm s X A g) : Trace s X Y f := by
  obtain ⟨r,hr⟩ := e
  have eq (z) (m : s.mem z X) := (hr z).trans (and_iff_right m)
  refine ⟨r,(a _).mpr ⟨fun _ m => ((hr _).mp m).1,H,sh,?_⟩,eq⟩
  intro g ag fg x y hx m
  exact (eq _ hx).trans ((st _ ag fg _ _ hx m).trans
    (eq _ ((pa g ag).2.2.1 _ _ hx m)).symm)

end ZF.Factor

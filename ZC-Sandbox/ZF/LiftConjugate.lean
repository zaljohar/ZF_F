import ZF.LiftTail

/-!
# Conjugating motions on finite sets

The tail correspondence is partial. Its conjugate with an automorphism
is an isometry on its domain. We first restrict to a finite set, then
extend only this finite isometry by homogeneity.
-/
namespace ZF.Hom.Tail
open Stage Ray Codes Window
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

def Conj (F k x y : M) :=
  ∃ a b, Graph s F x a ∧ Graph s k a b ∧ Graph s F y b

def Back (F k g L : M) := ∀ x y, s.mem x L → Graph s g x y → Conj s F k x y

variable {s} {N n f d b c i j k l m x y z w a o X C K R H W T E U V F L D g p : M}

theorem Corr.one (v : Corr s W T E U V F) (p : Graph s F x y) (q : Graph s F x z) :
    y = z := (v.2.2.2.2 _ _ _ _ p q).1.mp rfl

theorem Corr.image (v : Corr s W T E U V F) (h : Models s) (fl : KFinite s L) :
    ∃ D, Small s W D ∧ ∀ x y, s.mem x L → Graph s F x y → s.mem y D := by
  obtain ⟨A,fa,e⟩ := finiteRange (f:=F) h fl (fun _ _ _ => v.one)
  obtain ⟨D,d⟩ : ∃ D, ∀ x, s.mem x D ↔ s.mem x A ∧ s.mem x W := by separate_fo h
  exact ⟨D,⟨subsetFin h fa (fun _ m => ((d _).mp m).1),fun _ m => ((d _).mp m).2⟩,
    fun _ _ hx xy => (d _).mpr ⟨e _ _ hx xy,(v.1.ends h xy).2⟩⟩

theorem Corr.conj (v : Corr s W T E U V F) (h : Models s) (ak : Auto s W T E k)
    (L : M) : ∃ p, Isometry s W T E p ∧
      (∀ z, s.mem z p → ∃ x y, z = s.pair x y ∧ s.mem x L) ∧
      ∀ x y, Graph s p x y ↔ s.mem x L ∧ Conj s F k x y := by
  obtain ⟨B,hB⟩ := product h W W
  obtain ⟨p,hp⟩ : ∃ p, ∀ z, s.mem z p ↔ s.mem z B ∧
    ∃ x y, z = s.pair x y ∧ s.mem x L ∧ Conj s F k x y := by separate_fo h
  have e : ∀ x y, Graph s p x y ↔ s.mem x L ∧ Conj s F k x y := by
    intro x y
    refine (hp _).trans ⟨?_,?_⟩
    · rintro ⟨_,i,j,eq,r⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact r
    · intro r
      refine ⟨(hB _).mpr ?_,x,y,rfl,r⟩
      obtain ⟨_,_,_,xa,_,yb⟩ := r
      exact ⟨x,y,(v.1.ends h xa).1,(v.1.ends h yb).1,rfl⟩
  refine ⟨p,⟨fun _ r => (hB _).mp ((hp _).mp r).1,?_,?_⟩,?_,e⟩
  · intro x y xy
    obtain ⟨_,a,b,xa,ab,yb⟩ := (e _ _).mp xy
    exact (v.2.2.2.2 _ _ _ _ xa yb).2.2.mpr (ak.1.2.1 _ _ ab)
  · intro x y z w xy zw
    obtain ⟨_,a,b,xa,ab,yb⟩ := (e _ _).mp xy
    obtain ⟨_,i,j,zi,ij,wj⟩ := (e _ _).mp zw
    obtain ⟨eq,adj,_⟩ := v.2.2.2.2 _ _ _ _ xa zi
    obtain ⟨eq',adj',_⟩ := v.2.2.2.2 _ _ _ _ yb wj
    obtain ⟨d,t⟩ := ak.1.2.2 _ _ _ _ ab ij
    exact ⟨eq.trans (d.trans eq'.symm),adj.trans (t.trans adj'.symm)⟩
  · intro z hz
    obtain ⟨_,x,y,eq,hx,_⟩ := (hp _).mp hz
    exact ⟨x,y,eq,hx⟩

theorem Corr.pull (v : Corr s W T E U V F) (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E) (inv : Invariant s W T E V)
    (fl : KFinite s L) (ex : ∀ x, s.mem x L → Expanded s E U x) :
    ∃ D, Small s W D ∧ ∀ k, Auto s W T E k → Fixes s k D →
      ∀ J, Small s U J → ∃ g, Auto s W T E g ∧ Fixes s g L ∧ Back s F k g J := by
  obtain ⟨D,d,im⟩ := v.image h fl
  refine ⟨D,d,?_⟩
  intro k ak fix J sj
  obtain ⟨S,r⟩ := h.binUnion L J
  obtain ⟨p,iso,bound,e⟩ := v.conj h ak S
  have fs := joinFin h fl sj.1 r
  obtain ⟨A,fa,ra⟩ := finiteRange (f:=p) h fs
    (fun _ _ _ a b => (iso.2.2 _ _ _ _ a b).1.mp rfl)
  obtain ⟨B,hB⟩ := product h S A
  have fp : KFinite s p := by
    refine subsetFin h (productFin h fs fa hB) ?_
    intro z hz
    obtain ⟨x,y,rfl,hx⟩ := bound _ hz
    exact (hB _).mpr ⟨x,y,hx,ra _ _ hx hz,rfl⟩
  obtain ⟨g,pg,ag⟩ := extend_auto h hn law fp iso
  refine ⟨g,ag,?_,?_⟩
  · intro x hx
    obtain ⟨a,xa⟩ := v.2.1 _ (ex _ hx)
    exact pg _ ((e _ _).mpr ⟨(r _).mpr (.inl hx),a,a,xa,fix _ (im _ _ hx xa),xa⟩)
  · intro x y hx xy
    obtain ⟨a,xa⟩ := v.2.1 _ (.inl (sj.2 _ hx))
    obtain ⟨b,ab⟩ := ak.2.1 _ (v.1.ends h xa).2
    have va := (v.2.2.2.1 _ _ xa).mp (sj.2 _ hx)
    obtain ⟨z,zb⟩ := v.2.2.1 _ (.inl (inv.2 _ _ _ ak va ab))
    have t : Conj s F k x z := ⟨a,b,xa,ab,zb⟩
    have xz : Graph s g x z := pg _ ((e _ _).mpr ⟨(r _).mpr (.inr hx),t⟩)
    exact ag.one xz xy ▸ t

theorem Corr.square (v : Corr s W T E U V F) (ak : Auto s W T E k)
    (m : Conj s F k x y) (xa : Graph s F x a) (ab : Graph s k a b) : Graph s F y b := by
  obtain ⟨i,j,xi,ij,yj⟩ := m
  obtain rfl := v.one xa xi
  exact ak.one ij ab ▸ yj

end ZF.Hom.Tail

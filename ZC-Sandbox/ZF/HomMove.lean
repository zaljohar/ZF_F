import ZF.HomFinite

/-!
# Finite pointwise stabilizers and one-vertex motions

All automorphisms here are sets of ordered pairs in the structure.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 7000000
set_option maxRecDepth 34000
variable {M : Type} (s : Str M)

def Fixes (g L : M) := ∀ x, s.mem x L → Graph s g x x
def Comp (g k p : M) := ∀ x y z, Graph s g x y → Graph s k y z → Graph s p x z
def Agree (g k L : M) := ∀ x y, s.mem x L → Graph s g x y → Graph s k x y
def Small (W L : M) := KFinite s L ∧ Sub s L W
def Erase (L v F : M) := ∀ w, s.mem w F ↔ s.mem w L ∧ ¬ w = v

variable {s} {N C K H W T E L F D x y z u v g p k f : M}

theorem Small.erase (l : Small s W L) (h : Models s) (e : Erase s L v F) :
    Small s W F := by
  have i : Sub s F L := fun _ a => ((e _).mp a).1
  exact ⟨subsetFin h l.1 i,fun _ a => l.2 _ (i _ a)⟩

theorem Small.join (l : Small s W L) (h : Models s) (d : Small s W D) (j : Join s L D F) :
    Small s W F := ⟨joinFin h l.1 d.1 j,fun x a => ((j x).mp a).elim (l.2 x) (d.2 x)⟩

theorem SameColour.symm (a : SameColour s T x y) : SameColour s T y x := by
  obtain ⟨_,_,_,_,_,_,_,nx,ny⟩ := a
  exact ⟨_,_,_,_,_,_,_,ny,nx⟩

theorem SameColour.trans (a : SameColour s T x y) (b : SameColour s T y z)
    (t : Table s N C H W T) : SameColour s T x z := by
  obtain ⟨_,_,_,_,_,_,_,nx,ny⟩ := a
  obtain ⟨_,_,_,_,_,_,_,ny',nz⟩ := b
  obtain rfl := (t.unique ny ny').2.1
  exact ⟨_,_,_,_,_,_,_,nx,nz⟩

theorem SameColour.independent (a : SameColour s T x y) (h : Models s)
    (law : LocalLaws s N C K H W T E) (irr : ∀ c, s.mem c C → ¬ Graph s K c c) :
    ¬Graph s E x y := by
  obtain ⟨_,_,_,_,_,_,_,nx,ny⟩ := a
  exact fun e => irr _ (law.2.1.spec nx).2.1
    (((law.2.2.1.contact h law.2.1 nx ny).mp e).1)

theorem SameColour.ends (a : SameColour s T x y) (t : Table s N C H W T) :
    s.mem x W ∧ s.mem y W := by
  obtain ⟨_,_,_,_,_,_,_,nx,ny⟩ := a
  exact ⟨t.mem nx,t.mem ny⟩

theorem Auto.one (a : Auto s W T E g) (xy : Graph s g x y) (xz : Graph s g x z) : y = z :=
  (a.1.2.2 _ _ _ _ xy xz).1.mp rfl

theorem Auto.inj (a : Auto s W T E g) (xy : Graph s g x y) (zy : Graph s g z y) : x = z :=
  (a.1.2.2 _ _ _ _ xy zy).1.mpr rfl

theorem Auto.inverse (a : Auto s W T E g) (h : Models s) :
    ∃ k, Auto s W T E k ∧ Reverse s g k := by
  obtain ⟨k,pk,r⟩ := reverse h a.1.1
  refine ⟨k,⟨⟨pk,?_,?_⟩,?_,?_⟩,r⟩
  · exact fun _ _ e => (a.1.2.1 _ _ ((r _ _).mp e)).symm
  · intro y x v u yx vu
    obtain ⟨eq,ed⟩ := a.1.2.2 _ _ _ _ ((r _ _).mp yx) ((r _ _).mp vu)
    exact ⟨eq.symm,ed.symm⟩
  · intro y wy
    obtain ⟨x,xy⟩ := a.2.2 _ wy
    exact ⟨x,(r _ _).mpr xy⟩
  · intro x wx
    obtain ⟨y,xy⟩ := a.2.1 _ wx
    exact ⟨y,(r _ _).mpr xy⟩

theorem compose (h : Models s) (t : Table s N C H W T)
    (a : Auto s W T E g) (b : Auto s W T E k) :
    ∃ p, Auto s W T E p ∧ Comp s g k p := by
  obtain ⟨B,hB⟩ := product h W W
  obtain ⟨p,hp⟩ : ∃ p, ∀ z, s.mem z p ↔ s.mem z B ∧
    ∃ x y u, z = s.pair x u ∧ Graph s g x y ∧ Graph s k y u := by separate_fo h
  have c : Comp s g k p := fun x y u xy yu =>
    (hp _).mpr ⟨(hB _).mpr ⟨_,_,(a.1.1.ends h xy).1,(b.1.1.ends h yu).2,rfl⟩,x,y,u,rfl,xy,yu⟩
  have decomp (x u) (xu : Graph s p x u) : ∃ y, Graph s g x y ∧ Graph s k y u := by
    obtain ⟨_,i,j,m,e,ij,jm⟩ := (hp _).mp xu
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨j,ij,jm⟩
  refine ⟨p,⟨⟨fun _ e => (hB _).mp ((hp _).mp e).1,?_,?_⟩,?_,?_⟩,c⟩
  · intro x u xu
    obtain ⟨y,xy,yu⟩ := decomp x u xu
    exact (a.1.2.1 _ _ xy).trans (b.1.2.1 _ _ yu) t
  · intro x u i m xu im
    obtain ⟨y,xy,yu⟩ := decomp x u xu
    obtain ⟨j,ij,jm⟩ := decomp i m im
    obtain ⟨eq,ed⟩ := a.1.2.2 _ _ _ _ xy ij
    obtain ⟨eq',ed'⟩ := b.1.2.2 _ _ _ _ yu jm
    exact ⟨eq.trans eq',ed.trans ed'⟩
  · intro x wx
    obtain ⟨y,xy⟩ := a.2.1 _ wx
    obtain ⟨u,yu⟩ := b.2.1 _ (a.1.1.ends h xy).2
    exact ⟨u,c _ _ _ xy yu⟩
  · intro u wu
    obtain ⟨y,yu⟩ := b.2.2 _ wu
    obtain ⟨x,xy⟩ := a.2.2 _ (b.1.1.ends h yu).1
    exact ⟨x,c _ _ _ xy yu⟩

/-- If two motions agree on L, then the second followed by the inverse
of the first (or conversely) fixes L pointwise. -/
theorem factor (h : Models s) (t : Table s N C H W T)
    (a : Auto s W T E g) (b : Auto s W T E k) (l : Sub s L W) (e : Agree s g k L) :
    ∃ p, Auto s W T E p ∧ Fixes s p L ∧ Comp s p k g := by
  obtain ⟨u,bu,r⟩ := b.inverse h
  obtain ⟨p,ap,c⟩ := compose h t a bu
  refine ⟨p,ap,?_,?_⟩
  · intro x lx
    obtain ⟨y,xy⟩ := a.2.1 _ (l _ lx)
    exact c _ _ _ xy ((r _ _).mpr (e _ _ lx xy))
  · intro x y z xy yz
    obtain ⟨w,xw⟩ := a.2.1 _ (ap.1.1.ends h xy).1
    obtain ⟨i,iw⟩ := b.2.2 _ (a.1.1.ends h xw).2
    obtain rfl := ap.one xy (c _ _ _ xw ((r _ _).mpr iw))
    obtain rfl := b.one yz iw
    exact xw

theorem move (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (l : Small s W L) (out : ¬s.mem x L) (out' : ¬s.mem y L)
    (col : SameColour s T x y) (pat : ∀ w, s.mem w L → (Graph s E x w ↔ Graph s E y w)) :
    ∃ g, Auto s W T E g ∧ Fixes s g L ∧ Graph s g x y := by
  obtain ⟨d,pd,diag⟩ := diagonal h L
  obtain ⟨B,hB⟩ := product h L L
  have fd := subsetFin h (productFin h l.1 l.1 hB) (B := d) (fun _ z => (hB _).mpr (pd _ z))
  obtain ⟨f,af⟩ := h.adjoin d (s.pair x y)
  obtain ⟨wx,wy⟩ := col.ends law.2.1
  have split (u v) (uv : Graph s f u v) : (s.mem u L ∧ u = v) ∨ (u = x ∧ v = y) :=
    ((af _).mp uv).imp (diag _ _).mp h.pair_inj.mp
  have iso : Isometry s W T E f := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rcases (af _).mp hz with old|rfl
      · obtain ⟨a,b,la,lb,rfl⟩ := pd _ old
        exact ⟨_,_,l.2 _ la,l.2 _ lb,rfl⟩
      · exact ⟨_,_,wx,wy,rfl⟩
    · intro u v uv
      rcases split _ _ uv with ⟨lu,rfl⟩|⟨rfl,rfl⟩
      · obtain ⟨_,_,_,_,nu⟩ := (law.2.1.2.1 _).mp (l.2 _ lu)
        exact ⟨_,_,_,_,_,_,_,nu,nu⟩
      · exact col
    · intro u v i j uv ij
      have sym := law.2.2.2.1
      rcases split _ _ uv with ⟨lu,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases split _ _ ij with ⟨li,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨Iff.rfl,Iff.rfl⟩
      · refine ⟨iff_of_false (fun e => out (e ▸ lu)) (fun e => out' (e ▸ lu)),?_⟩
        exact ⟨fun q => sym _ _ ((pat _ lu).mp (sym _ _ q)),fun q => sym _ _ ((pat _ lu).mpr (sym _ _ q))⟩
      · exact ⟨iff_of_false (fun e => out (e.symm ▸ li)) (fun e => out' (e.symm ▸ li)),pat _ li⟩
      · exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,iff_of_false (law.2.2.2.2.1 _) (law.2.2.2.2.1 _)⟩
  obtain ⟨g,fg,a⟩ := extend_auto h hn law (addFin fd af) iso
  exact ⟨g,a,fun z lz => fg _ ((af _).mpr (.inl ((diag _ _).mpr ⟨lz,rfl⟩))),
    fg _ ((af _).mpr (.inr rfl))⟩

theorem fresh_move (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (l : Small s W L) (wx : s.mem x W) (out : ¬s.mem x L) :
    ∃ g y, Auto s W T E g ∧ Fixes s g L ∧ Graph s g x y ∧ ¬y = x := by
  obtain ⟨i,c,b,X,nx⟩ := (law.2.1.2.1 _).mp wx
  obtain ⟨U,au⟩ := h.adjoin L x
  obtain ⟨P,hP⟩ : ∃ P, ∀ w, s.mem w P ↔ s.mem w U ∧ Graph s E x w := by separate_fo h
  have cc := (law.2.1.spec nx).2.1
  obtain ⟨y,j,a,Y,wy,nu,ny,_,adj⟩ := law.2.2.2.2.2.2.2 c U P cc
    (addFin l.1 au) (sub_add l.2 wx au) (fun _ hw => ((hP _).mp hw).1)
  have nl : ¬s.mem y L := fun ly => nu ((au _).mpr (.inl ly))
  have neq : ¬y = x := fun e => nu ((au _).mpr (.inr e))
  have pat (w) (lw : s.mem w L) : Graph s E x w ↔ Graph s E y w := by
    obtain ⟨_,_,_,_,nw⟩ := (law.2.1.2.1 _).mp (l.2 _ lw)
    have uw := (au _).mpr (.inl lw)
    rw [adj w _ _ _ _ uw nw,hP]
    exact ⟨fun e => ⟨((law.2.2.1.contact h law.2.1 nx nw).mp e).1,uw,e⟩,fun e => e.2.2⟩
  obtain ⟨g,ag,fg,xy⟩ := move h hn law l out nl ⟨_,_,_,_,_,_,_,nx,ny⟩ pat
  exact ⟨g,y,ag,fg,xy,neq⟩

end ZF.Hom

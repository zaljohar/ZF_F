import ZF.Passage
import ZF.Window

/-!
Finite approximations to a numbered substructure. An embedding can be
extended over a larger finite set by internal finite induction. In this
way the eventual enumeration requires no pairing arithmetic on ω.
-/
namespace ZF.Skolem
open Stage Codes Window
variable {M : Type} (s : Str M)

def Emb (N A e : M) :=
  (∀ x, s.mem x A → ∃ i, s.mem i N ∧ ∀ j, Graph s e x j ↔ j = i) ∧
  ∀ x y i, s.mem x A → s.mem y A → Graph s e x i → Graph s e y i → x = y

def FinIn (D X : M) := KFinite s X ∧ Sub s X D

def Maps (N D X e : M) :=
  FinIn s D X ∧ Emb s N X e ∧ (∀ t, s.mem t e → InProduct s X N t)

variable {s} {N D X Y e f : M}

theorem emptySub (h : Models s) (X : M) : Sub s s.zero X :=
  fun x hx => (h.empty x hx).elim

theorem emptyMaps (h : Models s) (N D : M) : Maps s N D s.zero s.zero :=
  ⟨⟨emptyFin _,emptySub h _⟩,
    ⟨fun x hx => (h.empty x hx).elim,fun x _ _ hx => (h.empty x hx).elim⟩,
    fun x hx => (h.empty x hx).elim⟩

theorem fresh (h : Models s) (hn : Omega s N) (m : Maps s N D X e) :
    ∃ i, s.mem i N ∧ ∀ x, s.mem x X → ¬ Graph s e x i := by
  obtain ⟨n,nn,lim⟩ := hasLimit h m.1.1
  obtain ⟨U,u⟩ := pairBox h n X
  obtain ⟨R,r⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t U ∧
      ∃ i x, t = s.pair i x ∧ Graph s e x i := by separate_fo h
  apply Classical.byContradiction
  intro bad
  apply lim R
  constructor
  · intro i ni
    apply Classical.byContradiction
    intro no
    exact bad ⟨i,(hn i).mpr (numLt h nn ni),fun x hx q =>
      no ⟨x,hx,(r _).mpr ⟨u i x ni hx,i,x,rfl,q⟩⟩⟩
  · intro i j x _ _ hx ix jx
    obtain ⟨_,a,b,p,ba⟩ := (r _).mp ix
    obtain ⟨_,c,d,q,dc⟩ := (r _).mp jx
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp q
    obtain ⟨_,_,out⟩ := m.2.1.1 x hx
    exact ((out _).mp ba).trans ((out _).mp dc).symm

theorem extendOne (h : Models s) (hn : Omega s N) (m : Maps s N D X e)
    {a} (ha : s.mem a D) (add : AddOne s X a Y) :
    ∃ f, Maps s N D Y f ∧ Sub s e f := by
  by_cases old : s.mem a X
  · have eq : Y = X := h.ext fun z => (add _).trans
      ⟨fun l => l.elim id (fun ez => ez.symm ▸ old), Or.inl⟩
    subst Y
    exact ⟨e,m,fun _ => id⟩
  obtain ⟨i,hi,fr⟩ := fresh h hn m
  obtain ⟨f,ff⟩ := h.adjoin e (s.pair a i)
  have pre {x j} (hx : s.mem x X) : Graph s f x j ↔ Graph s e x j :=
    (ff _).trans (or_iff_left (fun eq => old ((h.pair_inj.mp eq).1 ▸ hx)))
  have atA (j) : Graph s f a j ↔ j = i := by
    rw [Graph,ff,h.pair_inj]
    refine ⟨?_,fun e => .inr ⟨rfl,e⟩⟩
    rintro (m'|eq)
    · obtain ⟨x,_,hx,_,q⟩ := m.2.2 _ m'
      obtain ⟨rfl,_⟩ := h.pair_inj.mp q
      exact (old hx).elim
    · exact eq.2
  refine ⟨f,⟨⟨addFin m.1.1 add,sub_add m.1.2 ha add⟩,⟨?_,?_⟩,?_⟩,
    fun t ht => (ff t).mpr (.inl ht)⟩
  · intro x hx
    rcases (add x).mp hx with o|rfl
    · obtain ⟨j,hj,ej⟩ := m.2.1.1 _ o
      exact ⟨j,hj,fun k => (pre o).trans (ej k)⟩
    · exact ⟨i,hi,atA⟩
  · intro x y j hx hy xj yj
    rcases (add x).mp hx with a'|rfl <;> rcases (add y).mp hy with b'|rfl
    · exact m.2.1.2 _ _ _ a' b' ((pre a').mp xj) ((pre b').mp yj)
    · exact (fr _ a' (((atA j).mp yj) ▸ (pre a').mp xj)).elim
    · exact (fr _ b' (((atA j).mp xj) ▸ (pre b').mp yj)).elim
    · rfl
  · intro t ht
    rcases (ff t).mp ht with l|rfl
    · obtain ⟨x,j,hx,hj,rfl⟩ := m.2.2 _ l
      exact ⟨x,j,(add _).mpr (.inl hx),hj,rfl⟩
    · exact ⟨a,i,(add _).mpr (.inr rfl),hi,rfl⟩

theorem extend (h : Models s) (hn : Omega s N) (m : Maps s N D X e)
    (v : FinIn s D Y) (xy : Sub s X Y) : ∃ f, Maps s N D Y f ∧ Sub s e f := by
  obtain ⟨U,hu⟩ := h.power Y
  obtain ⟨W,hw⟩ : ∃ W, ∀ t, s.mem t W ↔ s.mem t U ∧
      ∃ Z f, Join s X t Z ∧ Maps s N D Z f ∧ Sub s e f := by separate_fo h
  have z : s.mem s.zero W :=
    (hw _).mpr ⟨(hu _).mpr (emptySub h _),X,e,fun t => (or_iff_left (h.empty t)).symm,m,fun _ => id⟩
  have sc : ClosedUnder s Y W := by
    intro t a r ht ha add
    obtain ⟨up,Z,f,j,mm,ef⟩ := (hw _).mp ht
    obtain ⟨L,al⟩ := h.adjoin Z a
    obtain ⟨g,mg,fg⟩ := extendOne h hn mm (v.2 _ ha) al
    refine (hw _).mpr ⟨(hu _).mpr (sub_add ((hu _).mp up) ha add),L,g,?_,mg,
      fun q u => fg _ (ef q u)⟩
    intro x
    rw [al,j,add,or_assoc]
  obtain ⟨_,Z,g,j,m',eg⟩ := (hw _).mp (v.1 W z sc)
  have eq : Z = Y := h.ext fun t => (j _).trans ⟨fun a => a.elim (xy _) id,Or.inr⟩
  exact ⟨g,eq ▸ m',eg⟩

end ZF.Skolem

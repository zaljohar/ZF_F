import ZF.RecursionTable

/-! The union of all partial solutions. Agreement is proved on the least
pair-closed set by first-order Separation. -/
namespace ZF.TreeRec
variable {M : Type} {s : Str M} {H X U R A B D F G : M}

def Part (s : Str M) (H X U R A F : M) :=
  Sub s A H ∧ Down s A ∧ Sub s F U ∧
    ∀ x, s.mem x A → ∀ y, Eval s F x y ↔ s.mem y X ∧ Entry s R y x F

def Cover (s : Str M) (A B F G D : M) :=
  Down s D ∧ ∀ x, s.mem x D → s.mem x A → s.mem x B →
    ∀ y, Eval s F x y ↔ Eval s G x y

theorem down_adjoin (_h : CodeModels s) {C x : M} (hd : Down s D)
    (hr : Ready s D x) (hc : ∀ u, s.mem u C ↔ s.mem u D ∨ u = x) :
    Down s C := by
  intro a b hab
  have e : s.mem a D ∧ s.mem b D := by
    rcases (hc _).mp hab with he|he
    · exact hd a b he
    · exact hr a b he.symm
  exact ⟨(hc a).mpr (.inl e.1),(hc b).mpr (.inl e.2)⟩

theorem nextCover (h : CodeModels s) (op : Operator s H X U R)
    (f : Part s H X U R A F) (g : Part s H X U R B G)
    (cd : Cover s A B F G D) {x : M} (rd : Ready s D x) :
    ∃ C, s.mem x C ∧ Cover s A B F G C := by
  obtain ⟨C,hC⟩ := h.adjoin D x
  refine ⟨C,(hC x).mpr (.inr rfl),down_adjoin h cd.1 rd hC,?_⟩
  intro w hw ha hb y
  rcases (hC w).mp hw with hd | rfl
  · exact cd.2 w hd ha hb y
  obtain ⟨E,hE⟩ : ∃ E, ∀ u, s.mem u E ↔ s.mem u D ∧ (s.mem u A ∧ s.mem u B) := by
    code_sep h
  have closed : Down s E := by
    intro a b he
    obtain ⟨hd,ha',hb'⟩ := (hE _).mp he
    obtain ⟨da,db⟩ := cd.1 a b hd
    obtain ⟨aa,ab⟩ := f.2.1 a b ha'
    obtain ⟨ba,bb⟩ := g.2.1 a b hb'
    exact ⟨(hE _).mpr ⟨da,aa,ba⟩,(hE _).mpr ⟨db,ab,bb⟩⟩
  have ready : Ready s E w := by
    intro a b e
    obtain ⟨da,db⟩ := rd a b e
    obtain ⟨aa,ab⟩ := f.2.1 a b (e ▸ ha)
    obtain ⟨ba,bb⟩ := g.2.1 a b (e ▸ hb)
    exact ⟨(hE _).mpr ⟨da,aa,ba⟩,(hE _).mpr ⟨db,ab,bb⟩⟩
  have agree : Agree s F G E := by
    intro u z he
    obtain ⟨hd,ha',hb'⟩ := (hE _).mp he
    exact cd.2 u hd ha' hb' z
  rw [f.2.2.2 w ha y,g.2.2.2 w hb y]
  exact and_congr_right fun hy =>
    op.localEq w y F G E (f.1 _ ha) hy f.2.2.1 g.2.2.1 closed ready agree

theorem compatible (h : CodeModels s) (hh : Good s H) (op : Operator s H X U R)
    (f : Part s H X U R A F) (g : Part s H X U R B G)
    {x : M} (ha : s.mem x A) (hb : s.mem x B) (y : M) :
    Eval s F x y ↔ Eval s G x y := by
  obtain ⟨K,hK⟩ : ∃ K, ∀ u, s.mem u K ↔ s.mem u H ∧
      ∃ D, s.mem u D ∧ Cover s A B F G D := by code_sep h
  have hz : s.mem s.zero K := by
    have emp : Cover s A B F G s.zero :=
      ⟨fun a b h' => (h.empty _ h').elim,fun x h' => (h.empty _ h').elim⟩
    exact (hK _).mpr ⟨hh.1,nextCover h op f g emp
      (fun _ _ he => (h.pair_ne_zero _ _ he.symm).elim)⟩
  have hp (a b) (ha' : s.mem a K) (hb' : s.mem b K) : s.mem (s.pair a b) K := by
    obtain ⟨h₁,C,hC,c⟩ := (hK _).mp ha'
    obtain ⟨h₂,D,hD,d⟩ := (hK _).mp hb'
    obtain ⟨E,hE⟩ := h.binUnion C D
    have ce : Cover s A B F G E := by
      constructor
      · intro u v huv
        rcases (hE _).mp huv with e|e
        · obtain ⟨lu,lv⟩ := c.1 _ _ e
          exact ⟨(hE _).mpr (.inl lu),(hE _).mpr (.inl lv)⟩
        · obtain ⟨lu,lv⟩ := d.1 _ _ e
          exact ⟨(hE _).mpr (.inr lu),(hE _).mpr (.inr lv)⟩
      · intro w hw
        exact ((hE _).mp hw).elim (c.2 w) (d.2 w)
    refine (hK _).mpr ⟨hh.2.1 a b h₁ h₂,nextCover h op f g ce ?_⟩
    intro u v e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨(hE _).mpr (.inl hC),(hE _).mpr (.inr hD)⟩
  obtain ⟨_,C,hC,c⟩ := (hK _).mp (hh.2.2.2 K hz hp x (f.1 _ ha))
  exact c.2 x hC ha hb y

set_option maxHeartbeats 1200000 in
/-- Form the largest solution by taking the union of the partial solutions
on downward closed domains. Both unions are defined by Separation. -/
theorem maximal (h : CodeModels s) (hh : Good s H) (op : Operator s H X U R) :
    ∃ D G, Part s H X U R D G ∧
      ∀ A F, Part s H X U R A F → Sub s A D := by
  obtain ⟨K,hK⟩ : ∃ K, ∀ x, s.mem x K ↔ s.mem x H ∧
      ∃ A F, Part s H X U R A F ∧ s.mem x A := by code_sep h
  obtain ⟨L,hL⟩ : ∃ L, ∀ t, s.mem t L ↔ s.mem t U ∧
      ∃ A F x y, Part s H X U R A F ∧ s.mem x A ∧ t = s.pair x y ∧ Eval s F x y := by
    code_sep h
  have all (A F) (f : Part s H X U R A F) : Sub s A K :=
    fun x hx => (hK x).mpr ⟨f.1 _ hx,A,F,f,hx⟩
  have agree (A F) (f : Part s H X U R A F) : Agree s L F A := by
    intro x y hx
    constructor
    · intro hxy
      obtain ⟨_,B,G,u,w,g,hu,e,eval⟩ := (hL _).mp hxy
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact (compatible h hh op f g hx hu _).mpr eval
    · intro hxy
      exact (hL _).mpr ⟨f.2.2.1 _ hxy,A,F,x,y,f,hx,rfl,hxy⟩
  have sub : Sub s L U := fun t ht => ((hL _).mp ht).1
  refine ⟨K,L,⟨fun x hx => ((hK _).mp hx).1,?_,sub,?_⟩,all⟩
  · intro a b hab
    obtain ⟨_,A,F,f,hx⟩ := (hK _).mp hab
    obtain ⟨ha,hb⟩ := f.2.1 a b hx
    exact ⟨all _ _ f _ ha,all _ _ f _ hb⟩
  · intro x hx y
    obtain ⟨hx',A,F,f,hxa⟩ := (hK _).mp hx
    have agr := agree _ _ f
    rw [agr x y hxa,f.2.2.2 x hxa y]
    exact and_congr_right fun hy =>
      op.localEq x y F L A hx' hy f.2.2.1 sub f.2.1
        (fun a b he => f.2.1 _ _ (he ▸ hxa))
        (fun u w hu => (agr u w hu).symm)

end ZF.TreeRec

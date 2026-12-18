import ZF.RecursionPartial

/-! Bounded recursion with a reified recursion clause, including clauses
that read the arguments of a tagged binary expression. -/
namespace ZF.TreeRec
variable {M : Type} {s : Str M} {H X U R D G : M}

/-- A maximal downward closed solution contains any node whose children
are already in its domain. Only agreement on the old domain is used. -/
theorem extend (h : CodeModels s) (op : Operator s H X U R) (g : Part s H X U R D G)
    (hm : ∀ A F, Part s H X U R A F → Sub s A D)
    {x : M} (hx : s.mem x H) (rd : Ready s D x) : s.mem x D := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨y,⟨hy,he⟩,hu⟩ := op.total x G hx g.2.2.1
  obtain ⟨A,hA⟩ := h.adjoin D x
  obtain ⟨B,hB⟩ : ∃ B, ∀ t, s.mem t B ↔ s.mem t G ∧
      ¬ ∃ z, t = s.pair x z := by code_sep h
  obtain ⟨F,hF⟩ := h.adjoin B (s.pair x y)
  have sub : Sub s F U := by
    intro t ht
    rcases (hF _).mp ht with hb|rfl
    · exact g.2.2.1 _ ((hB _).mp hb).1
    · exact op.box _ _ hx hy
  have agree : Agree s G F D := by
    intro a z ha
    have ne : a ≠ x := fun e => hn (e ▸ ha)
    simp [Eval,hF,hB,h.pair_inj,ne]
  have localEq (a z) (ha : s.mem a H) (hz : s.mem z X) (r : Ready s D a) :=
    op.localEq a z G F D ha hz g.2.2.1 sub g.2.1 r agree
  have f : Part s H X U R A F := by
    refine ⟨?_,down_adjoin h g.2.1 rd hA,sub,?_⟩
    · intro t ht
      rcases (hA t).mp ht with hd|rfl
      · exact g.1 _ hd
      · exact hx
    · intro a ha z
      rcases (hA a).mp ha with hd|rfl
      · rw [← agree _ _ hd,g.2.2.2 a hd z]
        exact and_congr_right fun hz =>
          localEq a z (g.1 _ hd) hz (fun i j e => g.2.1 _ _ (e ▸ hd))
      · have eq : Eval s F a z ↔ z = y := by simp [Eval,hF,hB,h.pair_inj]
        rw [eq]
        constructor
        · rintro rfl
          exact ⟨hy,(localEq _ _ hx hy rd).mp he⟩
        · rintro ⟨hz,he'⟩
          exact hu z ⟨hz,(localEq _ _ hx hz rd).mpr he'⟩
  exact hn (hm _ _ f x ((hA x).mpr (.inr rfl)))

theorem solve (h : CodeModels s) (hh : Good s H) (op : Operator s H X U R) :
    ∃ G, Part s H X U R H G := by
  obtain ⟨D,G,g,hm⟩ := maximal h hh op
  have hz : s.mem s.zero D := extend h op g hm hh.1
    (fun a b he => (h.pair_ne_zero a b he.symm).elim)
  have hp (a b) (ha : s.mem a D) (hb : s.mem b D) : s.mem (s.pair a b) D := by
    apply extend h op g hm (hh.2.1 a b (g.1 _ ha) (g.1 _ hb))
    intro u v e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨ha,hb⟩
  have e : D = H := h.ext fun x => ⟨g.1 x,hh.2.2.2 D hz hp x⟩
  exact ⟨G,e ▸ g⟩

/-- Uniform recursion in *any* model satisfying the first-order ZC axioms.
The recursion clause depends on slot 0 (output), 1 (input tree), 2 (graph)
and any finite additional parameter list. Totality and locality are required
but no principle of recursion or axiom of well-foundedness outside the model
is assumed. -/
theorem recursion (h : CodeModels s) {H X : M} (hh : Good s H) {n : Nat}
    {P : {A : Type} → Str A → (Nat → A) → Prop} (q : Relation n P) (v : Nat → M)
    (ht : ∀ x G, s.mem x H → SingleValue (fun y => s.mem y X ∧ P s (put3 v y x G)))
    (hz : ∀ y F G, s.mem y X → (P s (put3 v y s.zero F) ↔ P s (put3 v y s.zero G)))
    (hp : ∀ a b y F G D, s.mem a H → s.mem b H → s.mem y X →
      Down s D → s.mem a D → s.mem b D → (∀ u w, s.mem u D → (Eval s F u w ↔ Eval s G u w)) →
      (P s (put3 v y (s.pair a b) F) ↔ P s (put3 v y (s.pair a b) G))) :
    ∃ G, FunOn s G H X ∧ ∀ x y, s.mem x H → s.mem y X →
      (Eval s G x y ↔ P s (put3 v y x G)) := by
  obtain ⟨U,R,op,hr⟩ := operator h hh q v ht hz hp
  obtain ⟨G,g⟩ := solve h hh op
  have eq (x y) (hx : s.mem x H) (hy : s.mem y X) :
      Eval s G x y ↔ P s (put3 v y x G) :=
    (g.2.2.2 x hx y).trans ((and_iff_right hy).trans (hr y x G hy hx g.2.2.1))
  refine ⟨G,?_,eq⟩
  intro x hx
  obtain ⟨y,⟨hy,he⟩,hu⟩ := ht x G hx
  exact ⟨y,⟨hy,(eq x y hx hy).mpr he⟩,
    fun z hz => hu z ⟨hz.1,(eq x z hx hz.1).mp hz.2⟩⟩

end ZF.TreeRec

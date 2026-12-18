import ZF.NormWorld

namespace ZF.Code.Norm
open Stage Inc Shift Lift
variable {M : Type} {s : Str M} {b u r a E L x y d e t v G P Q : M}

theorem Encoding.test (en : Encoding s u r E) {R : M → M → Prop} (h : Binary s u r R) :
    ∃ Q, s.mem Q u ∧ ∀ x d y e, Maps s u E x d → Maps s u E y e →
      (Edge s u r Q d e ↔ R x y) := by
  obtain ⟨A,hA,read⟩ := h
  obtain ⟨Q,hQ,k⟩ := en.2.2.2 _ hA
  exact ⟨Q,hQ,fun _ _ _ _ f g => (k _ _ _ _ f g).trans (read _ _ f.1 g.1)⟩

theorem Available.bot (w : Basis s u r) (hP : ∀ v, s.mem v a → ¬s.mem v P) :
    Available s b u r a P := by
  intro _ _ _
  obtain ⟨B,hB,test⟩ := compl w (allUnary w)
  exact ⟨B,hB,fun _ _ hv => ⟨fun h => ((test _ hv.1).mp h trivial).elim,
    fun h => (hP _ hv.2.1 h).elim⟩⟩

theorem Available.imp (w : Basis s u r) (p : Available s b u r a P)
    (q : Available s b u r a Q) (g : ∀ v, s.mem v a → (s.mem v G ↔ (s.mem v P → s.mem v Q))) :
    Available s b u r a G := by
  intro E L world
  obtain ⟨A,hA,pA⟩ := p E L world
  obtain ⟨B,hB,qB⟩ := q E L world
  obtain ⟨C,hC,test⟩ := compl w (meet w (mem_unary hA) (compl w (mem_unary hB)))
  refine ⟨C,hC,fun _ _ hv => ?_⟩
  apply (test _ hv.1).trans
  dsimp only
  rw [pA _ _ hv,qB _ _ hv,g _ hv.2.1]
  exact ⟨fun f h => Classical.byContradiction fun n => f ⟨h,n⟩,fun f h => h.2 (f h.1)⟩

theorem Available.atom {i j : M} (w : Basis s u r)
    (full : FullAssignments s b u a) (z : CodeModels s)
    (ni : (store s b).num i) (nj : (store s b).num j) {R : M → M → Prop}
    (hR : Binary s u r R) (p : ∀ v x y, s.mem v a → Graph s v i x → Graph s v j y →
      (s.mem v P ↔ R x y)) : Available s b u r a P := by
  intro E L world
  obtain ⟨I,hI,pi⟩ := world.2.2.2 _ ni
  obtain ⟨J,hJ,pj⟩ := world.2.2.2 _ nj
  obtain ⟨Q,hQ,rel⟩ := world.1.test hR
  have im := world.1.2.2.1
  have qr := bmeet w (edge_binary hQ) (square w im)
  have chain := prod w (edge_binary hI) qr
  have last := bmeet w (edge_binary hJ) (incident w im)
  obtain ⟨A,hA,test⟩ := domain w (bmeet w chain last)
  refine ⟨A,hA,?_⟩
  intro t v lab
  have nt : ¬ Image s u E t := by
    rintro ⟨x,h⟩
    exact world.2.2.1 _ _ lab (world.2.1 _ _ h)
  apply (test _ lab.1).trans
  constructor
  · rintro ⟨e,_,⟨d,_,h⟩,tj,_⟩
    rcases h with ⟨ti,de,⟨x,xd⟩,⟨y,ye⟩⟩|⟨_,_,_,et⟩
    · exact (p _ _ _ lab.2.1 ((pi _ _ _ _ lab xd).mp ti)
        ((pj _ _ _ _ lab ye).mp tj)).mpr ((rel _ _ _ _ xd ye).mp de)
    · exact (nt et).elim
  · intro pv
    have val := (full _).mp lab.2.1
    obtain ⟨x,hx⟩ := val.2.1 i ni
    obtain ⟨y,hy⟩ := val.2.1 j nj
    obtain ⟨d,xd⟩ := world.1.1 _ (val.typed z hx).2
    obtain ⟨e,ye⟩ := world.1.1 _ (val.typed z hy).2
    have de := (rel _ _ _ _ xd ye).mpr ((p _ _ _ lab.2.1 hx hy).mp pv)
    exact ⟨e,ye.2.1,⟨d,xd.2.1,.inl ⟨(pi _ _ _ _ lab xd).mpr hx,de,⟨x,xd⟩,⟨y,ye⟩⟩⟩,
      (pj _ _ _ _ lab ye).mpr hy,.inr ⟨y,ye⟩⟩

end ZF.Code.Norm

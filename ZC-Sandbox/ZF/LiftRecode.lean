import ZF.LiftLevels
import ZF.CodeCore

/-!
# Transporting the incidence basis across a change of pair coding

Membership of the outer universe is unchanged. The graph table is
rebuilt by Separation in the original language, using the defining
formula for the pair coding in the new language.
-/
namespace ZF.Code.Lift
open Stage Inc
variable {M : Type} {s t : Str M} {u r H G : M}

theorem transport (m : t.mem = s.mem) (w : Basis s u r) {r' : M}
    (dom : ∀ z, t.mem z r' → Codes.InProduct t u u z)
    (e : ∀ x y, Graph t r' x y ↔ Graph s r x y) : Basis t u r' := by
  refine ⟨dom,?_⟩
  simpa only [Edge, Pair, Overlap, e, m] using w.2

theorem recode (h : Models s) (a : Admissible s H G) (it : Code.Interprets s H G t)
    (w : Basis s u r) : ∃ r', Basis t u r' := by
  have z := it.core h a
  obtain ⟨B,hB⟩ := TreeRec.pairBox z u u
  unfold TreeRec.Eval at hB
  rw [it.1] at hB
  obtain ⟨r',e⟩ : ∃ r', ∀ z, s.mem z r' ↔ s.mem z B ∧
    ∃ x y, PairRule s H G x y z ∧ Graph s r x y := by separate_fo h
  have bounded : ∀ x y, Graph s r x y → s.mem x u ∧ s.mem y u := by
    intro x y xy
    obtain ⟨i,j,hi,hj,v⟩ := w.1 _ xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp v
    exact ⟨hi,hj⟩
  refine ⟨r',transport it.1 w ?_ ?_⟩
  · intro p hp
    rw [it.1] at hp
    obtain ⟨_,x,y,pr,g⟩ := (e _).mp hp
    obtain ⟨hx,hy⟩ := bounded x y g
    unfold Codes.InProduct
    rw [it.1]
    exact ⟨x,y,hx,hy,(it.2.2 _ _ _).mp pr⟩
  · intro x y
    change t.mem (t.pair x y) r' ↔ Graph s r x y
    rw [it.1,e]
    constructor
    · rintro ⟨_,i,j,pr,g⟩
      obtain ⟨rfl,rfl⟩ := z.pair_inj.mp ((it.2.2 _ _ _).mp pr)
      exact g
    · intro g
      obtain ⟨hx,hy⟩ := bounded x y g
      exact ⟨hB _ _ hx hy,x,y,(it.2.2 _ _ _).mpr rfl,g⟩

end ZF.Code.Lift


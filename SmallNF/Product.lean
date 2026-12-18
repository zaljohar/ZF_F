import SmallNF.Basic
import ZFF.Ultraproduct

/-!
Transfer of the two-domain requirements to a quotient of sections.
The unary and binary schemes use purely definable predicates in each
factor. There is no ambient set-theory hypothesis on the factors.
-/
namespace ZFF.Small
open UProd

theorem product (D : FreeFilter) {M : Nat → Type} (B : ∀ i, Base (M i))
    (S P : ∀ i, M i) (w : ∀ i, Weak (B i) (S i) (P i)) :
    Weak (UProd.base D B) (UProd.mk D S) (UProd.mk D P) := by
  have m := mem_mk D B
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine Transfer.of_each (D := D) (fun i => (w i).inhabited) ?_
    apply Transfer.ex S
    intro x
    exact m x S
  · refine Transfer.of_each (D := D) (fun i => (w i).ext) ?_
    apply Transfer.all S
    intro u
    apply Transfer.all S
    intro v
    refine Transfer.imp (m u P) (Transfer.imp (m v P) (Transfer.imp ?_ (mk_eq D u v)))
    apply Transfer.all S
    intro x
    exact Transfer.iff (m x u) (m x v)
  · refine Transfer.of_each (D := D) (fun i => (w i).sub) ?_
    apply Transfer.all S
    intro u
    exact Transfer.imp (m u P) (sub_mk D B u S)
  · intro φ hφ
    obtain ⟨f,hf,t⟩ := sectionPure D B S hφ
    refine Transfer.of_each (D := D) (fun i =>
      (w i).sep (fun x => f i (x,PUnit.unit)) (hf i)) ?_
    apply Transfer.ex S
    intro u
    refine Transfer.and (m u P) ?_
    apply Transfer.all S
    intro x
    exact Transfer.iff (m x u) (Transfer.and (m x S) (t (fun i => (x i,PUnit.unit))))
  · intro T hT φ hφ
    obtain ⟨U,rfl,hU⟩ : ∃ U : ∀ i, M i, T = mk D U ∧ ∀ i, U i = S i ∨ U i = P i := by
      rcases hT with h|h
      · exact ⟨S,h,fun _ => .inl rfl⟩
      · exact ⟨P,h,fun _ => .inr rfl⟩
    obtain ⟨f,hf,t⟩ := sectionPure D B S hφ
    have r (x y : ∀ i, M i) :
        Transfer D (φ (mk D x) (mk D y)) (fun i => f i (y i,x i,PUnit.unit)) :=
      t (fun i => (y i,x i,PUnit.unit))
    refine Transfer.of_each (D := D) (fun i =>
      (w i).graphs (U i) (hU i) (fun x y => f i (y,x,PUnit.unit)) (hf i)) ?_
    apply Transfer.ex S
    intro Q
    apply Transfer.all S
    intro x
    apply Transfer.all S
    intro y
    exact Transfer.imp (m x U) (Transfer.imp (m y U)
      (Transfer.iff (edge_mk D B Q x y) (Transfer.or (r x y) (r y x))))

end ZFF.Small

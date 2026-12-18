import ZF.LiftStep

/-!
# Disjoint coordinates in the finite basis

Symmetric relations can distinguish two coordinates of a pair whenever
the two coordinates range over disjoint represented subsets.
-/
namespace ZF.Code.Lift
open Stage Inc
variable {M : Type} {s : Str M} {u r : M}
variable {P Q : M → Prop} {R : M → M → Prop}
variable (w : Basis s u r)
include w

theorem cross (hP : Unary s u r P) (hQ : Unary s u r Q) :
    Binary s u r (fun x y => P x ∧ Q y ∨ P y ∧ Q x) := by
  refine binary_iff (bmeet w (bmeet w (incident w hP) (incident w hQ))
    (square w (join w hP hQ))) ?_
  intro x y hx hy
  constructor
  · rintro ⟨⟨p,q⟩,a,b⟩
    rcases p with p|p <;> rcases q with q|q
    · exact b.elim (fun k => .inr ⟨k,q⟩) (fun k => .inl ⟨p,k⟩)
    · exact .inl ⟨p,q⟩
    · exact .inr ⟨p,q⟩
    · exact a.elim (fun k => .inl ⟨k,q⟩) (fun k => .inr ⟨p,k⟩)
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨⟨.inl p,.inr q⟩,.inl p,.inr q⟩
    · exact ⟨⟨.inr p,.inl q⟩,.inr q,.inl p⟩

theorem pairImage (hP : Unary s u r P) (hQ : Unary s u r Q) :
    Unary s u r (fun p => ∃ x y, s.mem x u ∧ s.mem y u ∧ Pair s u r x y p ∧ P x ∧ Q y) := by
  refine unary_iff (raw_product w (diagonal w) (cross w hP hQ)) ?_
  intro p hp
  constructor
  · rintro ⟨x,_,y,hx,_,hy,f,rfl,g⟩
    rcases g with g|g
    · exact ⟨_,_,hx,hy,f,g⟩
    · exact ⟨_,_,hy,hx,fun t ht => (f t ht).trans or_comm,g⟩
  · rintro ⟨x,y,hx,hy,f,g⟩
    exact ⟨x,x,y,hx,hx,hy,f,rfl,.inl g⟩

end ZF.Code.Lift

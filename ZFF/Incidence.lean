import ZFF.Theory

/-!
The external map is never used as a parameter of pure Separation.
A set R presents an undirected graph with loops by testing pair membership.
Arbitrary junk in R is ignored. The hypothesis only asks for transport
of these graphs on the two point domains, in both directions.
-/
namespace ZFF
universe u
variable {M : Type u} {B : Base M} {S : M}

def Edge (B : Base M) (R x y : M) : Prop :=
  ∃ p, B.mem p R ∧ Pair B x y p

end ZFF

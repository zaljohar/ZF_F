import ZFF

#print ZFF.HasModel
#print ZFF.Con
#check ZFF.model_ZF_F
#check ZFF.con_ZF_F
#check ZFF.no_derivation_of_false

#print axioms ZFF.graph_agreement
#print axioms ZFF.Force.System.zf
#print axioms ZFF.Force.realizeFrames
#print axioms ZFF.pure_transfer
#print axioms ZFF.model_ZF_F
#print axioms ZFF.FOL.Derives.sound
#print axioms ZFF.con_ZF_F
#print axioms ZFF.no_derivation_of_false
#print axioms ZFF.model_and_boundary
#print axioms ZFF.diagonal_separation_underivable
#print axioms ZFF.Models.no_diagonal
#print axioms ZFF.Models.no_definition

example : ∃ (M : Type 1) (B : ZFF.Base M) (S : M) (F : M → M → Prop),
    ZFF.Models B S F := ZFF.model_ZF_F
example : ¬ ZFF.FOL.Derives [] ZFF.FOL.Formula.bot := ZFF.con_ZF_F

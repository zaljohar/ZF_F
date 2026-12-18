import ZF.ProdLos

namespace ZF.Prod
open Stage Codes Ultra Inc
variable {M : Type} {s : Str M} {N U A B D E S P V X Y Z R : M}
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000

theorem mem_univ2 {p : M → M → Prop} :
    (∀ x y, s.mem x Z → s.mem y Z → p x y) ↔
    ∀ x, s.mem x Z → ∀ y, s.mem y Z → p x y :=
  ⟨fun a x hx y => a x y hx,fun a x y hx => a x hx y⟩

theorem on_univ2 {p : M → M → Prop} :
    (∀ x y, On s D E P x → On s D E P y → p x y) ↔
    ∀ x, On s D E P x → ∀ y, On s D E P y → p x y :=
  ⟨fun a x hx y => a x y hx,fun a x y hx => a x hx y⟩

theorem on_ex2 {p : M → M → Prop} :
    (∃ x y, On s D E P x ∧ On s D E P y ∧ p x y) ↔
    ∃ x, On s D E P x ∧ ∃ y, On s D E P y ∧ p x y :=
  ⟨fun ⟨x,y,a,b,c⟩ => ⟨x,a,y,b,c⟩,fun ⟨x,a,y,b,c⟩ => ⟨x,y,a,b,c⟩⟩

theorem on_ex3 {p : M → M → M → Prop} :
    (∃ x y z, On s D E P x ∧ On s D E P y ∧ On s D E P z ∧ p x y z) ↔
    ∃ x, On s D E P x ∧ ∃ y, On s D E P y ∧ ∃ z, On s D E P z ∧ p x y z :=
  ⟨fun ⟨x,y,z,a,b,c,d⟩ => ⟨x,a,y,b,z,c,d⟩,fun ⟨x,a,y,b,z,c,d⟩ => ⟨x,y,z,a,b,c,d⟩⟩

macro "transfer_inc " r:ident " using " m:ident : tactic => `(tactic|
  repeat' first
    | (apply Env.graph $r $m <;> assumption)
    | (apply Env.eq $r <;> assumption)
    | (apply Env.edge $r $m <;> assumption)
    | apply Trf.conj (Env.free $r).1
    | apply Trf.equiv (Env.free $r).1
    | apply Trf.disj (Env.free $r).1
    | apply Trf.neg
    | apply Trf.imp (Env.free $r).1
    | apply Env.ex $r
    | apply Env.univ $r
    | product_def
    | intro)

namespace Env
variable (r : Env s N U D E S P V X Z) (m : Mem s U E Z R)
include r m

theorem weak (ha : s.mem A Z) (hb : s.mem B Z) :
    Trf s U (Weak s Z R A B) (fun i => Weak s (rd s D i) (rd s E i)
      (rd s A i) (rd s B i)) := by
  simp only [Weak,Collect,Loops,RelationTest,ComposeTest,ReadPair,Pair,Overlap,
    on_univ2,mem_univ2,on_ex2,on_ex3]
  simp only [On,and_imp,and_assoc]
  transfer_inc r using m

end Env
end ZF.Prod

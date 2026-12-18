import ZF.Boards

/-! A family of positions indexed by the number of complete rounds remaining.
Each round asks about one element in each role and in each direction. -/
namespace ZF.Play
open Stage
variable {M : Type} (s : Str M)

def Finite (D E S P n W : M) :=
  (∃ b, Graph s W n b) ∧
  (∀ k b, Graph s W k b → Up s n k ∧ Valid s D E S P b) ∧
  ∀ k l b i, Succ s k l → Graph s W l b → s.mem i D →
    ∃ c, Graph s W k c ∧ Sub s b c ∧ Answers s D E S P c i

end ZF.Play

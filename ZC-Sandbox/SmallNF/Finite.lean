import SmallNF.Basic
import ZFF.Game

/-! One tagged factor at a prescribed finite depth. -/
namespace ZFF.Small

structure Finite (n : Nat) where
  M : Type
  B : Base M
  S : M
  P : M
  weak : Weak B S P
  win : Board.Wins B S P n (Board.nil M)

end ZFF.Small

import ZF.MatchBase
import ZF.FreeFilter

/-!
# Families of finite comparisons for an internal ultraproduct
A single table T fixes the domains D, membership relations E, two
distinguished objects S and P, and finite-game witness tables V.
The domain and the table of positions may vary with the index.
-/
namespace ZF.Prod
open Stage
variable {M : Type} (s : Str M)

def At (T i D E S P V : M) :=
  Graph s T i (s.pair (s.pair D E) (s.pair (s.pair S P) V))

def Family (N T : M) :=
  ∀ i, s.mem i N → ∃ D E S P V,
    At s T i D E S P V ∧ s.mem S D ∧ s.mem P D ∧
    Inc.Weak s D E S P ∧ Play.Finite s D E S P i V ∧
    ∀ d e a b w, At s T i d e a b w → D = d ∧ E = e ∧ S = a ∧ P = b ∧ V = w

def HasStrategy :=
  ∃ D E S P W, s.mem S D ∧ s.mem P D ∧ Inc.Weak s D E S P ∧ Play.Strategy s D E S P W

def Passage := ∀ N T, Omega s N → Family s N T → HasStrategy s

end ZF.Prod

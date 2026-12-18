import ZFF.CappedBounds
import Recode
import Normalization
import NFCalculus

/-!
# The bounded version of the graph argument

For fixed n, take one finite hierarchy, one tagged structure and one
countable hull. Eliminate the large witnesses before choosing the sequence
of factors. All choices indexed by depth now take values in Table.

The theorems here are in Lean's metatheory. The first-order ZC derivations
are separate statements about the inductive proof relation ZF.Proves.
-/
namespace ZFF.Small

theorem one_table (n : Nat) : ∃ t : Table, t.Good n := by
  obtain ⟨_,_,_,w,_,_⟩ := cappedBoundedFactor n
  exact table_of_finite w

theorem bounded_family : ∃ t : Nat → Table, ∀ i, (t i).Good i :=
  Classical.axiomOfChoice one_table

theorem from_tables (t : Nat → Table) (h : ∀ i, (t i).Good i) :
    ∃ (A : Type) (E : Base A), Basis E ∧ NF.Comprehension E ∧
      ∃ k : A → Nat, Function.Injective k := by
  obtain ⟨M,B,S,P,w,⟨l⟩,k,hk⟩ := limit (fun i =>
    ⟨Subtype (t i).dom,(t i).B,(t i).S,(t i).P,(h i).1,(h i).2⟩)
  exact ⟨Link.Point B S,l.interpreted,Link.basis w l,NF.comprehension w l,
    fun x => k x.val, fun _ _ e => Subtype.ext (hk e)⟩

namespace NF
theorem boundedModel :
    ∃ (A : Type) (E : Base A), Basis E ∧ Comprehension E ∧
      ∃ k : A → Nat, Function.Injective k := by
  obtain ⟨t,h⟩ := bounded_family
  exact from_tables t h

theorem graph_consistency : Con := by
  obtain ⟨_,_,b,c,_⟩ := boundedModel
  exact con_of_model b c

theorem no_refutation : ¬ Derives ([] : List (Formula 0)) Formula.bot :=
  graph_consistency

theorem no_russell : ¬ Derives [] Controls.russell.comp :=
  Controls.russell_underivable graph_consistency

end NF
end ZFF.Small

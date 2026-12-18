import SmallNF.Realize
import SmallNF.FromLink
import SmallNF.Limit
import SmallNF.Bound
import ZFF.Reduction

/-!
# Countable model of the five-operation finite basis

Finite-depth comparisons are realized directly in a tagged structure.
The two size equalities are stated as pairs of injections. No assertion
of an internal proof in a subsystem of ZFC is made here.
-/
namespace ZFF.Small

def SameSize (X Y : Type) : Prop :=
  (∃ f : X → Y, Function.Injective f) ∧ (∃ g : Y → X, Function.Injective g)

theorem factors (n : Nat) : ∃ F : Finite n, SameSize F.M Ray.Color := by
  obtain ⟨a,b,c,d,ab,bc,cd,e⟩ := graph_agreement n
  let h := Ray.highCut b c d
  have win := EF.wins (((lowTransport a h).colorEq n).symm.trans
    (e.trans ((highTransport a h).colorEq n)))
  exact ⟨⟨D a h,base a h,.s,.p,weak a h,win⟩,carrier_bound a b c d ab bc cd,
    carrier_lower a h⟩

noncomputable def family (i : Nat) : Finite i := Classical.choose (factors i)

theorem factorSize (i : Nat) : SameSize (family i).M Ray.Color :=
  Classical.choose_spec (factors i)

theorem ultraproductSize (U : FreeFilter) :
    SameSize (UProd U (fun i => (family i).M)) (Ray.Color → Prop) := by
  refine ⟨Ray.uprod_code U (fun i => (factorSize i).1),Ray.uprod_lower U ?_⟩
  intro i
  obtain ⟨k,hk⟩ := (factorSize i).2
  refine ⟨fun p => k (.tip (i+1) p),?_⟩
  intro p q e
  exact eq_of_heq (Ray.Color.tip.inj (hk e)).2

theorem countableBasis :
    ∃ (X : Type) (E : Base X), Basis E ∧ ∃ k : X → Nat, Function.Injective k := by
  obtain ⟨M,B,S,P,w,⟨l⟩,k,hk⟩ := limit family
  exact ⟨Link.Point B S,l.interpreted,Link.basis w l,
    fun x => k x.val,fun _ _ e => Subtype.ext (hk e)⟩

theorem basisModel : ∃ (X : Type) (E : Base X), Basis E := by
  obtain ⟨X,E,h,_⟩ := countableBasis
  exact ⟨X,E,h⟩

end ZFF.Small

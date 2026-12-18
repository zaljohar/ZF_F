import SmallNF.Hull
import SmallNF.Product
import ZFF.Limit
import SmallNF.Count

/-!
Combine arbitrary finite incidence comparisons. On the resulting strategy
hull, full coverage and equality of points give the bijection. The two
answers on graph codes give forward and backward incidence transport.
-/
namespace ZFF.Small

structure Finite (n : Nat) where
  M : Type
  B : Base M
  S : M
  P : M
  weak : Weak B S P
  win : Board.Wins B S P n (Board.nil M)

private theorem finish {M I : Type} {B : Base M} {S P : M}
    (w : Weak B S P) (G : Strategy B S P I) :
    ∃ (N : Type) (C : Base N) (s p : N), Weak C s p ∧ Nonempty (Link C s p) ∧
      ∃ k : N → Nat, Function.Injective k := by
  obtain ⟨f,h⟩ := shrink w
  obtain ⟨weak,edge⟩ := h (G.inside f) (G.closed_under f)
  let A := Subtype (G.inside f)
  let s : A := ⟨S,0,by simp [Strategy.stages]⟩
  let p : A := ⟨P,0,by simp [Strategy.stages]⟩
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice (G.complete f)
  have T (x : A) (hx : B.mem x.val S) : (G.limit f).pt x.val (F x).val := by
    obtain ⟨_,_,_,h,_⟩ := hF x
    exact h hx
  have v := G.valid_limit f
  refine ⟨A,restricted B (G.inside f),s,p,weak s p rfl rfl,⟨⟨F,?_,?_,?_,?_,?_⟩⟩,G.hull_code f⟩
  · intro x hx
    exact (v.points _ _ (T x hx)).2
  · intro x y hx hy he
    exact Subtype.ext ((v.equal _ _ _ _ (T x hx) (T y hy)).mpr (congrArg Subtype.val he))
  · intro y hy
    obtain ⟨d,_,_,_,rev,_⟩ := hF y
    have e := rev hy
    have hd := (v.points _ _ e).1
    exact ⟨d,hd,Subtype.ext ((v.equal _ _ _ _ (T d hd) e).mp rfl)⟩
  · intro R
    obtain ⟨_,Q,_,_,_,forward,_⟩ := hF R
    refine ⟨Q,fun x y hx hy => ?_⟩
    exact (edge Q (F x) (F y)).trans
      ((v.test _ _ _ _ _ _ forward (T x hx) (T y hy)).symm.trans (edge R x y).symm)
  · intro Q
    obtain ⟨_,_,R,_,_,_,backward⟩ := hF Q
    refine ⟨R,fun x y hx hy => ?_⟩
    exact (edge R x y).trans
      ((v.test _ _ _ _ _ _ backward (T x hx) (T y hy)).trans (edge Q (F x) (F y)).symm)

theorem limit (w : ∀ i, Finite i) :
    ∃ (M : Type) (B : Base M) (S P : M), Weak B S P ∧ Nonempty (Link B S P) ∧
      ∃ k : M → Nat, Function.Injective k := by
  obtain ⟨D⟩ := freeFilter_exists
  let M := fun i => (w i).M
  let B : ∀ i, Base (M i) := fun i => (w i).B
  let S : ∀ i, M i := fun i => (w i).S
  let P : ∀ i, M i := fun i => (w i).P
  exact finish (product D B S P (fun i => (w i).weak))
    (Limit.strategy D B S P (fun i => (w i).win))

end ZFF.Small

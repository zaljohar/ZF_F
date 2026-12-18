import ZFF

/-!
# Countability of the final ZF_F model in the uploaded proof

From the project root, with this file next to the project directory, run

    lake build ZFF
    lake env lean -t 0 ../CountableAudit.lean

The strategy hull is a union of finite lists indexed by the natural
numbers. Its elements can be coded externally by natural numbers. This
does not bound the types used earlier in the proof or assert internal
countability of the universe in the resulting model.
-/
namespace ZFF
universe u v

namespace Strategy
variable {M : Type u} {I : Type v} {B : Base M} {S P : M}

theorem countableHull (G : Strategy B S P I) (f : Nat → List M → M) :
    ∃ e : Subtype (G.inside f) → Nat, Function.Injective e := by
  have index (x : Subtype (G.inside f)) :
      ∃ ij : Nat × Nat, ((G.stages f ij.1).l)[ij.2]? = some x.val := by
    obtain ⟨i,hi⟩ := x.property
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hi
    exact ⟨(i,j), hj⟩
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice index
  refine ⟨fun x => (Hull.Expr.eq (c x).1 (c x).2).code, ?_⟩
  intro x y e
  have same : c x = c y := Prod.ext (Hull.Expr.eq.inj (Hull.Expr.inj e)).1
    (Hull.Expr.eq.inj (Hull.Expr.inj e)).2
  have hx := hc x
  rw [same] at hx
  exact Subtype.ext (Option.some.inj (hx.symm.trans (hc y)))

/-- Keep the external injection when packaging the original model. -/
theorem toCountableModel (g : Strategy B S P I) (z : ZF B)
    (pow : ∀ x, B.mem x P ↔ Sub B x S) :
    ∃ (N : Type u) (D : Base N) (s : N) (F : N → N → Prop),
      Models D s F ∧ ∃ k : N → Nat, Function.Injective k := by
  obtain ⟨f,h⟩ := skolem z
  obtain ⟨zf,edge,sub⟩ := h (g.inside f) (g.closed_under f)
  let s : Subtype (g.inside f) := ⟨S,0,by simp [stages]⟩
  obtain ⟨C⟩ := g.subcomparison f pow edge sub s rfl
  exact ⟨_,_,s,C.graph,C.models zf,g.countableHull f⟩
end Strategy

theorem countable_model_ZF_F :
    ∃ (M : Type 1) (B : Base M) (S : M) (F : M → M → Prop),
      Models B S F ∧ ∃ k : M → Nat, Function.Injective k := by
  let w : ∀ n, Instance.{1} n := fun i => Classical.choice (finite_of_copy pure_transfer i)
  obtain ⟨D⟩ := freeFilter_exists
  let M := fun i => (w i).M
  let B : ∀ i, Base (M i) := fun i => (w i).B
  let S : ∀ i, M i := fun i => (w i).S
  let P : ∀ i, M i := fun i => (w i).P
  exact (Limit.strategy D B S P (fun i => (w i).win)).toCountableModel
    (UProd.zf D B (fun i => (w i).zf))
    (Limit.power D B S P (fun i => (w i).pow))

#print axioms countable_model_ZF_F

namespace Recode
variable {M : Type u} {N : Type v} (e : M → N) (d : N → M)
  (de : ∀ x, d (e x) = x) (ed : ∀ y, e (d y) = y) {B : Base M}

def base (d : N → M) (B : Base M) : Base N :=
  ⟨fun x y => B.mem (d x) (d y)⟩

def ctx (e : M → N) : (n : Nat) → Ctx M n → Ctx N n
  | 0, _ => PUnit.unit
  | n+1, r => (e r.1, ctx e n r.2)

include ed in
theorem all (p : N → Prop) : (∀ y, p y) ↔ ∀ x, p (e x) :=
  ⟨fun h x => h (e x), fun h y => ed y ▸ h (d y)⟩

include ed in
theorem ex (p : N → Prop) : (∃ y, p y) ↔ ∃ x, p (e x) := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨d y, by rw [ed]; exact hy⟩
  · rintro ⟨x,hx⟩
    exact ⟨e x,hx⟩

include ed in
theorem eq (x y : N) : x = y ↔ d x = d y := by
  refine ⟨congrArg d,fun h => ?_⟩
  exact (ed x).symm.trans ((congrArg e h).trans (ed y))

include de in
theorem term {n : Nat} {t : Ctx N n → N} (h : Term n t) :
    Term n (fun r : Ctx M n => d (t (ctx e n r))) := by
  induction h with
  | param a => exact .param (d a)
  | here => simp only [ctx, de]; exact .here
  | up _ ih => exact .up ih

include de ed in
theorem pure {n : Nat} {φ : Ctx N n → Prop} (h : Pure (base d B) n φ) :
    Pure B n (fun r => φ (ctx e n r)) := by
  induction h with
  | mem ha hb => exact .mem (term e d de ha) (term e d de hb)
  | eq ha hb =>
    simp only [eq e d ed]
    exact .eq (term e d de ha) (term e d de hb)
  | and _ _ i j => exact .and i j
  | or _ _ i j => exact .or i j
  | imp _ _ i j => exact .imp i j
  | iff _ _ i j => exact .iff i j
  | neg _ i => exact .neg i
  | @ex n p _ i =>
    simp only [ex e d ed]
    exact .ex (p := fun x r => p (e x) (ctx e n r)) i
  | @all n p _ i =>
    simp only [all e d ed]
    exact .all (p := fun x r => p (e x) (ctx e n r)) i

/- Pull back the pure schemes along a bijection between universes. -/
include de ed in
theorem zf (z : ZF B) : ZF (base d B) where
  ext x y := by
    simpa only [base, all e d ed, eq e d ed, de] using z.ext (d x) (d y)
  empty := by
    simpa only [base, ex e d ed, all e d ed, de] using z.empty
  pair x y := by
    simpa only [base, Pair, ex e d ed, all e d ed, eq e d ed, de] using z.pair (d x) (d y)
  union a := by
    simpa only [base, ex e d ed, all e d ed, de] using z.union (d a)
  power a := by
    simpa only [base, Sub, ex e d ed, all e d ed, de] using z.power (d a)
  infinity := by
    simpa only [base, ex e d ed, all e d ed, eq e d ed, de] using z.infinity
  foundation a := by
    simpa only [base, Overlap, ex e d ed, all e d ed, de] using z.foundation (d a)
  sep a φ hp := by
    have t := z.sep (d a) (fun x => φ (e x)) (pure e d de ed hp)
    simpa only [base, ex e d ed, all e d ed, de] using t
  repl a φ hp := by
    have t := z.repl (d a) (fun x y => φ (e x) (e y)) (pure e d de ed hp)
    simpa only [base, ex e d ed, all e d ed, eq e d ed, de] using t

include de ed in
theorem models {S : M} {F : M → M → Prop} (h : Models B S F) :
    Models (base d B) (e S) (fun x y => F (d x) (d y)) where
  zf := zf e d de ed h.zf
  D := by simpa only [base, ex e d ed, all e d ed, de] using h.D
  CD := by simpa only [base, Sub, all e d ed, de] using h.CD
  I := by simpa only [eq e d ed, all e d ed, de] using h.I
  Surj := by simpa only [base, Sub, ex e d ed, all e d ed, de] using h.Surj
  U := by simpa only [base, Sub, ex e d ed, all e d ed, de] using h.U
  UC := by simpa only [base, Sub, Pair, ex e d ed, all e d ed, eq e d ed, de] using h.UC
  UIRS := by simpa only [base, Pair, ex e d ed, all e d ed, eq e d ed, de] using h.UIRS
end Recode

/-- The entire ambient model can be coded on a subset of ℕ. -/
theorem nat_subset_model_ZF_F :
    ∃ (A : Nat → Prop) (B : Base (Subtype A)) (S : Subtype A) (F : Subtype A → Subtype A → Prop),
      Models B S F := by
  obtain ⟨M,B,S,F,h,k,hk⟩ := countable_model_ZF_F
  let A := fun n => ∃ x, k x = n
  let e : M → Subtype A := fun x => ⟨k x,x,rfl⟩
  obtain ⟨d,hd⟩ := Classical.axiomOfChoice (fun y : Subtype A =>
    show ∃ x, k x = y.val from y.property)
  have de : ∀ x, d (e x) = x := fun x => hk (hd (e x))
  have ed : ∀ y, e (d y) = y := fun y => Subtype.ext (hd y)
  exact ⟨A,_,_,_,Recode.models e d de ed h⟩

theorem small_model_ZF_F : HasModel.{0} := by
  obtain ⟨A,B,S,F,h⟩ := nat_subset_model_ZF_F
  exact ⟨Subtype A,B,S,F,h⟩

#print axioms nat_subset_model_ZF_F
#print axioms small_model_ZF_F
end ZFF

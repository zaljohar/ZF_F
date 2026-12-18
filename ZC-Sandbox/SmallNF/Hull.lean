import SmallNF.Basic
import ZFF.Hull

/-!
Witness functions use the point-domain parameter as a default.
The transfer to a closed substructure needs only the five weak clauses.
-/

namespace ZFF.Small
open ZFF.Hull
variable {M : Type} {B : Base M} {S P : M}

private theorem countableWitnesses (B : Base M) (fallback : M) :
    ∃ f : Nat → List M → M, ∀ A, Closed f A → TV B A := by
  letI : Nonempty M := ⟨fallback⟩
  let test (n : Nat) (l : List M) (x : M) :=
    ∃ p : Expr, p.code = n ∧ p.eval B (x :: l)
  let f (n : Nat) (l : List M) := Classical.epsilon (test n l)
  refine ⟨f, ?_⟩
  intro A h p l hl hex
  have ht : ∃ x, test p.code l x := by
    obtain ⟨x,hx⟩ := hex
    exact ⟨x,p,rfl,hx⟩
  obtain ⟨q,e,hq⟩ : test p.code l (f p.code l) := Classical.epsilon_spec ht
  exact ⟨_,h p.code l hl, Expr.inj e ▸ hq⟩

private theorem restrictWeak {A : M → Prop} (tv : TV B A) (s p : Subtype A)
    (w : Weak B s.val p.val) : Weak (restricted B A) s p where
  inhabited := by
    have t : Transfer B A (∃ x, (restricted B A).mem x s) (∃ x, B.mem x s.val) :=
      Match.ex tv (.mem .v0 (.param s))
    exact t.iff.mpr w.inhabited
  ext u v hu hv e := by
    have t : Transfer B A (∀ x, (restricted B A).mem x u ↔ (restricted B A).mem x v)
        (∀ x, B.mem x u.val ↔ B.mem x v.val) :=
      Match.all tv (.iff (.mem .v0 (.param u)) (.mem .v0 (.param v)))
    exact Subtype.ext (w.ext _ _ hu hv (t.iff.mp e))
  sub u hu := (Hull.sub tv u s).mpr (w.sub _ hu)
  sep φ hφ := by
    obtain ⟨r,hr,h⟩ := Match.lift tv hφ
    let ψ (x : M) := r (x,PUnit.unit)
    have t : Pure B 1 (fun ρ => ψ ρ.1) := by
      have e : (fun ρ : Ctx M 1 => ψ ρ.1) = r := by
        funext ρ
        obtain ⟨x,v⟩ := ρ
        cases v
        rfl
      rw [e]
      exact hr
    let C := restricted B A
    have m : Transfer B A
        (∃ u, C.mem u p ∧ ∀ x, C.mem x u ↔ C.mem x s ∧ φ x)
        (∃ u, B.mem u p.val ∧ ∀ x, B.mem x u ↔ B.mem x s.val ∧ ψ x) :=
      Match.ex tv (.and (.mem .v0 (.param p))
        (.all tv (.iff (.mem .v0 .v1) (.and (.mem .v0 (.param s)) (h.one .v0)))))
    exact m.iff.mpr (w.sep ψ t)
  graphs T hT φ hφ := by
    obtain ⟨r,hr,h⟩ := Match.lift tv hφ
    let ψ (x y : M) := r (y,x,PUnit.unit)
    have t : Pure B 2 (fun ρ => ψ ρ.2.1 ρ.1) := by
      have e : (fun ρ : Ctx M 2 => ψ ρ.2.1 ρ.1) = r := by
        funext ρ
        obtain ⟨y,x,v⟩ := ρ
        cases v
        rfl
      rw [e]
      exact hr
    let C := restricted B A
    have m : Transfer B A
        (∃ Q, ∀ x y, C.mem x T → C.mem y T → (Edge C Q x y ↔ φ x y ∨ φ y x))
        (∃ Q, ∀ x y, B.mem x T.val → B.mem y T.val → (Edge B Q x y ↔ ψ x y ∨ ψ y x)) :=
      Match.ex tv (.all tv (.all tv (.imp (.mem .v1 (.param T)) (.imp (.mem .v0 (.param T))
        (.iff (.ex tv (.and (.mem .v0 .v3) (.pair tv .v2 .v1 .v0)))
          (.or (h.two .v1 .v0) (h.two .v0 .v1)))))))
    exact m.iff.mpr (w.graphs _ (hT.imp (congrArg Subtype.val) (congrArg Subtype.val)) ψ t)

theorem shrink (w : Weak B S P) : ∃ f : Nat → List M → M, ∀ A : M → Prop, Closed f A →
    (∀ (s p : Subtype A), s.val = S → p.val = P → Weak (restricted B A) s p) ∧
    (∀ R x y : Subtype A, Edge (restricted B A) R x y ↔ Edge B R.val x.val y.val) := by
  obtain ⟨f,hf⟩ := countableWitnesses B S
  refine ⟨f,fun A hc => ⟨?_,Hull.edge (hf A hc)⟩⟩
  intro s p hs hp
  exact restrictWeak (hf A hc) s p (by rw [hs,hp]; exact w)

end ZFF.Small

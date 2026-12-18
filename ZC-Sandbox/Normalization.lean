import SmallNF.Limit
import NFSyntax
import SingletonLift

/-!
# Full stratified comprehension from a two-way incidence comparison

For a reversed stratification σ, assign to each variable i the point
obtained by applying the interpreted singleton σ i times. Every formula
then has a pure auxiliary predicate on these normalized variables.
Atomic membership is read by a lifted overlap graph. Existential witnesses
are restricted to the corresponding definable ranges. The preimage theorem
returns the desired unary set to the original level.
-/

namespace ZFF.Small.NF
variable {M : Type} {B : Base M} {S P : M}
local notation "X" => Link.Point B S
variable (w : Weak B S P) (L : Link B S P)

/-- The terms t may be bound variables or fixed auxiliary parameters. -/
theorem normalize {n m : Nat} (p : Formula n) (σ : Fin n → Nat) (h : p.Reversed σ)
    (t : Fin n → Ctx M m → M) (terms : ∀ i, Term m (t i)) :
    ∃ ψ, Pure B m ψ ∧ ∀ (ρ : Ctx M m) (a : Fin n → X),
      (∀ i, t i ρ = (raise w L (σ i) (a i)).val) →
      (ψ ρ ↔ p.eval L.interpreted a) := by
  induction p generalizing m with
  | eq i j =>
    change σ i = σ j at h
    refine ⟨_,Pure.eq (terms i) (terms j),?_⟩
    intro ρ a e
    change t i ρ = t j ρ ↔ a i = a j
    rw [e i,e j,h]
    exact ⟨fun r => raise_inj w L _ (Subtype.ext r), fun r => congrArg
      (fun x => (raise w L (σ j) x).val) r⟩
  | mem i j =>
    change σ i = σ j + 1 at h
    obtain ⟨T,H⟩ := membershipGraph w L (σ j)
    refine ⟨_,edgePure T (terms i) (terms j),?_⟩
    intro ρ a e
    change Edge B T (t i ρ) (t j ρ) ↔ _
    rw [e i,e j,h]
    exact H _ _
  | neg p ih =>
    obtain ⟨ψ,hψ,agree⟩ := ih σ h t terms
    exact ⟨_,.neg hψ,fun ρ a e => not_congr (agree ρ a e)⟩
  | and p q ihp ihq =>
    change p.Reversed σ ∧ q.Reversed σ at h
    obtain ⟨ψ,hψ,agree⟩ := ihp σ h.1 t terms
    obtain ⟨θ,hθ,also⟩ := ihq σ h.2 t terms
    exact ⟨_,.and hψ hθ,fun ρ a e => and_congr (agree ρ a e) (also ρ a e)⟩
  | @ex l p ih =>
    change ∃ k, p.Reversed (Fin.cases k σ) at h
    obtain ⟨k,hk⟩ := h
    let u : Fin (l+1) → Ctx M (m+1) → M :=
      Fin.cases (fun ρ => ρ.1) (fun i ρ => t i ρ.2)
    have hu (i) : Term (m+1) (u i) := by
      cases i using Fin.cases with
      | zero => exact Term.here
      | succ i => simpa only [u,Fin.cases_succ] using Term.up (terms i)
    obtain ⟨ψ,hψ,agree⟩ := ih (Fin.cases k σ) hk u hu
    obtain ⟨T,H⟩ := domainGraph w L k
    let cond := fun z (ρ : Ctx M m) => (B.mem z S ∧ Edge B T z z) ∧ ψ (z,ρ)
    refine ⟨_,Pure.ex (p := cond) (.and (.and (.mem .here (.param S))
      (edgePure T .here .here)) hψ),?_⟩
    intro ρ a e
    have E (x : X) : ψ ((raise w L k x).val,ρ) ↔ p.eval L.interpreted (Fin.cases x a) := by
      apply agree
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simpa only [u,Fin.cases_succ] using e i
    change (∃ z, cond z ρ) ↔ ∃ x, p.eval L.interpreted (Fin.cases x a)
    constructor
    · rintro ⟨z,hz,good⟩
      obtain ⟨x,rfl⟩ := (H z).mp hz
      exact ⟨x,(E x).mp good⟩
    · rintro ⟨x,good⟩
      exact ⟨_,(H _).mpr ⟨x,rfl⟩,(E x).mpr good⟩

include w in
theorem comprehension : Comprehension L.interpreted := by
  rintro n p ⟨τ,hτ⟩ a
  obtain ⟨σ,h⟩ := p.reverse_grade τ hτ
  let t : Fin (n+1) → Ctx M 1 → M :=
    Fin.cases (fun ρ => ρ.1) (fun i _ => (raise w L (σ i.succ) (a i)).val)
  have ht (i) : Term 1 (t i) := by
    cases i using Fin.cases with
    | zero => exact Term.here
    | succ i =>
      simp only [t,Fin.cases_succ]
      exact Term.param _
  obtain ⟨ψ,hψ,agree⟩ := normalize w L p σ h t ht
  let φ := fun z => ψ (z,PUnit.unit)
  have hp : Pure B 1 (fun ρ => φ ρ.1) := by
    have e : (fun ρ : Ctx M 1 => φ ρ.1) = ψ := by
      funext ρ
      obtain ⟨_,u⟩ := ρ
      cases u
      rfl
    rw [e]
    exact hψ
  obtain ⟨A,ha,mem⟩ := w.sep φ hp
  obtain ⟨D,hd,pre⟩ := preimage w L (σ 0) A ha
  obtain ⟨y,hy,ey⟩ := L.onto D hd
  refine ⟨⟨y,hy⟩,?_⟩
  intro x
  change B.mem x.val (L.f y) ↔ _
  rw [ey,pre x,mem,and_iff_right (raise w L (σ 0) x).property]
  apply agree
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [t,Fin.cases_succ]

end ZFF.Small.NF

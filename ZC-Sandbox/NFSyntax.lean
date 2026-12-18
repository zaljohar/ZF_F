import SmallNF.Basic

/-!
First-order syntax in a finite context. A binder introduces slot zero
and shifts the old slots by one. Each existential occurrence may have
its own type. Comprehension is stated with the usual upward type convention.
-/
namespace ZFF.Small.NF

inductive Formula : Nat → Type where
  | eq {n : Nat} (i j : Fin n) : Formula n
  | mem {n : Nat} (i j : Fin n) : Formula n
  | neg {n : Nat} (p : Formula n) : Formula n
  | and {n : Nat} (p q : Formula n) : Formula n
  | ex {n : Nat} (p : Formula (n+1)) : Formula n

def Formula.eval {X : Type} (E : Base X) : {n : Nat} → Formula n → (Fin n → X) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => E.mem (ρ i) (ρ j)
  | _, .neg p, ρ => ¬ p.eval E ρ
  | _, .and p q, ρ => p.eval E ρ ∧ q.eval E ρ
  | _, .ex p, ρ => ∃ x, p.eval E (Fin.cases x ρ)

def Formula.Typed : {n : Nat} → Formula n → (Fin n → Nat) → Prop
  | _, .eq i j, τ => τ i = τ j
  | _, .mem i j, τ => τ j = τ i + 1
  | _, .neg p, τ => p.Typed τ
  | _, .and p q, τ => p.Typed τ ∧ q.Typed τ
  | _, .ex p, τ => ∃ k, p.Typed (Fin.cases k τ)

def Formula.Reversed : {n : Nat} → Formula n → (Fin n → Nat) → Prop
  | _, .eq i j, σ => σ i = σ j
  | _, .mem i j, σ => σ i = σ j + 1
  | _, .neg p, σ => p.Reversed σ
  | _, .and p q, σ => p.Reversed σ ∧ q.Reversed σ
  | _, .ex p, σ => ∃ k, p.Reversed (Fin.cases k σ)

/-- Each finite formula needs only a finite ceiling for type reversal.
The bound accounts for the choices of type at the binder occurrences. -/
theorem Formula.reverse_bound {n : Nat} (p : Formula n) (τ : Fin n → Nat) (h : p.Typed τ) :
    ∃ N : Nat, ∀ K : Nat, N ≤ K → p.Reversed (fun i => K - τ i) := by
  induction p with
  | eq i j =>
    change τ i = τ j at h
    exact ⟨0, fun K _ => congrArg (fun t => K - t) h⟩
  | mem i j =>
    change τ j = τ i + 1 at h
    refine ⟨τ j,?_⟩
    intro K hK
    change K - τ i = K - τ j + 1
    omega
  | neg p ih => exact ih τ h
  | and p q ihp ihq =>
    change p.Typed τ ∧ q.Typed τ at h
    obtain ⟨m,hm⟩ := ihp τ h.1
    obtain ⟨n,hn⟩ := ihq τ h.2
    refine ⟨max m n,?_⟩
    intro K hK
    exact And.intro (hm K (by omega)) (hn K (by omega))
  | ex p ih =>
    change ∃ k, p.Typed (Fin.cases k τ) at h
    obtain ⟨k,hk⟩ := h
    obtain ⟨m,hm⟩ := ih (Fin.cases k τ) hk
    refine ⟨max m k,?_⟩
    intro K hK
    change ∃ t, p.Reversed (Fin.cases t (fun i => K - τ i))
    refine ⟨K-k,?_⟩
    have e : Fin.cases (motive := fun _ => Nat) (K-k) (fun i => K - τ i) =
        fun i => K - Fin.cases (motive := fun _ => Nat) k τ i := by
      funext i
      cases i using Fin.cases <;> simp
    rw [e]
    exact hm K (by omega)

theorem Formula.reverse_grade {n : Nat} (p : Formula n) (τ : Fin n → Nat) (h : p.Typed τ) :
    ∃ σ, p.Reversed σ := by
  obtain ⟨N,hN⟩ := p.reverse_bound τ h
  exact ⟨_,hN N (Nat.le_refl _)⟩

def Comprehension {X : Type} (E : Base X) : Prop :=
  ∀ {n : Nat} (p : Formula (n+1)), (∃ τ, p.Typed τ) →
    ∀ ρ : Fin n → X, ∃ y, ∀ x, E.mem x y ↔ p.eval E (Fin.cases x ρ)

end ZFF.Small.NF

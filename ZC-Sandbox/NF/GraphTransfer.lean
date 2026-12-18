import NF.Embed
import NFCalculus

/-!
Every NF model for the graph project's finite contexts is a model of
the exact de Bruijn calculus whose judgments are coded in ZF.Rules.
The syntax translation includes parameters and arbitrary choices of a
type at each binder. This lemma concerns the external, finite formulas.
-/
namespace Direct.DB

open ZF.Code.Closed (width)
open ZFF (Base)
open ZFF.Small (Basis)
open ZFF.Small.NF (Comprehension)

variable {M : Type} {E : Base M}

/-- Translation relative to a map of variable slots. Only the finitely
many indices below a coarse width bound constrain that map. -/
theorem Formula.finite_slots (p : Formula) (t : Nat → Nat) (ht : p.Strat t)
    {n : Nat} (σ : Nat → Fin n) (l : Fin n → Nat)
    (hl : ∀ i, i < width p → l (σ i) = t i) :
    ∃ q : ZFF.Small.NF.Formula n, q.Typed l ∧
      ∀ (v : Nat → M) (ρ : Fin n → M), (∀ i, i < width p → ρ (σ i) = v i) →
        (q.eval E ρ ↔ p.holds E.mem v) := by
  induction p generalizing t n with
  | bot =>
    refine ⟨.bot, ⟨0,rfl⟩,fun _ ρ _ => ?_⟩
    exact ⟨ZFF.Small.NF.Formula.bot_false ρ, False.elim⟩
  | eq i j =>
    have hi := Nat.lt_succ_of_le (Nat.le_max_left i j)
    have hj := Nat.lt_succ_of_le (Nat.le_max_right i j)
    refine ⟨.eq (σ i) (σ j), (hl i hi).trans (Eq.trans ht (hl j hj).symm),?_⟩
    intro v ρ h
    change ρ (σ i) = ρ (σ j) ↔ v i = v j
    rw [h i hi,h j hj]
  | mem i j =>
    have hi := Nat.lt_succ_of_le (Nat.le_max_left i j)
    have hj := Nat.lt_succ_of_le (Nat.le_max_right i j)
    refine ⟨.mem (σ i) (σ j), ?_, ?_⟩
    · change l (σ j) = l (σ i)+1
      rw [hl i hi,hl j hj]
      exact ht
    · intro v ρ h
      change E.mem (ρ (σ i)) (ρ (σ j)) ↔ E.mem (v i) (v j)
      rw [h i hi,h j hj]
  | imp p q ih jh =>
    change p.Strat t ∧ q.Strat t at ht
    have left := Nat.le_max_left (width p) (width q)
    have right := Nat.le_max_right (width p) (width q)
    obtain ⟨a,ha,ea⟩ := ih t ht.1 σ l (fun i hi => hl i (Nat.lt_of_lt_of_le hi left))
    obtain ⟨b,hb,eb⟩ := jh t ht.2 σ l (fun i hi => hl i (Nat.lt_of_lt_of_le hi right))
    refine ⟨.imp a b, And.intro ha hb, ?_⟩
    intro v ρ h
    exact (a.imp_eval b ρ).trans
      (imp_congr (ea v ρ (fun i hi => h i (Nat.lt_of_lt_of_le hi left)))
                 (eb v ρ (fun i hi => h i (Nat.lt_of_lt_of_le hi right))))
  | ex p ih =>
    obtain ⟨k,hk⟩ := ht
    let σ' := push (0 : Fin (n+1)) (fun i => (σ i).succ)
    have l' : ∀ i, i < width p → Fin.cases k l (σ' i) = push k t i := by
      rintro (_|i) hi
      · rfl
      · exact hl i (Nat.lt_of_succ_lt hi)
    obtain ⟨a,ha,ea⟩ := ih (push k t) hk σ' (Fin.cases k l) l'
    refine ⟨.ex a, ⟨k,ha⟩, ?_⟩
    intro v ρ h
    apply exists_congr
    intro x
    apply ea (push x v) (Fin.cases x ρ)
    rintro (_|i) hi
    · rfl
    · exact h i (Nat.lt_of_succ_lt hi)

/-- The designated variable goes to slot zero. Distinct free parameters
receive their own slots. The same translation works for every value of
the comprehension variable. -/
theorem model_of_graph (ext : ∀ a b, (∀ x, E.mem x a ↔ E.mem x b) → a = b)
    (C : Comprehension E) : Model E.mem where
  ext := ext
  comp := by
    rintro v p ⟨t,ht⟩ i
    let n := width p
    let σ : Nat → Fin (n+1) := fun j =>
      if j = i then 0 else if h : j < n then (⟨j,h⟩ : Fin n).succ else 0
    let l : Fin (n+1) → Nat := Fin.cases (t i) (fun j => t j.val)
    have hl : ∀ j, j < width p → l (σ j) = t j := by
      intro j hj
      by_cases e : j = i
      · subst j; simp [l,σ]
      · have hj' : j < n := hj
        simp [l,σ,e,hj']
    obtain ⟨q,hq,eq⟩ := p.finite_slots (E := E) t ht σ l hl
    let ρ : Fin n → M := fun j => v j.val
    obtain ⟨y,hy⟩ := C q ⟨l,hq⟩ ρ
    refine ⟨y, fun x => (hy x).trans (eq _ _ ?_)⟩
    intro j hj
    by_cases e : j = i
    · subst j; simp [σ]
    · have hj' : j < n := hj
      simp [σ,e,hj',ρ]

/-- This is the external consistency conclusion for the precise
calculus of NF.Embed. The internal first-order claim is separate. -/
theorem no_refutation_of_graph (b : Basis E) (C : Comprehension E) :
    ¬ Derives [] .bot := by
  letI : Nonempty M := b.inhabited
  exact (model_of_graph b.ext C).consistent

end Direct.DB

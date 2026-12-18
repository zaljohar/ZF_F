import NF.External

/-! An independent named-variable presentation of ordinary first-order NF.
The translation preserves deductions, including arbitrary open hypotheses.
The source uses named binders, integer levels and explicit freshness
conditions. Both proof systems use the classical basis ⊥, →, ∃ with
equality and membership. A named refutation would give a de Bruijn
refutation. This is the direction required for consistency transfer. -/
namespace Direct.DB.NamedAudit

inductive Wff where
  | bot
  | eq (i j : Nat)
  | mem (i j : Nat)
  | imp (p q : Wff)
  | ex (i : Nat) (p : Wff)

namespace Wff

def fresh (a : Nat) : Wff → Prop
  | .bot => True
  | .eq i j | .mem i j => i ≠ a ∧ j ≠ a
  | .imp p q => p.fresh a ∧ q.fresh a
  | .ex i p => i = a ∨ p.fresh a

def typed (t : Nat → Nat) : Wff → Prop
  | .bot => True
  | .eq i j => t i = t j
  | .mem i j => t j = t i + 1
  | .imp p q => p.typed t ∧ q.typed t
  | .ex i p => ∃ k, p.typed (Function.update t i k)

/-- The convention with integer levels gives exactly the same scheme. -/
def typedInt (t : Nat → Int) : Wff → Prop
  | .bot => True
  | .eq i j => t i = t j
  | .mem i j => t j = t i + 1
  | .imp p q => p.typedInt t ∧ q.typedInt t
  | .ex i p => ∃ k, p.typedInt (Function.update t i k)

theorem shift (p : Wff) (t : Nat → Int) (h : p.typedInt t) :
    ∃ m : Nat, ∀ n : Nat, m ≤ n → p.typed (fun i => (t i + n).toNat) := by
  induction p generalizing t with
  | bot => exact ⟨0,fun _ _ => trivial⟩
  | eq i j =>
    refine ⟨0,fun n _ => ?_⟩
    exact congrArg (fun a : Int => (a+n).toNat) (show t i = t j from h)
  | mem i j =>
    refine ⟨(-t i).toNat,fun n hn => ?_⟩
    change t j = t i + 1 at h
    change (t j + n).toNat = (t i + n).toNat + 1
    omega
  | imp p q ih jh =>
    obtain ⟨m,a⟩ := ih t h.1
    obtain ⟨k,b⟩ := jh t h.2
    exact ⟨max m k,fun n e =>
      ⟨a n (Nat.le_trans (Nat.le_max_left _ _) e),b n (Nat.le_trans (Nat.le_max_right _ _) e)⟩⟩
  | ex x p ih =>
    obtain ⟨k,e⟩ := h
    obtain ⟨m,b⟩ := ih _ e
    refine ⟨m,fun n hn => ⟨(k+n).toNat,?_⟩⟩
    have a := b n hn
    change p.typed (Function.update ((fun i : Int => (i+n).toNat) ∘ t) x (k+n).toNat)
    rw [← Function.comp_update (fun i : Int => (i+n).toNat) t x k]
    exact a

theorem integer_iff (p : Wff) : (∃ t, p.typedInt t) ↔ (∃ s, p.typed s) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨m,e⟩ := p.shift t h
    exact ⟨_,e m (Nat.le_refl m)⟩
  rintro ⟨t,h⟩
  refine ⟨(fun i => (t i : Int)),?_⟩
  induction p generalizing t with
  | bot => trivial
  | eq i j => exact congrArg Int.ofNat (show t i = t j from h)
  | mem i j =>
    change (t j : Int) = (t i : Int) + 1
    change t j = t i + 1 at h
    omega
  | imp p q ih jh => exact And.intro (ih t h.1) (jh t h.2)
  | ex x p ih =>
    obtain ⟨k,e⟩ := h
    refine ⟨(k : Int),?_⟩
    change p.typedInt (Function.update (Int.ofNat ∘ t) x (Int.ofNat k))
    rw [← Function.comp_update Int.ofNat t x k]
    exact ih _ e

def bind (σ : Nat → Nat) (x : Nat) (i : Nat) := if i = x then 0 else σ i + 1

def toDB (σ : Nat → Nat) : Wff → Formula
  | .bot => .bot
  | .eq i j => .eq (σ i) (σ j)
  | .mem i j => .mem (σ i) (σ j)
  | .imp p q => .imp (p.toDB σ) (q.toDB σ)
  | .ex i p => .ex (p.toDB (bind σ i))

variable {σ τ ρ : Nat → Nat} {p q : Wff}

/-- Ordinary satisfaction with updates at the bound variable. -/
def eval {M : Type} (R : M → M → Prop) (v : Nat → M) : Wff → Prop
  | .bot => False
  | .eq i j => v i = v j
  | .mem i j => R (v i) (v j)
  | .imp p q => p.eval R v → q.eval R v
  | .ex i p => ∃ a, p.eval R (Function.update v i a)

theorem holdsDB {M : Type} (R : M → M → Prop) (p : Wff) (σ : Nat → Nat) (v : Nat → M) :
    (p.toDB σ).holds R v ↔ p.eval R (v ∘ σ) := by
  induction p generalizing σ v with
  | bot | eq | mem => exact Iff.rfl
  | imp p q ih jh => exact imp_congr (ih σ v) (jh σ v)
  | ex x p ih =>
    apply exists_congr
    intro a
    have e : push a v ∘ bind σ x = Function.update (v ∘ σ) x a := by
      funext i
      by_cases he : i = x <;> simp [Function.update,bind,he,push]
    rw [ih,e]

theorem agree (p : Wff) (h : ∀ i, σ i = τ i ∨ p.fresh i) :
    p.toDB σ = p.toDB τ := by
  induction p generalizing σ τ with
  | bot => rfl
  | eq i j | mem i j =>
    have hi := (h i).resolve_right (fun a => a.1 rfl)
    have hj := (h j).resolve_right (fun a => a.2 rfl)
    simp only [toDB,hi,hj]
  | imp p q ih jh =>
    rw [toDB, toDB, ih (σ:=σ) (τ:=τ) (fun i => (h i).imp_right (fun a => a.1)),
      jh (σ:=σ) (τ:=τ) (fun i => (h i).imp_right (fun a => a.2))]
  | ex x p ih =>
    apply congrArg Formula.ex
    apply ih
    intro i
    by_cases hi : i = x
    · left; simp [bind,hi]
    rcases h i with eq | f
    · left; simp [bind,hi,eq]
    · right; exact Or.resolve_left f (Ne.symm hi)

theorem strat (p : Wff) (t : Nat → Nat) : (p.toDB σ).Strat t ↔ p.typed (t ∘ σ) := by
  induction p generalizing σ t with
  | bot | eq | mem => exact Iff.rfl
  | imp p q ih jh => exact and_congr (ih t) (jh t)
  | ex x p ih =>
    apply exists_congr
    intro k
    have e : push k t ∘ bind σ x = Function.update (t ∘ σ) x k := by
      funext i
      by_cases he : i = x <;> simp [Function.update,bind,he,push]
    rw [ih,e]

theorem rename (p : Wff) (σ ρ : Nat → Nat) :
    (p.toDB σ).rename ρ = p.toDB (ρ ∘ σ) := by
  induction p generalizing σ ρ with
  | bot | eq | mem => rfl
  | imp p q ih jh => simp [toDB,Formula.rename,ih,jh]
  | ex x p ih =>
    have e : Formula.up ρ ∘ bind σ x = bind (ρ ∘ σ) x := by
      funext i
      by_cases hi : i = x <;> simp [Formula.up,push,bind,hi]
    simp only [toDB,Formula.rename,ih,e]

def neg (p : Wff) := p.imp .bot
def all (x : Nat) (p : Wff) := (Wff.ex x p.neg).neg
def conj (p q : Wff) := (p.imp q.neg).neg
def iffF (p q : Wff) := (p.imp q).conj (q.imp p)
def ext := all 1 (all 2 (.imp (all 3 (iffF (.mem 3 1) (.mem 3 2))) (.eq 1 2)))
def comp (p : Wff) (x y : Nat) := Wff.ex y (all x (iffF (.mem x y) p))

theorem compDB {x y : Nat} (h : x ≠ y) (f : p.fresh y) :
    (p.comp x y).toDB id = (p.toDB id).compAxiom x := by
  have a : bind (bind id y) x x = 0 := by simp [bind]
  have b : bind (bind id y) x y = 1 := by simp [bind,Ne.symm h]
  have c : p.toDB (bind (bind id y) x) =
      (p.toDB id).rename (fun j => if j = x then 0 else j+2) := by
    rw [rename]
    apply agree
    intro i
    by_cases he : i = y
    · subst i; exact .inr f
    left
    by_cases hi : i = x <;> simp [bind,he,hi]
  change Formula.ex (Formula.all (Formula.iffF
    (.mem (bind (bind id y) x x) (bind (bind id y) x y))
    (p.toDB (bind (bind id y) x)))) = _
  rw [a,b,c]; rfl

/-- Capture-free simultaneous substitution. A binder may be alpha-renamed,
provided its new name avoids the images of the other free names. -/
inductive Subst : (Nat → Nat) → Wff → Wff → Prop where
  | bot {ρ : Nat → Nat} : Subst ρ .bot .bot
  | eq {ρ : Nat → Nat} (i j : Nat) : Subst ρ (.eq i j) (.eq (ρ i) (ρ j))
  | mem {ρ : Nat → Nat} (i j : Nat) : Subst ρ (.mem i j) (.mem (ρ i) (ρ j))
  | imp {ρ : Nat → Nat} {p q r s : Wff} : Subst ρ p q → Subst ρ r s → Subst ρ (.imp p r) (.imp q s)
  | ex {ρ : Nat → Nat} {p q : Wff} {x y : Nat} :
    (∀ z, z ≠ x → ρ z = y → p.fresh z) →
    Subst (Function.update ρ x y) p q → Subst ρ (.ex x p) (.ex y q)

/-- A bound on the images of all free names, without any finiteness
requirement on the map itself. -/
theorem fresh_bound (p : Wff) (ρ : Nat → Nat) :
    ∃ b, ∀ z, b ≤ ρ z → p.fresh z := by
  induction p with
  | bot => exact ⟨0,fun _ _ => trivial⟩
  | eq i j | mem i j =>
    refine ⟨max (ρ i) (ρ j) + 1,?_⟩
    intro z h
    constructor <;> rintro rfl <;> omega
  | imp p q ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,k⟩ := jh
    exact ⟨max n m,fun z a =>
      ⟨h z (Nat.le_trans (Nat.le_max_left _ _) a), k z (Nat.le_trans (Nat.le_max_right _ _) a)⟩⟩
  | ex x p ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun z a => Or.inr (h z a)⟩

/-- A capture-free substitution result exists even if the substitution
identifies parameters or sends a free name to an existing bound name. -/
theorem subst_exists (p : Wff) (ρ : Nat → Nat) : ∃ q, Subst ρ p q := by
  induction p generalizing ρ with
  | bot => exact ⟨_,.bot⟩
  | eq i j => exact ⟨_,.eq i j⟩
  | mem i j => exact ⟨_,.mem i j⟩
  | imp p q ih jh =>
    obtain ⟨_,a⟩ := ih ρ
    obtain ⟨_,b⟩ := jh ρ
    exact ⟨_,.imp a b⟩
  | ex x p ih =>
    obtain ⟨b,h⟩ := p.fresh_bound ρ
    obtain ⟨_,a⟩ := ih (Function.update ρ x b)
    exact ⟨_,.ex (fun z _ e => h z (Nat.le_of_eq e.symm)) a⟩

theorem substDB (a : Subst ρ p q) (σ : Nat → Nat) :
    q.toDB σ = p.toDB (σ ∘ ρ) := by
  induction a generalizing σ with
  | bot | eq | mem => rfl
  | imp _ _ ih jh => simp [toDB,ih,jh]
  | @ex ρ p q x y f _ ih =>
    rw [toDB,toDB,ih]
    apply congrArg Formula.ex
    apply agree
    intro i
    by_cases hi : i = x
    · left; simp [bind,hi]
    by_cases hj : ρ i = y
    · exact .inr (f i hi hj)
    left; simp [bind,hi,hj]

theorem instDB {x y : Nat} (a : Subst (Function.update id x y) p q) (σ : Nat → Nat) :
    q.toDB σ = (p.toDB (bind σ x)).inst (σ y) := by
  rw [substDB a,Formula.inst,rename]
  congr 1
  funext i
  by_cases he : i = x <;> simp [bind,he,push]

theorem eigenDB {x y : Nat} (a : Subst (Function.update id x y) p q)
    (h : x = y ∨ p.fresh y) (σ : Nat → Nat) :
    q.toDB (bind σ y) = p.toDB (bind σ x) := by
  rw [substDB a]
  apply agree
  intro i
  by_cases hi : i = x
  · left; simp [bind,hi]
  by_cases hj : i = y
  · subst i
    exact .inr (h.resolve_left (Ne.symm hi))
  left; simp [bind,hi,hj]

theorem raiseDB {x : Nat} (a : p.fresh x) (σ : Nat → Nat) :
    p.toDB (bind σ x) = (p.toDB σ).raise := by
  rw [Formula.raise,rename]
  apply agree
  intro i
  by_cases he : i = x
  · subst i; exact Or.inr a
  · left; simp [bind,he]

theorem raiseContext {Γ : List Wff} {x : Nat} (f : ∀ p ∈ Γ, Wff.fresh x p) (σ : Nat → Nat) :
    Γ.map (Wff.toDB (bind σ x)) = (Γ.map (Wff.toDB σ)).map Formula.raise := by
  rw [List.map_map]
  exact List.map_congr_left (fun p hp => raiseDB (f p hp) σ)

end Wff

open Wff

/-- Natural deduction with named variables and the usual eigenvariable
condition. Comprehension uses integer levels, with the type of each bound
name local to its own quantifier. The two nonlogical rules are extensionality and comprehension. -/
inductive ND : List Wff → Wff → Prop where
  | hyp {Γ p} : p ∈ Γ → ND Γ p
  | weak {Γ Δ p} : (∀ a ∈ Γ, a ∈ Δ) → ND Γ p → ND Δ p
  | cut {Γ p q} : ND Γ p → ND (p :: Γ) q → ND Γ q
  | absurd {Γ p} : ND Γ .bot → ND Γ p
  | raa {Γ p} : ND (p.neg :: Γ) .bot → ND Γ p
  | impI {Γ p q} : ND (p :: Γ) q → ND Γ (.imp p q)
  | impE {Γ p q} : ND Γ (.imp p q) → ND Γ p → ND Γ q
  | exI {Γ p q x y} : Subst (Function.update id x y) p q → ND Γ q → ND Γ (.ex x p)
  | exE {Γ p q a x y} : Subst (Function.update id x y) p a → (x = y ∨ Wff.fresh y p) →
      (∀ r ∈ Γ, Wff.fresh y r) → Wff.fresh y q →
      ND Γ (.ex x p) → ND (a :: Γ) q → ND Γ q
  | allI {Γ p x} : (∀ r ∈ Γ, Wff.fresh x r) → ND Γ p → ND Γ (.all x p)
  | allE {Γ p q x y} : Subst (Function.update id x y) p q → ND Γ (.all x p) → ND Γ q
  | refl {Γ} (i : Nat) : ND Γ (.eq i i)
  | replace {Γ p q r x i j} : Subst (Function.update id x i) p q →
      Subst (Function.update id x j) p r → ND Γ (.eq i j) → ND Γ q → ND Γ r
  | ext {Γ} : ND Γ Wff.ext
  | comp {Γ} (p : Wff) (x y : Nat) : x ≠ y → p.fresh y → (∃ t, p.typedInt t) →
      ND Γ (p.comp x y)
  | subst {Γ Δ p q ρ} : (∀ a ∈ Γ, ∃ b ∈ Δ, Subst ρ a b) → Subst ρ p q → ND Γ p → ND Δ q

/-- A uniform translation for arbitrary assignments of free names to indices.
The assignment need not be injective. -/
theorem translate {Γ : List Wff} {p : Wff} (d : ND Γ p) (σ : Nat → Nat) :
    Derives (Γ.map (toDB σ)) (p.toDB σ) := by
  induction d generalizing σ with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | weak h _ ih =>
    apply Derives.weak _ (ih σ)
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map_of_mem (h _ hp)
  | cut _ _ ih jh => exact Derives.cut (ih σ) (jh σ)
  | absurd _ ih => exact Derives.absurd (ih σ)
  | raa _ ih => exact Derives.raa (ih σ)
  | impI _ ih => exact Derives.impI (ih σ)
  | impE _ _ ih jh => exact Derives.impE (ih σ) (jh σ)
  | @exI Γ p q x y h _ ih =>
    have a := ih σ
    rw [instDB h] at a
    exact Derives.exI (σ y) a
  | @exE Γ p q a x y k l f g _ _ ih jh =>
    have b := jh (bind σ y)
    rw [List.map_cons,raiseContext f,raiseDB g,eigenDB k l] at b
    exact Derives.exE (ih σ) b
  | @allI Γ p x f _ ih =>
    have a := ih (bind σ x)
    rw [raiseContext f] at a
    apply Derives.impI
    apply Derives.exE (p := (p.toDB (bind σ x)).neg) (.hyp List.mem_cons_self)
    apply Derives.impE (.hyp List.mem_cons_self)
    exact Derives.weak (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) a
  | @allE Γ p q x y h _ ih =>
    rw [instDB h]
    apply Derives.raa
    exact Derives.impE (Derives.weak (fun _ a => List.mem_cons_of_mem _ a) (ih σ))
      (Derives.exI (p := (p.toDB (bind σ x)).neg) (σ y) (.hyp List.mem_cons_self))
  | refl i => exact Derives.refl (σ i)
  | @replace Γ p q r x i j h k _ _ ih jh =>
    have a := jh σ
    rw [instDB h] at a
    rw [instDB k]
    exact Derives.replace (p.toDB (bind σ x)) (ih σ) a
  | ext => exact Derives.ext
  | @comp Γ p x y h f t =>
    -- Preserve separate parameter types until after comprehension.
    -- Identifying names via σ can destroy stratification of the matrix.
    obtain ⟨l,hl⟩ := p.integer_iff.mp t
    have a : Derives [] ((p.comp x y).toDB id) := by
      rw [compDB h f]
      exact Derives.comp _ _ ⟨l,(strat _ _).mpr hl⟩
    have b := Derives.subst σ a
    rw [Wff.rename] at b
    exact Derives.weak (by simp) b
  | @subst Γ Δ p q ρ h k _ ih =>
    rw [substDB k]
    apply Derives.weak _ (ih (σ ∘ ρ))
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,e⟩ := h u hu
    exact List.mem_map.mpr ⟨v,hv,substDB e σ⟩

/-- Comprehension in named syntax for every ambient assignment. -/
theorem named_comprehension {M : Type} {R : M → M → Prop} (h : Model R)
    (v : Nat → M) (p : Wff) (hp : ∃ t, p.typedInt t) (x : Nat) :
    ∃ y, ∀ a, R a y ↔ p.eval R (Function.update v x a) := by
  obtain ⟨l,hl⟩ := p.integer_iff.mp hp
  obtain ⟨y,e⟩ := h.comp v (p.toDB id) ⟨l,(strat _ _).mpr hl⟩ x
  exact ⟨y,fun a => (e a).trans (p.holdsDB R id _)⟩

theorem refutation (d : ND [] .bot) : Derives [] .bot := translate d id

/-- This implication uses only the syntactic translation. -/
theorem named_consistency (h : ¬ Derives [] .bot) : ¬ ND [] .bot :=
  fun d => h (refutation d)

/-- Every named refutation would refute the coded consistency statement
in each pure ZC model, including externally ill-founded models. -/
theorem named_denial {M : Type} {s : ZF.Str M} (h : ZF.PureModels s)
    (d : ND [] .bot) (v : Nat → M) : ¬ ZF.Code.NFConsistency.eval s v :=
  ZF.Code.refutation_falsifies h (refutation d) v


#print axioms Wff.shift
#print axioms Wff.integer_iff
#print axioms Wff.holdsDB
#print axioms Wff.agree
#print axioms Wff.strat
#print axioms Wff.rename
#print axioms Wff.compDB
#print axioms Wff.fresh_bound
#print axioms Wff.subst_exists
#print axioms Wff.substDB
#print axioms Wff.instDB
#print axioms Wff.eigenDB
#print axioms Wff.raiseDB
#print axioms Wff.raiseContext
#print axioms translate
#print axioms named_comprehension
#print axioms refutation
#print axioms named_consistency
#print axioms named_denial
end Direct.DB.NamedAudit

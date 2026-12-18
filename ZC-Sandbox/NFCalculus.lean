import NFSyntax

/-!
# Syntactic consistency for first-order NF

The language has only variables as terms. The finite context indexes free
variables, not hypotheses. A quantifier introduces slot zero. The axioms
are Extensionality and every stratified comprehension instance, with all
parameters free. The calculus permits unstratified formulas everywhere
except in the premise selecting an instance of comprehension.

Bottom is the formula ∃x ¬(x=x). Its negation follows from equality alone.
All formulas, axiom instances and inference rules below are syntactic.
The model and its interpretation occur only in soundness.
-/

namespace ZFF.Small.NF
variable {m n : Nat} {X : Type} {E : Base X}

namespace Formula

/-- Simultaneous capture-avoiding substitution. -/
def ren : {n m : Nat} → Formula n → (Fin n → Fin m) → Formula m
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .neg p, f => .neg (ren p f)
  | _, _, .and p q, f => .and (ren p f) (ren q f)
  | _, _, .ex p, f => .ex (ren p (Fin.cases 0 (fun i => (f i).succ)))

def wk (p : Formula n) : Formula (n+1) := p.ren Fin.succ
def inst (p : Formula (n+1)) (t : Fin n) : Formula n :=
  p.ren (Fin.cases t id)
def bot : Formula n := .ex (.neg (.eq 0 0))
def imp (p q : Formula n) : Formula n := .neg (.and p (.neg q))
def disj (p q : Formula n) : Formula n := .neg (.and (.neg p) (.neg q))
def bi (p q : Formula n) : Formula n := .and (p.imp q) (q.imp p)
def all (p : Formula (n+1)) : Formula n := .neg (.ex (.neg p))

/-- ∀a ∀b ((∀x (x∈a ↔ x∈b)) → a=b). -/
def extensionality : Formula n :=
  .all (.all (.imp (.all (.bi (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

/-- ∃y ∀x (x∈y ↔ p(x,parameters)). Slot one is reserved for y. -/
def comp (p : Formula (n+1)) : Formula n :=
  .ex (.all (.bi (.mem 0 1) (p.ren (Fin.cases 0 (fun i => i.succ.succ)))))

end Formula

inductive Axiom : {n : Nat} → Formula n → Prop where
  | ext {n : Nat} : Axiom (Formula.extensionality (n := n))
  | comp {n : Nat} (p : Formula (n+1)) (typed : ∃ τ, p.Typed τ) : Axiom p.comp

/-- Classical natural deduction. In exE and allI a new variable is
unavailable to the surrounding hypotheses. The drop rule removes a
fresh variable from a deduction over a nonempty domain. -/
inductive Derives : {n : Nat} → List (Formula n) → Formula n → Prop where
  | hyp {n : Nat} {Γ : List (Formula n)} {p} : p ∈ Γ → Derives Γ p
  | ax {n : Nat} {Γ : List (Formula n)} {p} : Axiom p → Derives Γ p
  | weaken {n : Nat} {Γ Δ : List (Formula n)} {p} :
      (∀ q, q ∈ Γ → q ∈ Δ) → Derives Γ p → Derives Δ p
  | sub {n m : Nat} {Γ : List (Formula n)} {p : Formula n} (f : Fin n → Fin m) :
      Derives Γ p → Derives (Γ.map (fun q => q.ren f)) (p.ren f)
  | drop {n : Nat} {Γ : List (Formula n)} {p : Formula n} :
      Derives (Γ.map Formula.wk) p.wk → Derives Γ p
  | botE {n : Nat} {Γ : List (Formula n)} {p} : Derives Γ .bot → Derives Γ p
  | negI {n : Nat} {Γ : List (Formula n)} {p} : Derives (p :: Γ) .bot → Derives Γ (.neg p)
  | negE {n : Nat} {Γ : List (Formula n)} {p} : Derives Γ (.neg p) → Derives Γ p → Derives Γ .bot
  | dne {n : Nat} {Γ : List (Formula n)} {p} : Derives Γ (.neg (.neg p)) → Derives Γ p
  | andI {n : Nat} {Γ : List (Formula n)} {p q} :
      Derives Γ p → Derives Γ q → Derives Γ (.and p q)
  | andL {n : Nat} {Γ : List (Formula n)} {p q} : Derives Γ (.and p q) → Derives Γ p
  | andR {n : Nat} {Γ : List (Formula n)} {p q} : Derives Γ (.and p q) → Derives Γ q
  | impI {n : Nat} {Γ : List (Formula n)} {p q} : Derives (p :: Γ) q → Derives Γ (.imp p q)
  | impE {n : Nat} {Γ : List (Formula n)} {p q} : Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | orL {n : Nat} {Γ : List (Formula n)} {p q} : Derives Γ p → Derives Γ (.disj p q)
  | orR {n : Nat} {Γ : List (Formula n)} {p q} : Derives Γ q → Derives Γ (.disj p q)
  | orE {n : Nat} {Γ : List (Formula n)} {p q r} :
      Derives Γ (.disj p q) → Derives (p :: Γ) r → Derives (q :: Γ) r → Derives Γ r
  | allI {n : Nat} {Γ : List (Formula n)} {p} :
      Derives (Γ.map Formula.wk) p → Derives Γ (.all p)
  | allE {n : Nat} {Γ : List (Formula n)} {p : Formula (n+1)} (i : Fin n) :
      Derives Γ (.all p) → Derives Γ (p.inst i)
  | exI {n : Nat} {Γ : List (Formula n)} (p : Formula (n+1)) (i : Fin n) :
      Derives Γ (p.inst i) → Derives Γ (.ex p)
  | exE {n : Nat} {Γ : List (Formula n)} {p : Formula (n+1)} {q : Formula n} :
      Derives Γ (.ex p) → Derives (p :: Γ.map Formula.wk) q.wk → Derives Γ q
  | refl {n : Nat} {Γ : List (Formula n)} (i : Fin n) : Derives Γ (.eq i i)
  | subst {n : Nat} {Γ : List (Formula n)} {i j} (p : Formula (n+1)) :
      Derives Γ (.eq i j) → Derives Γ (p.inst i) → Derives Γ (p.inst j)

/-- No closed derivation of a contradiction from the NF axioms. -/
def Con : Prop := ¬ Derives ([] : List (Formula 0)) Formula.bot

namespace Formula

theorem ren_eval (p : Formula n) (f : Fin n → Fin m) (ρ : Fin m → X) :
    (p.ren f).eval E ρ ↔ p.eval E (fun i => ρ (f i)) := by
  induction p generalizing m with
  | eq => exact Iff.rfl
  | mem => exact Iff.rfl
  | neg p ih => exact not_congr (ih f ρ)
  | and p q ihp ihq => exact and_congr (ihp f ρ) (ihq f ρ)
  | ex p ih =>
    apply exists_congr
    intro x
    refine (ih (Fin.cases 0 (fun i => (f i).succ)) (Fin.cases x ρ)).trans ?_
    apply iff_of_eq
    apply congrArg (p.eval E)
    funext i
    cases i using Fin.cases <;> simp

theorem wk_eval (p : Formula n) (ρ : Fin n → X) (x : X) :
    p.wk.eval E (Fin.cases x ρ) ↔ p.eval E ρ := by
  refine (p.ren_eval Fin.succ (Fin.cases x ρ)).trans ?_
  simp

theorem inst_eval (p : Formula (n+1)) (ρ : Fin n → X) (i : Fin n) :
    (p.inst i).eval E ρ ↔ p.eval E (Fin.cases (ρ i) ρ) := by
  refine (p.ren_eval (Fin.cases i id) ρ).trans ?_
  apply iff_of_eq
  apply congrArg (p.eval E)
  funext j
  cases j using Fin.cases <;> simp

theorem bot_false (ρ : Fin n → X) : ¬ (bot.eval E ρ) := by
  rintro ⟨_,h⟩
  exact h rfl

theorem imp_eval (p q : Formula n) (ρ : Fin n → X) :
    (p.imp q).eval E ρ ↔ (p.eval E ρ → q.eval E ρ) := by
  change (¬ (p.eval E ρ ∧ ¬ q.eval E ρ)) ↔ _
  exact ⟨fun h hp => Classical.byContradiction (fun hq => h ⟨hp,hq⟩),
    fun h k => k.2 (h k.1)⟩

theorem disj_eval (p q : Formula n) (ρ : Fin n → X) :
    (p.disj q).eval E ρ ↔ (p.eval E ρ ∨ q.eval E ρ) := by
  change (¬ (¬ p.eval E ρ ∧ ¬ q.eval E ρ)) ↔ _
  exact ⟨fun h => Classical.byContradiction (fun k =>
    h ⟨fun hp => k (.inl hp),fun hq => k (.inr hq)⟩), fun h k => h.elim k.1 k.2⟩

theorem bi_eval (p q : Formula n) (ρ : Fin n → X) :
    (p.bi q).eval E ρ ↔ (p.eval E ρ ↔ q.eval E ρ) :=
  (and_congr (p.imp_eval q ρ) (q.imp_eval p ρ)).trans iff_iff_implies_and_implies.symm

theorem all_eval (p : Formula (n+1)) (ρ : Fin n → X) :
    p.all.eval E ρ ↔ ∀ x, p.eval E (Fin.cases x ρ) := by
  change (¬ ∃ x, ¬ p.eval E (Fin.cases x ρ)) ↔ _
  exact ⟨fun h x => Classical.byContradiction fun hx => h ⟨x,hx⟩,
    fun h ⟨x,hx⟩ => hx (h x)⟩

theorem ext_eval (ρ : Fin n → X) : extensionality.eval E ρ ↔
    ∀ a b, (∀ x, E.mem x a ↔ E.mem x b) → a = b := by
  simp only [extensionality, all_eval, imp_eval, bi_eval, eval]
  exact Iff.rfl

theorem comp_eval (p : Formula (n+1)) (ρ : Fin n → X) : p.comp.eval E ρ ↔
    ∃ y, ∀ x, E.mem x y ↔ p.eval E (Fin.cases x ρ) := by
  unfold comp
  simp only [eval, all_eval, bi_eval, ren_eval]
  apply exists_congr
  intro y
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply iff_of_eq
  apply congrArg (p.eval E)
  funext i
  cases i using Fin.cases <;> simp

end Formula

/-- The two semantic NF conditions are equivalent
to truth of all syntactic axiom instances under all assignments. -/
theorem axioms_iff :
    (∀ {n} (p : Formula n), Axiom p → ∀ ρ, p.eval E ρ) ↔
    (∀ a b, (∀ x, E.mem x a ↔ E.mem x b) → a = b) ∧ Comprehension E := by
  constructor
  · intro h
    refine ⟨(Formula.ext_eval Fin.elim0).mp (h _ .ext Fin.elim0), ?_⟩
    intro n p hp ρ
    exact (p.comp_eval ρ).mp (h _ (.comp p hp) ρ)
  · rintro ⟨e,c⟩ n p hp ρ
    cases hp with
    | ext => exact (Formula.ext_eval ρ).mpr e
    | comp p ht => exact (p.comp_eval ρ).mpr (c p ht ρ)

def Holds (E : Base X) (ρ : Fin n → X) (Γ : List (Formula n)) : Prop :=
  ∀ p, p ∈ Γ → p.eval E ρ

variable {ρ : Fin n → X} {Γ : List (Formula n)} {p : Formula n}

theorem Holds.cons (h : Holds E ρ Γ) (hp : p.eval E ρ) : Holds E ρ (p :: Γ) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact h q hq

theorem Holds.wk (h : Holds E ρ Γ) (x : X) :
    Holds E (Fin.cases x ρ) (Γ.map Formula.wk) := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact (r.wk_eval ρ x).mpr (h r hr)

theorem Holds.sub {f : Fin n → Fin m} {σ : Fin m → X}
    (h : Holds E σ (Γ.map (fun q => q.ren f))) :
    Holds E (fun i => σ (f i)) Γ := by
  intro q hq
  exact (q.ren_eval f σ).mp (h _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

theorem Derives.sound (d : Derives Γ p) (dom : Nonempty X)
    (ext : ∀ a b, (∀ x, E.mem x a ↔ E.mem x b) → a = b)
    (comp : Comprehension E) (ρ : Fin n → X) (h : Holds E ρ Γ) : p.eval E ρ := by
  induction d with
  | hyp hp => exact h _ hp
  | ax hp => exact axioms_iff.mpr ⟨ext,comp⟩ _ hp ρ
  | weaken sub _ ih => exact ih ρ (fun q hq => h q (sub q hq))
  | sub f _ ih => exact (Formula.ren_eval _ f ρ).mpr (ih _ h.sub)
  | drop _ ih =>
    obtain ⟨x⟩ := dom
    exact (Formula.wk_eval _ ρ x).mp (ih _ (h.wk x))
  | botE _ ih => exact False.elim (Formula.bot_false ρ (ih ρ h))
  | negI _ ih => exact fun hp => Formula.bot_false ρ (ih ρ (h.cons hp))
  | negE _ _ i j => exact (i ρ h (j ρ h)).elim
  | dne _ ih => exact Classical.byContradiction (ih ρ h)
  | andI _ _ i j => exact ⟨i ρ h, j ρ h⟩
  | andL _ ih => exact (ih ρ h).1
  | andR _ ih => exact (ih ρ h).2
  | impI _ ih => exact (Formula.imp_eval _ _ ρ).mpr fun hp => ih ρ (h.cons hp)
  | impE _ _ i j => exact (Formula.imp_eval _ _ ρ).mp (i ρ h) (j ρ h)
  | orL _ ih => exact (Formula.disj_eval _ _ ρ).mpr (.inl (ih ρ h))
  | orR _ ih => exact (Formula.disj_eval _ _ ρ).mpr (.inr (ih ρ h))
  | orE _ _ _ i j k =>
    rcases (Formula.disj_eval _ _ ρ).mp (i ρ h) with hp | hq
    · exact j ρ (h.cons hp)
    · exact k ρ (h.cons hq)
  | allI _ ih => exact (Formula.all_eval _ ρ).mpr fun x => ih _ (h.wk x)
  | allE i _ ih => exact (Formula.inst_eval _ ρ i).mpr ((Formula.all_eval _ ρ).mp (ih ρ h) (ρ i))
  | exI p i _ ih => exact ⟨ρ i, (p.inst_eval ρ i).mp (ih ρ h)⟩
  | exE _ _ i j =>
    obtain ⟨x,hx⟩ := i ρ h
    exact (Formula.wk_eval _ ρ x).mp (j _ ((h.wk x).cons hx))
  | refl => rfl
  | @subst _ _ i j p _ _ hi hj =>
    have eq : ρ i = ρ j := hi ρ h
    apply (p.inst_eval ρ j).mpr
    rw [← eq]
    exact (p.inst_eval ρ i).mp (hj ρ h)

theorem con_of_ext_comprehension (h : Nonempty X)
    (e : ∀ a b, (∀ x, E.mem x a ↔ E.mem x b) → a = b) (c : Comprehension E) : Con := by
  intro d
  exact Formula.bot_false Fin.elim0
    (d.sound h e c Fin.elim0 (fun _ hp => (List.not_mem_nil hp).elim))

theorem con_of_model (b : Basis E) (c : Comprehension E) : Con :=
  con_of_ext_comprehension b.inhabited b.ext c

namespace Controls

/-- A derivation using a genuine instance with one free parameter. -/
theorem singleton_scheme :
    Derives [] (Formula.eq (0 : Fin 2) 1).comp :=
  .ax (.comp _ ⟨fun _ => 0, rfl⟩)

def russell : Formula 1 := .neg (.mem 0 0)

theorem russell_untyped : ¬ ∃ τ, russell.Typed τ := by
  rintro ⟨τ,h⟩
  change τ 0 = τ 0 + 1 at h
  omega

/-- Negative control. Allowing the forbidden instance as an extra
hypothesis produces an explicit finite derivation of bottom. -/
theorem russell_contradiction : Derives [russell.comp] Formula.bot := by
  let b : Formula 2 := .bi (.mem 0 1) (.neg (.mem 0 0))
  let a : Formula 1 := .mem 0 0
  let Δ : List (Formula 1) := b.all :: [russell.comp.wk]
  have eqv : Derives Δ (.bi a (.neg a)) :=
    .allE (p := b) 0 (.hyp List.mem_cons_self)
  have neg : Derives Δ (.neg a) := by
    apply Derives.negI
    have h : Derives (a :: Δ) a := .hyp List.mem_cons_self
    have e : Derives (a :: Δ) (.imp a (.neg a)) :=
      .weaken (fun _ i => List.mem_cons_of_mem _ i) (.andL eqv)
    exact .negE (.impE e h) h
  have contra : Derives Δ Formula.bot := .negE neg (.impE (.andR eqv) neg)
  exact .exE (p := b.all) (.hyp List.mem_cons_self) contra

/-- In the actual calculus consistency rules out a theorem asserting
the Russell instance, even as a derived result. -/
theorem russell_underivable (h : Con) : ¬ Derives [] russell.comp := by
  intro d
  have ht : Derives [] (.imp russell.comp Formula.bot) := .impI russell_contradiction
  exact h (.impE ht d)

end Controls

end ZFF.Small.NF

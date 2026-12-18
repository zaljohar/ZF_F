import ZF.CodeSep
import ZF.Soundness
import ZF.TheoryClosure

/-! First-order clauses used for constructing the truth tables. Each partial
value of the recursion is a subset of the assignment set. The bound X is
the power set of the assignment set. There is no ambient satisfaction
predicate in the clauses. -/
namespace ZF.Code.TruthBuild
variable {M : Type} (s : Str M)
def prev (X G v p : M) : Prop :=
  ∃ y, s.mem y X ∧ s.mem (c s p y) G ∧ s.mem v y

def step (b u r a X G v f : M) : Prop :=
  (∃ i j x y, f = eqF s i j ∧ s.mem (c s i x) v ∧ s.mem (c s j y) v ∧ x = y) ∨
  (∃ i j x y, f = memF s i j ∧ s.mem (c s i x) v ∧ s.mem (c s j y) v ∧ s.mem (c s x y) r) ∨
  (∃ p q, f = impF s p q ∧ (prev s X G v p → prev s X G v q)) ∨
  (∃ p x w, f = exF s p ∧ s.mem x u ∧
    Push s (store s b) (tables s u r a (o s) (o s)) v x w ∧ prev s X G w p)

def ctxStep (t X G v f : M) : Prop :=
  f = o s ∨ ∃ p g, f = c s p g ∧ s.mem (c s v p) t ∧ prev s X G v g

def rule (b u r a X G f y : M) : Prop :=
  ∀ v, s.mem v y ↔ s.mem v a ∧ step s b u r a X G v f
def listRule (t a X G f y : M) : Prop :=
  ∀ v, s.mem v y ↔ s.mem v a ∧ ctxStep s t X G v f

def action (v : Nat → M) := rule s (v 3) (v 4) (v 5) (v 6) (v 7) (v 2) (v 1) (v 0)
def listAction (v : Nat → M) := listRule s (v 3) (v 4) (v 5) (v 2) (v 1) (v 0)

def stepQ : Relation 8 action := by reify_fo
def listQ : Relation 6 listAction := by reify_fo

variable {s} {X G b u r a t : M}

theorem step_bot (h : CodeModels s) (v : M) : ¬ step s b u r a X G v (o s) := by
  rintro (⟨i,j,x,y,hf,_⟩|⟨i,j,x,y,hf,_⟩|⟨p,q,hf,_⟩|⟨p,x,w,hf,_⟩)
  all_goals exact h.pair_ne_zero _ _ hf.symm

theorem tag_ne (h : CodeModels s) {i j : Nat} (ij : i ≠ j) {x y : M} :
    c s (numCode s i) x ≠ c s (numCode s j) y := by
  intro hc
  exact ij ((h.free).num_inj (h.pair_inj.mp hc).1)

theorem step_eq (h : CodeModels s) {v i j : M} :
    step s b u r a X G v (eqF s i j) ↔
      ∃ x y, s.mem (c s i x) v ∧ s.mem (c s j y) v ∧ x = y := by
  constructor
  · rintro (⟨k,l,x,y,hf,hx,hy,he⟩|⟨k,l,x,y,hf,_⟩|⟨p,q,hf,_⟩|⟨p,x,w,hf,_⟩)
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp hf).2
      exact ⟨x,y,hx,hy,he⟩
    · exact (tag_ne h (show 0 ≠ 1 by decide) hf).elim
    · exact (tag_ne h (show 0 ≠ 2 by decide) hf).elim
    · exact (tag_ne h (show 0 ≠ 3 by decide) hf).elim
  · rintro ⟨x,y,hx,hy,he⟩
    exact .inl ⟨i,j,x,y,rfl,hx,hy,he⟩

theorem step_mem (h : CodeModels s) {v i j : M} :
    step s b u r a X G v (memF s i j) ↔
      ∃ x y, s.mem (c s i x) v ∧ s.mem (c s j y) v ∧ s.mem (c s x y) r := by
  constructor
  · rintro (⟨k,l,x,y,hf,_⟩|⟨k,l,x,y,hf,hx,hy,he⟩|⟨p,q,hf,_⟩|⟨p,x,w,hf,_⟩)
    · exact (tag_ne h (show 1 ≠ 0 by decide) hf).elim
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp hf).2
      exact ⟨x,y,hx,hy,he⟩
    · exact (tag_ne h (show 1 ≠ 2 by decide) hf).elim
    · exact (tag_ne h (show 1 ≠ 3 by decide) hf).elim
  · rintro ⟨x,y,hx,hy,he⟩
    exact .inr (.inl ⟨i,j,x,y,rfl,hx,hy,he⟩)

theorem step_imp (h : CodeModels s) {v p q : M} :
    step s b u r a X G v (impF s p q) ↔ (prev s X G v p → prev s X G v q) := by
  constructor
  · rintro (⟨k,l,x,y,hf,_⟩|⟨k,l,x,y,hf,_⟩|⟨i,j,hf,hi⟩|⟨i,x,w,hf,_⟩)
    · exact (tag_ne h (show 2 ≠ 0 by decide) hf).elim
    · exact (tag_ne h (show 2 ≠ 1 by decide) hf).elim
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp hf).2
      exact hi
    · exact (tag_ne h (show 2 ≠ 3 by decide) hf).elim
  · exact fun hi => .inr (.inr (.inl ⟨p,q,rfl,hi⟩))

theorem step_ex (h : CodeModels s) {v p : M} :
    step s b u r a X G v (exF s p) ↔
    ∃ x w, s.mem x u ∧ Push s (store s b) (tables s u r a (o s) (o s)) v x w ∧ prev s X G w p := by
  constructor
  · rintro (⟨k,l,x,y,hf,_⟩|⟨k,l,x,y,hf,_⟩|⟨i,j,hf,_⟩|⟨i,x,w,hf,hi⟩)
    · exact (tag_ne h (show 3 ≠ 0 by decide) hf).elim
    · exact (tag_ne h (show 3 ≠ 1 by decide) hf).elim
    · exact (tag_ne h (show 3 ≠ 2 by decide) hf).elim
    · have hi' : p = i := (h.pair_inj.mp hf).2
      subst i
      exact ⟨x,w,hi⟩
  · exact fun ⟨x,w,hi⟩ => .inr (.inr (.inr ⟨p,x,w,rfl,hi⟩))

theorem step_cons (h : CodeModels s) {v p g : M} :
    ctxStep s t X G v (c s p g) ↔ s.mem (c s v p) t ∧ prev s X G v g := by
  constructor
  · rintro (hf|⟨i,j,hf,hi⟩)
    · exact (h.pair_ne_zero _ _ hf).elim
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp hf
      exact hi
  · exact fun hi => .inr ⟨p,g,rfl,hi⟩
end ZF.Code.TruthBuild

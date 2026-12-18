import ZF.Pack
import ZF.TheoryClosure
import ZF.Interface

/-! A bounded algebra of pair codes needs Separation, finite unions,
adjoining one element and a single set closed under its coding operation.
The operation need not be the Kuratowski pair of the ambient structure.
These properties will be proved for each admissible coding in pure ZC. -/
namespace ZF.Code.Finite
variable {M : Type} (s : Str M)

structure CodeSpace : Prop where
  free : Free s
  empty : ∀ x, ¬ s.mem x s.zero
  binUnion : ∀ x y, ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ s.mem t y
  adjoin : ∀ x a, ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ t = a
  sep : ∀ A (q : Form) v, ∃ B, ∀ x, s.mem x B ↔
    s.mem x A ∧ q.eval s (Function.update v 0 x)
  bound : ∃ H, Trees s H

variable {s} {H : M}

def Domain (s : Str M) (H : M) : Prop :=
  s.mem (o s) H ∧ (∀ x y, s.mem (c s x y) H ↔ s.mem x H ∧ s.mem y H) ∧
    (∀ B, s.mem (o s) B → (∀ x y, s.mem x B → s.mem y B → s.mem (c s x y) B) →
      ∀ x, s.mem x H → s.mem x B)

def AllTrees (s : Str M) (x : M) := ∀ B, Trees s B → s.mem x B
def OneStep (s : Str M) (x : M) := x = o s ∨
  ∃ a b, x = c s a b ∧ AllTrees s a ∧ AllTrees s b

def allQ : Predicate AllTrees := by reify_fo
def onceQ : Predicate OneStep := by reify_fo

theorem allPair {x y : M} (hx : AllTrees s x) (hy : AllTrees s y) :
    AllTrees s (c s x y) := fun B t => t.2 x y (hx B t) (hy B t)

/-- Intersect all closed sets by Separation inside one fixed bound.
A second application of Separation supplies the destructor property. -/
theorem domain_exists (h : CodeSpace s) : ∃ D, Domain s D := by
  obtain ⟨H,hH⟩ := h.bound
  obtain ⟨D,hD⟩ := h.sep H allQ.form (fun _ => s.zero)
  obtain ⟨A,hA⟩ := h.sep H onceQ.form (fun _ => s.zero)
  have ed (x : M) : s.mem x D ↔ AllTrees s x := by
    rw [hD,allQ.correct,Function.update_self]
    exact ⟨And.right,fun t => ⟨t H hH,t⟩⟩
  have ea (x : M) : s.mem x A ↔ OneStep s x := by
    rw [hA,onceQ.correct,Function.update_self]
    refine ⟨And.right,fun t => ⟨?_,t⟩⟩
    rcases t with rfl|⟨u,v,rfl,l,r⟩
    · exact hH.1
    · exact allPair l r H hH
  have sub (x : M) (hx : s.mem x A) : AllTrees s x := by
    rcases (ea x).mp hx with rfl|⟨u,v,rfl,l,r⟩
    · exact fun _ t => t.1
    · exact allPair l r
  have tr : Trees s A :=
    ⟨(ea _).mpr (.inl rfl),fun a b ha hb =>
      (ea _).mpr (.inr ⟨a,b,rfl,sub a ha,sub b hb⟩)⟩
  refine ⟨D,(ed _).mpr (fun _ t => t.1), ?_, ?_⟩
  · intro a b
    rw [ed,ed,ed]
    refine ⟨fun t => ?_,fun p => allPair p.1 p.2⟩
    obtain ⟨u,v,e,l,r⟩ := ((ea _).mp (t A tr)).resolve_left (h.free.ne a b)
    obtain ⟨rfl,rfl⟩ := h.free.inj.mp e
    exact ⟨l,r⟩
  · intro B z p x hx
    exact (ed x).mp hx B ⟨z,p⟩

end ZF.Code.Finite

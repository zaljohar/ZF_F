import ZF.ProofRules

/-! A consistent root has an assignment to all the ground clauses.
In the metatheory, grow a family of literals all of whose finite lists
are open. At each step decide a new atom. The inflationary fixed-point
lemma is adapted from the graph project's ZFF/Filter.lean. -/

namespace ZF.Henkin
namespace Increasing


universe u
variable {α : Type u}

def Below (x y : α → Prop) : Prop := ∀ a, x a → y a

theorem Below.refl (x : α → Prop) : Below x x := fun _ h => h

theorem Below.trans {x y z : α → Prop} (h : Below x y) (k : Below y z) :
    Below x z := fun a ha => k a (h a ha)

theorem Below.antisymm {x y : α → Prop} (h : Below x y) (k : Below y x) :
    x = y := funext fun a => propext ⟨h a, k a⟩

def join (s : (α → Prop) → Prop) : α → Prop :=
  fun a => ∃ x, s x ∧ x a

def Chain (s : (α → Prop) → Prop) : Prop :=
  ∀ x y, s x → s y → Below x y ∨ Below y x

theorem member_below {s : (α → Prop) → Prop} {x : α → Prop} (hx : s x) :
    Below x (join s) := fun _ ha => ⟨x, hx, ha⟩

theorem join_below {s : (α → Prop) → Prop} {y : α → Prop}
    (hy : ∀ x, s x → Below x y) : Below (join s) y := by
  rintro a ⟨x, hx, ha⟩
  exact hy x hx a ha

variable (b : α → Prop) (f : (α → Prop) → (α → Prop))

/-- The sets obtained from b by the chosen step and nonempty chain unions. -/
inductive Built (b : α → Prop) (f : (α → Prop) → (α → Prop)) : (α → Prop) → Prop where
  | base : Built b f b
  | step {x} : Built b f x → Built b f (f x)
  | limit (s : (α → Prop) → Prop) : (∃ x, s x) → Chain s →
      (∀ x, s x → Built b f x) → Built b f (join s)

variable {b f}

theorem base_below {x} (hx : Built b f x) (hg : ∀ y, Below y (f y)) : Below b x := by
  induction hx with
  | base => exact .refl _
  | step _ ih => exact ih.trans (hg _)
  | limit s hn _ _ ih =>
    obtain ⟨a, ha⟩ := hn
    exact (ih a ha).trans (member_below ha)

def Cut (b : α → Prop) (f : (α → Prop) → α → Prop) (x : α → Prop) : Prop :=
  ∀ y, Built b f y → Below y x → y = x ∨ Below (f y) x

/-- No built set lies strictly between a cut and its chosen successor. -/
theorem gap {x y} (hg : ∀ z, Below z (f z))
    (hx : Built b f x) (cx : Cut b f x) (hy : Built b f y) :
    Below y x ∨ Below (f x) y := by
  induction hy with
  | base => exact .inl (base_below hx hg)
  | @step z hz ih =>
    rcases ih with hzx | hxz
    · rcases cx z hz hzx with e | h
      · subst z
        exact .inr (.refl _)
      · exact .inl h
    · exact .inr (hxz.trans (hg _))
  | limit s _ _ _ ih =>
    by_cases h : ∀ z, s z → Below z x
    · exact .inl (join_below h)
    · apply Or.inr
      apply Classical.byContradiction
      intro he
      apply h
      intro z hz
      exact (ih z hz).resolve_right fun h' => he (h'.trans (member_below hz))

theorem all_cuts {x} (hg : ∀ z, Below z (f z)) (hx : Built b f x) : Cut b f x := by
  induction hx with
  | base =>
    intro y hy hyb
    exact .inl (hyb.antisymm (base_below hy hg))
  | @step z hz ih =>
    intro y hy hyfz
    rcases gap hg hz ih hy with hyz | hfzy
    · apply Or.inr
      rcases ih y hy hyz with e | he
      · subst y
        exact .refl _
      · exact he.trans (hg z)
    · exact .inl (hyfz.antisymm hfzy)
  | limit s _ _ hb ih =>
    intro y hy hys
    by_cases h : ∀ z, s z → Below z y
    · exact .inl (hys.antisymm (join_below h))
    · apply Or.inr
      apply Classical.byContradiction
      intro he
      apply h
      intro z hz
      rcases gap hg (hb z hz) (ih z hz) hy with hyz | hfzy
      · rcases ih z hz y hy hyz with e | he'
        · subst y
          exact .refl _
        · exact False.elim (he (he'.trans (member_below hz)))
      · exact (hg z).trans hfzy

theorem built_chain (hg : ∀ z, Below z (f z)) : Chain (Built b f) := by
  intro x y hx hy
  exact (gap hg hx (all_cuts hg hx) hy).symm.imp_left fun h => (hg x).trans h

/-- An inflationary operation has a fixed point in the family it generates
from b, if one closes that family under nonempty chain unions. -/
theorem fixed (b : α → Prop) (f : (α → Prop) → α → Prop)
    (hg : ∀ z, Below z (f z)) : ∃ x, Built b f x ∧ Below (f x) x := by
  have hj : Built b f (join (Built b f)) :=
    .limit _ ⟨b, .base⟩ (built_chain hg) (fun _ h => h)
  exact ⟨_, hj, member_below (Built.step hj)⟩

end Increasing

open Increasing

variable {T : Form → Prop} {p : Form}

/-- Closing a branch uses only the occurrence of the required literals. -/
private theorem weaken {Γ Δ : List Lit} (d : Closed T p Γ)
    (h : ∀ x ∈ Γ, x ∈ Δ) : Closed T p Δ := by
  induction d generalizing Δ with
  | leaf r hf => exact .leaf r (fun l hl => h _ (hf l hl))
  | fork a _ _ ih jh =>
    apply Closed.fork a
    · apply ih
      intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (h x))
    · apply jh
      intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (h x))

private def OpenFamily (T : Form → Prop) (p : Form) (A : Lit → Prop) : Prop :=
  ∀ Γ : List Lit, (∀ x ∈ Γ, A x) → ¬ Closed T p Γ

private def Decides (A : Lit → Prop) : Prop :=
  ∀ a : Atom, A (a,true) ∨ A (a,false)

/-- A finite list in a union already occurs at some member of the chain. -/
private theorem cover (s : (Lit → Prop) → Prop) (hn : ∃ A, s A)
    (hc : Chain s) (Γ : List Lit) (h : ∀ x ∈ Γ, join s x) :
    ∃ A, s A ∧ ∀ x ∈ Γ, A x := by
  induction Γ with
  | nil =>
    obtain ⟨A,ha⟩ := hn
    exact ⟨A,ha,by simp⟩
  | cons a Γ ih =>
    obtain ⟨A,ha,hA⟩ := h a List.mem_cons_self
    obtain ⟨B,hb,hB⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases hc A B ha hb with ab | ba
    · refine ⟨B,hb,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact ab _ hA
      · exact hB x hh
    · refine ⟨A,ha,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact hA
      · exact ba _ (hB x hh)

private def adjoin (A : Lit → Prop) (a : Atom) (b : Bool) : Lit → Prop :=
  fun x => x = (a,b) ∨ A x

private theorem fails {A : Lit → Prop} {a : Atom} {b : Bool}
    (h : ¬ OpenFamily T p (adjoin A a b)) :
    ∃ Γ : List Lit, (∀ x ∈ Γ, A x) ∧ Closed T p ((a,b) :: Γ) := by
  classical
  obtain ⟨Δ,hd⟩ := Classical.not_forall.mp h
  have he : ∀ x ∈ Δ, adjoin A a b x := Classical.byContradiction fun hn =>
    hd fun hΔ => (hn hΔ).elim
  have d : Closed T p Δ := Classical.byContradiction fun hn => hd fun _ => hn
  refine ⟨Δ.filter (fun x => decide (A x)),?_,weaken d ?_⟩
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro x hx
    apply List.mem_cons.mpr
    exact (he x hx).imp_right fun ha => List.mem_filter.mpr ⟨hx,decide_eq_true ha⟩

private theorem can_decide {A : Lit → Prop} (h : OpenFamily T p A) (a : Atom) :
    ∃ b, OpenFamily T p (adjoin A a b) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨Γ,hg,cg⟩ := fails (fun k => hn ⟨true,k⟩)
  obtain ⟨Δ,hd,cd⟩ := fails (fun k => hn ⟨false,k⟩)
  apply h (Γ ++ Δ) (fun x hx => (List.mem_append.mp hx).elim (hg x) (hd x))
  apply Closed.fork a
  · apply weaken cg
    intro x hx
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right fun k =>
      List.mem_append.mpr (.inl k))
  · apply weaken cd
    intro x hx
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right fun k =>
      List.mem_append.mpr (.inr k))

private theorem step (T : Form → Prop) (p : Form) (A : Lit → Prop) :
    ∃ B, Below A B ∧ (OpenFamily T p A → OpenFamily T p B ∧ (Below B A → Decides A)) := by
  by_cases h : OpenFamily T p A
  · by_cases hd : Decides A
    · exact ⟨A,.refl _,fun _ => ⟨h,fun _ => hd⟩⟩
    obtain ⟨a,ha⟩ := Classical.not_forall.mp hd
    obtain ⟨b,hb⟩ := can_decide h a
    refine ⟨adjoin A a b,fun _ k => .inr k,fun _ => ⟨hb,?_⟩⟩
    intro hback
    have he := hback (a,b) (.inl rfl)
    cases b
    · exact (ha (.inr he)).elim
    · exact (ha (.inl he)).elim
  · exact ⟨A,.refl _,fun k => (h k).elim⟩

theorem assignment (h : ¬ Proves T p) :
    ∃ b : Atom → Prop, ∀ c, Rule T p c → ok b c := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (step T p)
  let root : Lit → Prop := fun _ => False
  have preserve : ∀ A, Built root f A → OpenFamily T p A := by
    intro A built
    induction built with
    | base =>
      intro Γ hg
      cases Γ with
      | nil => exact h
      | cons x Γ => exact (hg x List.mem_cons_self).elim
    | @step A _ ih => exact ((hf A).2 ih).1
    | limit s hn hc _ ih =>
      intro Γ hg
      obtain ⟨B,hb,hΓ⟩ := cover s hn hc Γ hg
      exact ih B hb Γ hΓ
  obtain ⟨A,built,hfix⟩ := fixed root f (fun x => (hf x).1)
  have ho := preserve A built
  have hd := ((hf A).2 ho).2 hfix
  let b := fun a => A (a,true)
  refine ⟨b,fun c hc => ?_⟩
  apply Classical.byContradiction
  intro hn
  apply ho (c.map flip) _ (.leaf hc (fun l hl => List.mem_map.mpr ⟨l,hl,rfl⟩))
  intro u hu
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  have hfalse : ¬ yes b l := fun hy => hn ((ok_iff _ _).mpr ⟨l,hl,hy⟩)
  rcases l with ⟨a,_|_⟩
  · exact Classical.byContradiction hfalse
  · exact (hd a).resolve_left hfalse

end ZF.Henkin

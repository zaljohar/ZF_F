import ZFF.UniversalGraph

/-!
Explicit size bounds for the finite-neighbour graph.

Every vertex has a finite code in the disjoint sum of the palette and
the natural numbers, without any bound on its time of birth.
-/
namespace ZFF.Universal
universe u

namespace Encoder

abbrev Code (C : Type u) := List (Nat ⊕ C)

variable {C A : Type u}

def cons (x y : Code C) : Code C := .inl x.length :: (x ++ y)

theorem cons_inj {x y z w : Code C} (e : cons x y = cons z w) :
    x = z ∧ y = w :=
  List.append_inj (List.cons.inj e).2 (Sum.inl.inj (List.cons.inj e).1)

def many (f : A → Code C) : List A → Code C
  | [] => []
  | x::xs => cons (f x) (many f xs)

theorem many_inj (f : A → Code C) (hf : Function.Injective f) :
    Function.Injective (many f) := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact fun _ => rfl
    | cons y ys => simp [many,cons]
  | cons x xs ih =>
    cases ys with
    | nil => simp [many,cons]
    | cons y ys =>
      intro eq
      obtain ⟨e,h⟩ := cons_inj eq
      rw [hf e,ih h]

def tag (f : A → Code C) : Nat ⊕ A → Code C
  | .inl n => [.inl (n+1)]
  | .inr x => .inl 0 :: f x

theorem tag_inj (f : A → Code C) (hf : Function.Injective f) :
    Function.Injective (tag f) := by
  rintro (n|x) (m|y) <;> simp [tag,hf.eq_iff]

def entry (f : A → Code C) (x : Entry C A) : Code C :=
  .inr x.shade :: cons (tag f x.label) (many f x.accepts)

theorem entry_inj (f : A → Code C) (hf : Function.Injective f) :
    Function.Injective (entry f) := by
  rintro ⟨c,i,s⟩ ⟨d,j,t⟩ e
  have h : c = d := Sum.inr.inj (List.cons.inj e).1
  obtain ⟨u,v⟩ := cons_inj (List.cons.inj e).2
  obtain rfl := tag_inj f hf u
  obtain rfl := many_inj f hf v
  rw [h]

def page (C : Type u) : (n : Nat) → Page C n → Code C
  | 0, x => nomatch x
  | n+1, .inl a => .inl 0 :: page C n a
  | n+1, .inr b => .inl 1 :: entry (page C n) b

theorem page_inj (C : Type u) (n : Nat) : Function.Injective (page C n) := by
  induction n with
  | zero => intro i; cases i
  | succ n ih =>
    have hj := entry_inj (page C n) ih
    rintro (x|x) (y|y) <;> simp [page,ih.eq_iff,hj.eq_iff] <;> rintro rfl <;> rfl

end Encoder

variable {C : Type u}

/-- Any palette admits a coding of the full graph by finite words. -/
def vertexWord (x : W C) : List (Nat ⊕ C) :=
  .inl x.time :: Encoder.entry (Encoder.page C x.time) x.data

theorem vertexWord_inj : Function.Injective (vertexWord (C := C)) := by
  rintro ⟨n,d⟩ ⟨k,e⟩ h
  have t : n = k := Sum.inl.inj (List.cons.inj h).1
  subst k
  obtain rfl := Encoder.entry_inj _ (Encoder.page_inj C n) (List.cons.inj h).2
  rfl

/-- All colours occur already at the first birth stage. -/
def initial (c : C) : W C := ⟨0,⟨c,.inl 0,[]⟩⟩

theorem initial_inj : Function.Injective (initial (C := C)) :=
  fun _ _ h => congrArg color h

end ZFF.Universal

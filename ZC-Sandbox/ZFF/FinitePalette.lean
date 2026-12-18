import Std

/-!
# A bounded supply of labels

A tower is a finite table of index sets.  For a depth chosen later,
the construction uses only the levels in that table.  There is no
assumption here of a single index set containing every finite power.
-/

namespace ZFF.Capped

private def couple : Nat → Nat → Nat
  | 0, y => 2*y
  | x+1, y => 2 * couple x y + 1

private theorem couple_inj {x y z t : Nat}
    (e : couple x y = couple z t) : x = z ∧ y = t := by
  induction x generalizing z with
  | zero => cases z <;> simp only [couple] at e <;> omega
  | succ x ih =>
    cases z with
    | zero => simp only [couple] at e; omega
    | succ z =>
      simp only [couple] at e
      have k := ih (z := z) (by omega)
      omega

structure Coding (X : Type) where
  mark : Nat → X
  distinct : Function.Injective mark
  pair : X → X → X
  faithful : ∀ {x y z t}, pair x y = pair z t → x = z ∧ y = t

namespace Coding
variable {X : Type} (c : Coding X)

private def split (p q : X → Prop) (z : X) : Prop :=
  (∃ x, z = c.pair (c.mark 0) x ∧ p x) ∨
  (∃ x, z = c.pair (c.mark 1) x ∧ q x)

private theorem left (p q : X → Prop) (x : X) :
    c.split p q (c.pair (c.mark 0) x) ↔ p x := by
  constructor
  · rintro (⟨y,h,k⟩|⟨y,h,k⟩)
    · exact (c.faithful h).2.symm ▸ k
    · exact False.elim (Nat.zero_ne_one (c.distinct (c.faithful h).1))
  · exact fun h => .inl ⟨x,rfl,h⟩

private theorem right (p q : X → Prop) (x : X) :
    c.split p q (c.pair (c.mark 1) x) ↔ q x := by
  constructor
  · rintro (⟨y,h,k⟩|⟨y,h,k⟩)
    · exact False.elim (Nat.zero_ne_one (c.distinct (c.faithful h).1).symm)
    · exact (c.faithful h).2.symm ▸ k
  · exact fun h => .inr ⟨x,rfl,h⟩

def power : Coding (X → Prop) where
  mark n x := x = c.mark n
  distinct := by
    intro i j e
    apply c.distinct
    exact Eq.mp (congrFun e (c.mark i)) rfl
  pair := c.split
  faithful := by
    intro p q r s e
    constructor
    · funext x
      apply propext
      rw [← c.left p q x, e, c.left]
    · funext x
      apply propext
      rw [← c.right p q x, e, c.right]
end Coding


/-- The abstract input needed at one horizon. The final field lets a
subset of an earlier level be encoded by one later label. -/
class Tower where
  top : Nat
  data : Fin (top+1) → Type
  codes : ∀ i, Coding (data i)
  push : ∀ i j, i < j →
    ∃ f : (data i → Prop) → data j, Function.Injective f

private theorem powerMap {A B : Type} {f : A → B} (hf : Function.Injective f) :
    ∃ g : (A → Prop) → (B → Prop), Function.Injective g := by
  let g (p : A → Prop) (y : B) := ∃ x, f x = y ∧ p x
  have test (p : A → Prop) (x : A) : g p (f x) ↔ p x := by
    constructor
    · rintro ⟨y,e,h⟩
      exact hf e ▸ h
    · exact fun h => ⟨x,rfl,h⟩
  refine ⟨g,?_⟩
  intro p q e
  funext x
  apply propext
  rw [← test p x,e,test]

private def baseCode : Coding Nat := ⟨id, fun _ _ e => e, couple, couple_inj⟩

/-- An individual finite power-set iterate. This inductive predicate
does not require assembling the iterates into an infinite sequence. -/
inductive FinitePower : Nat → Type → Prop
  | ground : FinitePower 0 Nat
  | step {i : Nat} {X : Type} : FinitePower i X → FinitePower (i+1) (X → Prop)

namespace Tower

/-- Prepend the ground level, and raise the finitely many previous
entries by one power. -/
private def raised (T : Tower) : Fin (T.top+2) → Type :=
  Fin.cases Nat (fun i => T.data i → Prop)

@[instance_reducible] private def step (T : Tower) : Tower where
  top := T.top+1
  data := T.raised
  codes := by
    intro i
    cases i using Fin.cases with
    | zero => exact baseCode
    | succ i => exact (T.codes i).power
  push := by
    intro i j h
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ h)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact powerMap (T.codes j).distinct
      | succ i =>
        obtain ⟨_,hf⟩ := T.push i j (Fin.succ_lt_succ_iff.mp h)
        exact powerMap hf

/-- Finite induction produces one table upon request, with every entry
an actual iterated power set of the natural numbers. -/
theorem exists_levels (n : Nat) :
    ∃ T : Tower, T.top = n ∧ ∀ i, FinitePower i.val (T.data i) := by
  induction n with
  | zero =>
    let T : Tower := ⟨0,fun _ => Nat,fun _ => baseCode,by intro i j h; omega⟩
    refine ⟨T,rfl,?_⟩
    intro i
    have hi : i.val < 1 := i.isLt
    have eq : i = 0 := Fin.ext (show i.val = 0 by omega)
    rw [eq]
    exact .ground
  | succ n ih =>
    obtain ⟨T,rfl,powers⟩ := ih
    refine ⟨T.step,rfl,?_⟩
    change ∀ i : Fin (T.top+2), FinitePower i.val (raised T i)
    intro i
    cases i using Fin.cases with
    | zero => exact .ground
    | succ j => exact .step (powers j)

theorem exists_top (n : Nat) : ∃ T : Tower, T.top = n := by
  obtain ⟨T,ht,_⟩ := exists_levels n
  exact ⟨T,ht⟩

end Tower

variable [T : Tower]

/-- For totalizing the triple colouring, indices above the horizon
reuse the last entry. None of the selected indices is above it. -/
def atIndex (i : Nat) : Fin (T.top+1) := ⟨min i T.top,by omega⟩

abbrev I (i : Nat) : Type := T.data (atIndex i)

private def coding (i : Nat) : Coding (I i) := T.codes (atIndex i)

variable {b : Nat}

def natCode : Nat → I b := (coding b).mark

theorem natCode_inj : Function.Injective (natCode (b := b)) :=
  (coding b).distinct

def join : I b → I b → I b := (coding b).pair

theorem join_inj {x y z w : I b} (e : join x y = join z w) : x = z ∧ y = w :=
  (coding b).faithful e

def word : List (I b) → I b
  | [] => join (natCode 0) (natCode 0)
  | x::xs => join (natCode 1) (join x (word xs))

theorem word_inj : Function.Injective (word (b := b)) := by
  intro xs ys e
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [word,word] at e
      exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj e).1))
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [word,word] at e
      exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj e).1).symm)
    | cons y ys =>
      rw [word,word] at e
      obtain ⟨rfl,eq⟩ := join_inj (join_inj e).2
      rw [ih eq]


private theorem pushed {a b : Nat} (h : a < b) (hb : b ≤ T.top) :
    ∃ f : (I a → Prop) → I b, Function.Injective f := by
  apply T.push (atIndex a) (atIndex b)
  change min a T.top < min b T.top
  omega

noncomputable def promoteSet {a b : Nat} (h : a < b) (hb : b ≤ T.top) :
    (I a → Prop) → I b := Classical.choose (pushed h hb)

theorem promoteSet_inj {a b : Nat} (h : a < b) (hb : b ≤ T.top) :
    Function.Injective (promoteSet h hb) := Classical.choose_spec (pushed h hb)

private theorem levelMap {a b : Nat} (h : a ≤ b) (hb : b ≤ T.top) :
    ∃ f : I a → I b, Function.Injective f := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact ⟨id,fun _ _ e => e⟩
  · refine ⟨fun x => promoteSet lt hb (fun y => x = y),?_⟩
    intro x y e
    exact Eq.mp (congrFun (promoteSet_inj lt hb e) x) rfl |>.symm

private noncomputable def transport (a b : Nat) : I a → I b :=
  if h : a ≤ b ∧ b ≤ T.top then
    Classical.choose (levelMap h.1 h.2)
  else fun _ => natCode 0

private theorem transport_inj {a b : Nat} (h : a ≤ b) (hb : b ≤ T.top) :
    Function.Injective (transport a b) := by
  unfold transport
  rw [dite_eq_left (And.intro h hb)]
  exact Classical.choose_spec (levelMap h hb)

/-- Only the first T.top+1 rays have tips. All positive heights on all
rays remain available. -/
inductive Color where
  | tip (i : Fin (T.top+1)) (t : I i.val)
  | high (i k : Nat)

def ray : Color → Nat
  | .tip i _ => i.val
  | .high i _ => i

def level : Color → Nat
  | .tip _ _ => 0
  | .high _ k => k+1

def allow (x y : Color) : Prop :=
  ray x = ray y ∧ (level x = level y + 1 ∨ level y = level x + 1)


/-- The visible colours may include every positive level, but their tips
are restricted to rays no greater than the indicated bound. -/
def Bound (b : Nat) (x : Color) : Prop := b < ray x → 0 < level x

private noncomputable def payload (b : Nat) : Color → I b
  | .tip i t => transport i b t
  | .high _ _ => natCode 0

noncomputable def colorCode (x : Color) : I b :=
  join (natCode (ray x)) (join (natCode (level x)) (payload b x))

theorem colorCode_inj (hb : b ≤ T.top) {x y : Color} (hx : Bound b x) (hy : Bound b y)
    (e : colorCode (b := b) x = colorCode y) : x = y := by
  have ri := natCode_inj (join_inj e).1
  have li := natCode_inj (join_inj (join_inj e).2).1
  have pi := (join_inj (join_inj e).2).2
  cases x <;> cases y <;> simp only [Bound,ray,level,payload] at hx hy ri li pi
  · rename_i i t j s
    have ij : i = j := Fin.ext ri
    subst j
    have h : i.val ≤ b := by omega
    rw [transport_inj h hb pi]
  · omega
  · omega
  · rw [ri,Nat.succ.inj li]


end ZFF.Capped

import ZFF.UniversalGraph
import ZFF.Palette

/-!
Explicit size bounds for the finite-neighbour graph.

Every vertex has a finite code in the disjoint sum of the palette and
the natural numbers, without any bound on its time of birth. On the
ray palette each such word is injectively coded back into one colour.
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

namespace ZFF.Ray

namespace FiniteWord

def index : Nat ⊕ Color → Nat
  | .inl _ => 0
  | .inr c => ray c

def cutoff : List (Nat ⊕ Color) → Nat
  | [] => 0
  | x::xs => max (index x) (cutoff xs)

theorem fits (xs : List (Nat ⊕ Color)) : ∀ x ∈ xs, index x ≤ cutoff xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rw [cutoff]
    rcases List.mem_cons.mp hy with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih _ h) (Nat.le_max_right _ _)

def letter (b : Nat) : Nat ⊕ Color → I b
  | .inl n => join (natCode 0) (natCode n)
  | .inr c => join (natCode 1) (colorCode c)

theorem letter_inj (b : Nat) {x y : Nat ⊕ Color}
    (hx : index x ≤ b) (hy : index y ≤ b) (eq : letter b x = letter b y) : x = y := by
  cases x with
  | inl n =>
    cases y with
    | inl m => exact congrArg Sum.inl (natCode_inj (join_inj eq).2)
    | inr d => exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj eq).1))
  | inr c =>
    cases y with
    | inl n => exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj eq).1).symm)
    | inr d =>
      have h : Bound b c := fun lt => False.elim ((Nat.not_lt.mpr hx) lt)
      have k : Bound b d := fun lt => False.elim ((Nat.not_lt.mpr hy) lt)
      exact congrArg Sum.inr (colorCode_inj h k (join_inj eq).2)

theorem map_inj (b : Nat) (xs ys : List (Nat ⊕ Color)) (hx : ∀ x ∈ xs, index x ≤ b)
    (hy : ∀ y ∈ ys, index y ≤ b)
    (h : xs.map (letter b) = ys.map (letter b)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨e,t⟩ := List.cons.inj h
      have z := letter_inj b (hx x (.head _)) (hy y (.head _)) e
      have r := ih ys (fun t ht => hx t (.tail _ ht)) (fun t ht => hy t (.tail _ ht)) t
      rw [z,r]

def pack (xs : List (Nat ⊕ Color)) : Color :=
  .tip (cutoff xs) (word (xs.map (letter (cutoff xs))))

theorem pack_inj : Function.Injective pack := by
  intro xs ys eq
  have hx := fits xs
  have hy := fits ys
  let packageTip (b : Nat) (ws : List (Nat ⊕ Color)) := Color.tip b (word (ws.map (letter b)))
  have compareTips (a b : Nat) (ha : ∀ x ∈ xs, index x ≤ a) (hb : ∀ y ∈ ys, index y ≤ b)
      (h : packageTip a xs = packageTip b ys) : xs = ys := by
    unfold packageTip at h
    have t := (Color.tip.inj h).1
    subst b
    exact map_inj a xs ys ha hb (word_inj (eq_of_heq (Color.tip.inj h).2))
  exact compareTips _ _ hx hy eq

end FiniteWord

/-- The vertex set embeds into the ray palette itself. -/
def vertexCode (x : Universal.W Color) : Color :=
  FiniteWord.pack (Universal.vertexWord x)

theorem vertexCode_inj : Function.Injective vertexCode :=
  FiniteWord.pack_inj.comp Universal.vertexWord_inj

end ZFF.Ray

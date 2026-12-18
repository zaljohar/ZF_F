import ZF.Logic

/-!
A ground Henkin refutation calculus for the first-order language of ZF.Logic.

All objects in a proof are finite. A Henkin name for the witness to a quantified
formula has a finite vector of ground arguments. The vector is read as a
substitution for the first variables, leaving fresh parameter symbols for the
remaining variables. A leaf exhibits an instance of a clause all of whose
literals have been falsified on its branch. A fork splits on an atom.
-/

namespace ZF.Henkin

inductive Ground where
  | free (i : Nat)
  | zero
  | pair (x y : Ground)
  | witness (i : Nat) (p : Form) (n : Nat) (xs : Fin n → Ground)

abbrev Args := (n : Nat) × (Fin n → Ground)

def start : Args := ⟨0, Fin.elim0⟩

def read (v : Args) (i : Nat) : Ground :=
  if h : i < v.1 then v.2 ⟨i,h⟩ else .free i

def put (v : Args) (i : Nat) (x : Ground) : Args :=
  ⟨max v.1 (i+1), fun j => Function.update (read v) i x j.val⟩

theorem read_put (v : Args) (i : Nat) (x : Ground) :
    read (put v i x) = Function.update (read v) i x := by
  funext j
  by_cases h : j < max v.1 (i+1)
  · simp [read, put, h]
  · have h₁ : ¬ j < v.1 := by omega
    have h₂ : j ≠ i := by omega
    rw [Function.update_of_ne h₂]
    simp [put, read, h, h₁]

def inst (v : Args) : Term → Ground
  | .var i => read v i
  | .zero => .zero
  | .pair a b => .pair (inst v a) (inst v b)

inductive Atom where
  | eq (x y : Ground)
  | mem (x y : Ground)
  | val (p : Form) (v : Args)

abbrev Lit := Atom × Bool
abbrev Clause := List Lit

/-- Congruence, evaluation clauses and ground instances of the hypotheses
together with a single denial of the goal using arbitrary free parameters. -/
inductive Rule (T : Form → Prop) (goal : Form) : Clause → Prop where
  | refl (x) : Rule T goal [(.eq x x,true)]
  | symm (x y) : Rule T goal [(.eq x y,false), (.eq y x,true)]
  | trans (x y z) : Rule T goal [(.eq x y,false), (.eq y z,false), (.eq x z,true)]
  | pair (x y u v) : Rule T goal [(.eq x u,false), (.eq y v,false),
      (.eq (.pair x y) (.pair u v),true)]
  | mem (x y u v) : Rule T goal [(.eq x u,false), (.eq y v,false),
      (.mem x y,false), (.mem u v,true)]
  | bot (v) : Rule T goal [(.val .bot v,false)]
  | eqL (x y v) : Rule T goal [(.val (.eq x y) v,false), (.eq (inst v x) (inst v y),true)]
  | eqR (x y v) : Rule T goal [(.val (.eq x y) v,true), (.eq (inst v x) (inst v y),false)]
  | memL (x y v) : Rule T goal [(.val (.mem x y) v,false), (.mem (inst v x) (inst v y),true)]
  | memR (x y v) : Rule T goal [(.val (.mem x y) v,true), (.mem (inst v x) (inst v y),false)]
  | impL (p q v) : Rule T goal [(.val (.imp p q) v,false), (.val p v,false), (.val q v,true)]
  | impR1 (p q v) : Rule T goal [(.val (.imp p q) v,true), (.val p v,true)]
  | impR2 (p q v) : Rule T goal [(.val (.imp p q) v,true), (.val q v,false)]
  | exL (i p v) : Rule T goal [(.val (.ex i p) v,false),
      (.val p (put v i (.witness i p v.1 v.2)),true)]
  | exR (i p v x) : Rule T goal [(.val (.ex i p) v,true), (.val p (put v i x),false)]
  | premise (p v) : T p → Rule T goal [(.val p v,true)]
  | deny : Rule T goal [(.val goal start,false)]

def flip (l : Lit) : Lit := (l.1, !l.2)

inductive Closed (T : Form → Prop) (goal : Form) : List Lit → Prop where
  | leaf {Γ C} : Rule T goal C → (∀ l ∈ C, flip l ∈ Γ) → Closed T goal Γ
  | fork {Γ} (a : Atom) : Closed T goal ((a,true) :: Γ) →
      Closed T goal ((a,false) :: Γ) → Closed T goal Γ

def yes (b : Atom → Prop) (l : Lit) : Prop :=
  if l.2 then b l.1 else ¬ b l.1

def ok (b : Atom → Prop) : Clause → Prop
  | [] => False
  | l :: c => yes b l ∨ ok b c

theorem ok_iff (b : Atom → Prop) (c : Clause) :
    ok b c ↔ ∃ l ∈ c, yes b l := by
  induction c with
  | nil => simp [ok]
  | cons l c ih => simp [ok, ih]

theorem yes_flip (b : Atom → Prop) (l : Lit) : yes b (flip l) ↔ ¬ yes b l := by
  rcases l with ⟨a,_|_⟩ <;> simp [yes,flip]

end ZF.Henkin

/-- Syntactic derivability by a finite tree of ground splits and clause checks. -/
def ZF.Proves (T : ZF.Form → Prop) (p : ZF.Form) : Prop :=
  ZF.Henkin.Closed T p []

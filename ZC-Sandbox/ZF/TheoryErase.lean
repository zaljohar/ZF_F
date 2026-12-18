import ZF.Theory
import ZF.Proof
import ZF.QuoteClosed

/-!
# Elimination of the additional term symbols

Every occurrence of an empty set or ordered pair term in an atom can be
replaced by its finite definition using just variables, equality and
membership. The construction preserves the scope of the formula.
-/
namespace ZF
open SetAx Henkin Function

def Bare : Term → Prop
  | .var _ => True
  | _ => False

def PureForm : Form → Prop
  | .bot => True
  | .eq a b | .mem a b => Bare a ∧ Bare b
  | .imp p q => PureForm p ∧ PureForm q
  | .ex _ p => PureForm p

namespace Erase

variable {M : Type} {s t : Str M} {v : Nat → M}

theorem bare_eval {a : Term} (h : Bare a) : a.eval s v = a.eval t v := by
  cases a <;> first | rfl | exact h.elim

theorem pure_eval (hm : s.mem = t.mem) {p : Form} (hp : PureForm p) :
    p.eval s v ↔ p.eval t v := by
  induction p generalizing v with
  | bot => rfl
  | eq a b | mem a b =>
    simp only [Form.eval,hm,bare_eval (s:=s) (t:=t) hp.1,bare_eval (s:=s) (t:=t) hp.2]
  | imp _ _ ih jh => exact imp_congr (ih hp.1) (jh hp.2)
  | ex _ _ ih => exact exists_congr fun _ => ih hp

def graph (i : Nat) : Term → Form
  | .var j => e i j
  | .zero => allV (i+1) (neg (m (i+1) i))
  | .pair a b => .ex (i+1) (.ex (i+2)
      (both (graph (i+1) a) (both (graph (i+2) b) (kpF i (i+1) (i+2) (i+3) (i+4)))))

def atom (r : Nat → Nat → Form) (a b : Term) : Form :=
  let i := max (termBound a) (termBound b)
  .ex i (.ex (i+1) (both (graph i a) (both (graph (i+1) b) (r i (i+1)))))

theorem graph_pure (i : Nat) (a : Term) : PureForm (graph i a) := by
  induction a generalizing i with
  | var | zero => simp [graph,e,m,neg,allV,PureForm,Bare]
  | pair _ _ ih jh =>
    simp [graph,kpF,upairF,e,m,both,neg,allV,either,bic,PureForm,Bare,ih,jh]

theorem atom_pure (r : Nat → Nat → Form) (hr : ∀ i j, PureForm (r i j)) (a b : Term) :
    PureForm (atom r a b) := by
  simp [atom,both,neg,PureForm,graph_pure,hr]

theorem termScoped_mono {a : Term} {u w : Nat → Prop} (ha : a.scoped u)
    (hu : ∀ i, u i → w i) : a.scoped w := by
  induction a with
  | zero => trivial
  | var i => exact hu i ha
  | pair _ _ ih jh => exact ⟨ih ha.1,jh ha.2⟩

theorem graph_scoped {i : Nat} {a : Term} {u : Nat → Prop} (hi : u i) (ha : a.scoped u) :
    (graph i a).scoped u := by
  induction a generalizing i u with
  | var j => exact ⟨hi,ha⟩
  | zero =>
    simp [graph,allV,neg,m,Form.scoped,Term.scoped,hi]
  | pair a b ih jh =>
    let w := fun k => k = i+2 ∨ k = i+1 ∨ u k
    have hu : ∀ j, u j → w j := fun _ h => .inr (.inr h)
    have h1 := ih (i:=i+1) (u:=w) (.inr (.inl rfl)) (termScoped_mono ha.1 hu)
    have h2 := jh (i:=i+2) (u:=w) (.inl rfl) (termScoped_mono ha.2 hu)
    simp only [graph,both,neg,Form.scoped]
    refine ⟨⟨h1,⟨⟨⟨h2,⟨?_,trivial⟩⟩,trivial⟩,trivial⟩⟩,trivial⟩
    simp [kpF,upairF,e,m,both,neg,bic,either,allV,Form.scoped,Term.scoped,hi]

theorem atom_scoped {u : Nat → Prop} (r : Nat → Nat → Form)
    (hr : ∀ (w : Nat → Prop) i j, w i → w j → (r i j).scoped w)
    {a b : Term} (ha : a.scoped u) (hb : b.scoped u) : (atom r a b).scoped u := by
  let i := max (termBound a) (termBound b)
  let w := fun j => j = i+1 ∨ j = i ∨ u j
  have hu : ∀ j, u j → w j := fun _ h => .inr (.inr h)
  have hi : w i := .inr (.inl rfl)
  have hj : w (i+1) := .inl rfl
  have h1 := graph_scoped hi (termScoped_mono ha hu)
  have h2 := graph_scoped hj (termScoped_mono hb hu)
  exact ⟨⟨h1,⟨⟨⟨h2,⟨hr w i (i+1) hi hj,trivial⟩⟩,trivial⟩,trivial⟩⟩,trivial⟩

structure Defined (s : Str M) : Prop where
  zero : ∀ x, x = s.zero ↔ ∀ z, ¬ s.mem z x
  pair : ∀ x a b, x = s.pair a b ↔ Kuratowski s x a b

theorem kp_eval (i : Nat) :
    (kpF i (i+1) (i+2) (i+3) (i+4)).eval s v ↔
      Kuratowski s (v i) (v (i+1)) (v (i+2)) := by
  simp [kpF,upairF,Kuratowski,Unordered,e,m,evAll,evBic,evEither,Form.eval,Term.eval]

theorem two_updates {a : Term} {i j : Nat}
    (hi : termBound a ≤ i) (hj : termBound a ≤ j) (x y : M) :
    a.eval s (update (update v i x) j y) = a.eval s v := by
  apply term_agree
  intro k hk
  rw [update_of_ne (show k ≠ j by omega),update_of_ne (show k ≠ i by omega)]

theorem graph_eval (h : Defined s) {a : Term} {i : Nat} (hi : termBound a ≤ i) :
    (graph i a).eval s v ↔ v i = a.eval s v := by
  induction a generalizing i v with
  | var j => rfl
  | zero => simp [graph,evAll,evNeg,m,Form.eval,Term.eval,h.zero]
  | pair a b ih jh =>
    have ha : termBound a ≤ i := Nat.le_trans (Nat.le_max_left _ _) hi
    have hb : termBound b ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
    have ha1 : termBound a ≤ i+1 := by omega
    have hb2 : termBound b ≤ i+2 := by omega
    have ea : ∀ (x y : M), a.eval s (update (update v (i+1) x) (i+2) y) = a.eval s v :=
      two_updates ha1 (by omega)
    have eb : ∀ (x y : M), b.eval s (update (update v (i+1) x) (i+2) y) = b.eval s v :=
      two_updates (by omega) hb2
    simp [graph,Form.eval,evBoth,kp_eval,ih ha1,jh hb2,ea,eb,Term.eval,← h.pair]

theorem atom_eval (h : Defined s) (r : Nat → Nat → Form) (R : M → M → Prop)
    (hr : ∀ (w : Nat → M) i j, (r i j).eval s w ↔ R (w i) (w j)) (a b : Term) :
    (atom r a b).eval s v ↔ R (a.eval s v) (b.eval s v) := by
  let i := max (termBound a) (termBound b)
  have ha : termBound a ≤ i := Nat.le_max_left _ _
  have hb : termBound b ≤ i := Nat.le_max_right _ _
  have hb1 : termBound b ≤ i+1 := by omega
  have ea : ∀ (x y : M), a.eval s (update (update v i x) (i+1) y) = a.eval s v :=
    two_updates ha (by omega)
  have eb : ∀ (x y : M), b.eval s (update (update v i x) (i+1) y) = b.eval s v :=
    two_updates hb hb1
  change (Form.ex i (.ex (i+1) (both (graph i a) (both (graph (i+1) b) (r i (i+1)))))).eval s v ↔ _
  simp [Form.eval,evBoth,graph_eval h ha,graph_eval h hb1,hr,ea,eb]

end Erase

open Erase

def purify : Form → Form
  | .bot => .bot
  | .eq a b => atom e a b
  | .mem a b => atom m a b
  | .imp p q => .imp (purify p) (purify q)
  | .ex i p => .ex i (purify p)

theorem purify_pure (p : Form) : PureForm (purify p) := by
  induction p with
  | bot => trivial
  | eq a b | mem a b => apply atom_pure _ _ a b; intro i j; exact ⟨trivial,trivial⟩
  | imp _ _ ih jh => exact ⟨ih,jh⟩
  | ex _ _ ih => exact ih

theorem purify_scoped {p : Form} {u : Nat → Prop} (hp : p.scoped u) : (purify p).scoped u := by
  induction p generalizing u with
  | bot => trivial
  | eq a b => exact atom_scoped e (fun _ _ _ hi hj => ⟨hi,hj⟩) hp.1 hp.2
  | mem a b => exact atom_scoped m (fun _ _ _ hi hj => ⟨hi,hj⟩) hp.1 hp.2
  | imp _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩
  | ex _ _ ih => exact ih hp

theorem purify_closed {p : Form} (hp : p.Closed) : (purify p).Closed := purify_scoped hp

theorem eval_purify {M : Type} {s : Str M} (h : Defined s) (v : Nat → M) (p : Form) :
    (purify p).eval s v ↔ p.eval s v := by
  induction p generalizing v with
  | bot => rfl
  | eq a b => exact atom_eval h e Eq (fun _ _ _ => Iff.rfl) _ _
  | mem a b => exact atom_eval h m s.mem (fun _ _ _ => Iff.rfl) _ _
  | imp _ _ ih jh => exact imp_congr (ih v) (jh v)
  | ex _ _ ih => exact exists_congr fun x => ih (update v _ x)

theorem Models.defined {M : Type} {s : Str M} (h : Models s) : Defined s :=
  ⟨fun _ => ⟨fun he => he.symm ▸ h.empty,fun he => h.ext fun z =>
      ⟨fun hz => (he z hz).elim,fun hz => (h.empty z hz).elim⟩⟩,h.pairK⟩

end ZF

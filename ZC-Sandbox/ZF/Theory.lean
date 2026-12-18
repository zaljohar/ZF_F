import ZF.Logic

/-!
# First-order ZC

The language is equality and membership, expanded by the empty set and
the Kuratowski ordered pair. See `TheoryPure.lean` for elimination of the
two extra term constructors. Every scheme instance has *finite formula*
data. Satisfaction of a theory takes the universal closure of each formula,
so the schemes allow any finite number of free parameters.
-/

namespace ZF
namespace SetAx
open Function
variable {M : Type} {s : Str M} {v : Nat → M}

def neg (p : Form) := p.imp .bot
def both (p q : Form) := neg (p.imp (neg q))
def either (p q : Form) := (neg p).imp q
def bic (p q : Form) := both (p.imp q) (q.imp p)
def allV (i : Nat) (p : Form) := neg (.ex i (neg p))

theorem evNeg (p : Form) : (neg p).eval s v ↔ ¬ p.eval s v := Iff.rfl
theorem evBoth (p q : Form) : (both p q).eval s v ↔ p.eval s v ∧ q.eval s v := by
  change (¬ (p.eval s v → ¬ q.eval s v)) ↔ _
  simp
theorem evEither (p q : Form) : (either p q).eval s v ↔ p.eval s v ∨ q.eval s v := by
  change (¬ p.eval s v → q.eval s v) ↔ _
  simp [imp_iff_not_or]
theorem evBic (p q : Form) : (bic p q).eval s v ↔ (p.eval s v ↔ q.eval s v) := by
  rw [bic, evBoth]
  exact iff_iff_implies_and_implies.symm
theorem evAll (i : Nat) (p : Form) :
    (allV i p).eval s v ↔ ∀ x, p.eval s (update v i x) := by
  change (¬ ∃ x, ¬ p.eval s (update v i x)) ↔ _
  simp

/-- Uniformly move every name, including binding occurrences, above a
fixed initial segment. -/
def shiftT (n : Nat) : Term → Term
  | .var i => .var (i+n)
  | .zero => .zero
  | .pair a b => .pair (shiftT n a) (shiftT n b)

def shift (n : Nat) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (shiftT n a) (shiftT n b)
  | .mem a b => .mem (shiftT n a) (shiftT n b)
  | .imp p q => .imp (shift n p) (shift n q)
  | .ex i p => .ex (i+n) (shift n p)

def dropV (n : Nat) (v : Nat → M) : Nat → M := fun i => v (i+n)

theorem drop_update (n i : Nat) (x : M) :
    dropV n (update v (i+n) x) = update (dropV n v) i x := by
  funext j
  simp [dropV, Function.update_apply]

theorem drop_fresh {n i : Nat} (hi : i < n) (x : M) :
    dropV n (update v i x) = dropV n v := by
  funext j
  have hn : j+n ≠ i := by omega
  exact Function.update_of_ne hn _ _

theorem evShiftT (n : Nat) (a : Term) : (shiftT n a).eval s v = a.eval s (dropV n v) := by
  induction a with
  | var | zero => rfl
  | pair _ _ ih jh => simp only [shiftT, Term.eval, ih, jh]

theorem evShift (n : Nat) (p : Form) : (shift n p).eval s v ↔ p.eval s (dropV n v) := by
  induction p generalizing v with
  | bot => rfl
  | eq | mem => simp only [shift, Form.eval, evShiftT]
  | imp _ _ ih jh => exact imp_congr ih jh
  | ex _ _ ih =>
    simp only [shift, Form.eval]
    apply exists_congr
    intro x
    rw [ih,drop_update]

/-- Every valuation of the old parameters can be supplied to a lifted
formula without placing any restrictions on the fresh names. -/
def padV (v : Nat → M) (n : Nat) : Nat → M := fun i => v (i-n)
theorem drop_pad (n : Nat) : dropV n (padV v n) = v := by
  funext i
  simp [dropV,padV]

def m (i j : Nat) := Form.mem (.var i) (.var j)
def e (i j : Nat) := Form.eq (.var i) (.var j)

def extensionality := allV 0 (allV 1 ((allV 2 (bic (m 2 0) (m 2 1))).imp (e 0 1)))
def emptySet := Form.ex 0 (allV 1 (neg (m 1 0)))
def upairF (p a b t : Nat) := allV t (bic (m t p) (either (e t a) (e t b)))
def pairing := allV 0 (allV 1 (.ex 2 (upairF 2 0 1 3)))
def unionAx := allV 0 (.ex 1 (allV 2 (bic (m 2 1) (.ex 3 (both (m 3 0) (m 2 3))))))
def power := allV 0 (.ex 1 (allV 2 (bic (m 2 1) (allV 3 ((m 3 2).imp (m 3 0))))))
def infinityAx := Form.ex 0 (both
  (.ex 1 (both (m 1 0) (allV 2 (neg (m 2 1)))))
  (allV 1 ((m 1 0).imp (.ex 2 (both (m 2 0)
    (allV 3 (bic (m 3 2) (either (m 3 1) (e 3 1)))))))))
def foundation := allV 0 ((Form.ex 1 (m 1 0)).imp
  (.ex 1 (both (m 1 0) (allV 2 ((m 2 1).imp (neg (m 2 0)))))))
def kpF (p a b t u : Nat) := allV t
  (bic (m t p) (either (upairF t a a u) (upairF t a b u)))

/-- Select one element from every nonempty member of A, by a graph F. -/
def choice := allV 0 (.ex 1 (allV 2 ((m 2 0).imp ((Form.ex 3 (m 3 2)).imp
  (.ex 3 (both (m 3 2) (allV 4
    (bic (.ex 5 (both (m 5 1) (kpF 5 2 4 6 7))) (e 4 3)))))))))

/-- Reserve slots 0 and 1 for the domain and output. -/
def sep (q : Form) := allV 0 (.ex 1 (allV 2 (bic (m 2 1) (both (m 2 0) (shift 2 q)))))

def zeroDef := allV 0 (neg (.mem (.var 0) .zero))
def pairDef := allV 0 (allV 1 (allV 2
  (bic (.eq (.var 0) (.pair (.var 1) (.var 2))) (kpF 0 1 2 3 4))))

inductive Base : Form → Prop where
  | ext : Base extensionality
  | empty : Base emptySet
  | pair : Base pairing
  | union : Base unionAx
  | power : Base power
  | inf : Base infinityAx
  | foundation : Base foundation
  | choice : Base choice

def Unordered (s : Str M) (u a b : M) := ∀ x, s.mem x u ↔ x = a ∨ x = b

def Kuratowski (s : Str M) (p a b : M) :=
  ∀ x, s.mem x p ↔ Unordered s x a a ∨ Unordered s x a b

theorem evSep (q : Form) : (sep q).eval s v ↔
    ∀ A, ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ q.eval s (update (dropV 2 v) 0 x) := by
  simp only [sep,evAll,Form.eval,evBic,evBoth,evShift,m,Term.eval]
  apply forall_congr'
  intro a
  apply exists_congr
  intro b
  apply forall_congr'
  intro x
  rw [show dropV 2 (update (update (update v 0 a) 1 b) 2 x) =
      update (dropV 2 v) 0 x from by
      rw [drop_update 2 0 x,drop_fresh (show 1 < 2 by decide),drop_fresh (show 0 < 2 by decide)]]
  simp

end SetAx
open SetAx Function

inductive ZC : Form → Prop where
  | base {q : Form} : Base q → ZC q
  | zeroDef : ZC SetAx.zeroDef
  | pairDef : ZC SetAx.pairDef
  | sep (q : Form) : ZC (SetAx.sep q)
def Models {M : Type} (s : Str M) : Prop := ∀ q, ZC q → ∀ v, q.eval s v

namespace Models
variable {M : Type} {s : Str M}

theorem ext (h : Models s) {a b : M} (ha : ∀ x, s.mem x a ↔ s.mem x b) : a = b := by
  have t := h _ (.base .ext) (fun _ => s.zero)
  simp [extensionality,evAll,evBic,e,m,Form.eval,Term.eval] at t
  exact t a b ha

theorem empty (h : Models s) (x : M) : ¬ s.mem x s.zero := by
  have t := h _ .zeroDef (fun _ => s.zero)
  simp [zeroDef,evAll,evNeg,Form.eval,Term.eval] at t
  exact t x

theorem pairing (h : Models s) (a b : M) : ∃ p, ∀ x, s.mem x p ↔ x = a ∨ x = b := by
  have t := h _ (.base .pair) (fun _ => s.zero)
  simp [SetAx.pairing,upairF,evAll,evBic,evEither,e,m,Form.eval,Term.eval] at t
  exact t a b

theorem pairK (h : Models s) (p a b : M) : p = s.pair a b ↔ Kuratowski s p a b := by
  have t := h _ .pairDef (fun _ => s.zero)
  simp [pairDef,kpF,upairF,evAll,evBic,evEither,e,m,Form.eval,Term.eval] at t
  simpa [Kuratowski,Unordered] using t p a b

theorem kap (h : Models s) (a b : M) : Kuratowski s (s.pair a b) a b :=
  (h.pairK _ _ _).mp rfl

theorem pair_ne_zero (h : Models s) (a b : M) : s.pair a b ≠ s.zero := by
  obtain ⟨u,hu⟩ := h.pairing a b
  have hm := (h.kap a b u).mpr (.inr hu)
  intro he
  rw [he] at hm
  exact h.empty _ hm

theorem pair_inj (h : Models s) {a b c d : M} :
    s.pair a b = s.pair c d ↔ a = c ∧ b = d := by
  refine ⟨fun he => ?_,fun ⟨e1,e2⟩ => e1 ▸ e2 ▸ rfl⟩
  obtain ⟨u,hu⟩ := h.pairing a a
  have hm := (h.kap a b u).mpr (.inl hu)
  rw [he] at hm
  have hc : s.mem c u := by
    rcases (h.kap c d u).mp hm with h'|h' <;> exact (h' c).mpr (.inl rfl)
  have hca : c = a := (hu c).mp hc |>.elim id id
  subst c
  have alt : ∀ i j, s.pair a i = s.pair a j → i = a ∨ i = j := by
    intro i j hi
    obtain ⟨r,hr⟩ := h.pairing a i
    have ht := (h.kap a i r).mpr (.inr hr)
    rw [hi] at ht
    have hk := (hr i).mpr (.inr rfl)
    rcases (h.kap a j r).mp ht with hj|hj
    · exact .inl (((hj i).mp hk).elim id id)
    · exact (hj i).mp hk
  refine ⟨rfl,?_⟩
  rcases alt b d he with hb | hb
  · rcases alt d b he.symm with hd | hd
    · exact hb.trans hd.symm
    · exact hd.symm
  · exact hb

theorem sep (h : Models s) (A : M) (q : Form) (v : Nat → M) :
    ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ q.eval s (update v 0 x) := by
  have t := (evSep q).mp (h _ (.sep q) (padV v 2))
  rw [drop_pad] at t
  exact t A

theorem union (h : Models s) (A : M) :
    ∃ U, ∀ x, s.mem x U ↔ ∃ y, s.mem y A ∧ s.mem x y := by
  have t := h _ (.base .union) (fun _ => s.zero)
  simp [unionAx,evAll,evBic,evBoth,m,Form.eval,Term.eval] at t
  exact t A

theorem power (h : Models s) (A : M) :
    ∃ P, ∀ x, s.mem x P ↔ ∀ y, s.mem y x → s.mem y A := by
  have t := h _ (.base .power) (fun _ => s.zero)
  simp [SetAx.power,evAll,evBic,m,Form.eval,Term.eval] at t
  exact t A

theorem infinity (h : Models s) :
    ∃ A, s.mem s.zero A ∧ ∀ x, s.mem x A → ∃ y, s.mem y A ∧
      ∀ z, s.mem z y ↔ s.mem z x ∨ z = x := by
  have t := h _ (.base .inf) (fun _ => s.zero)
  simp [infinityAx,evAll,evBic,evBoth,evEither,evNeg,e,m,Form.eval,Term.eval] at t
  obtain ⟨A,⟨e,he,h0⟩,hs⟩ := t
  have hz : e = s.zero := h.ext fun x =>
    ⟨fun h1 => (h0 x h1).elim, fun h1 => (h.empty x h1).elim⟩
  exact ⟨A,hz ▸ he,hs⟩

theorem foundation (h : Models s) (A : M) (ha : ∃ x, s.mem x A) :
    ∃ x, s.mem x A ∧ ∀ y, s.mem y x → ¬ s.mem y A := by
  have t := h _ (.base .foundation) (fun _ => s.zero)
  simp [SetAx.foundation,evAll,evBoth,evNeg,m,Form.eval,Term.eval] at t
  obtain ⟨x,hx⟩ := ha
  exact t A x hx

theorem choice (h : Models s) (A : M) :
    ∃ f, ∀ x, s.mem x A → (∃ z, s.mem z x) →
      ∃ y, s.mem y x ∧ ∀ z, s.mem (s.pair x z) f ↔ z = y := by
  have t := h _ (.base .choice) (fun _ => s.zero)
  simp [SetAx.choice,evAll,evBoth,evBic,evEither,m,e,kpF,upairF,Form.eval,Term.eval] at t
  obtain ⟨f,hf⟩ := t A
  refine ⟨f, fun x hx ⟨z,hz⟩ => ?_⟩
  obtain ⟨y,hy,hu⟩ := hf x hx z hz
  refine ⟨y,hy,fun b => ?_⟩
  have eq : (∃ p, s.mem p f ∧ Kuratowski s p x b) ↔ b = y := by
    simpa [Kuratowski,Unordered] using hu b
  simp only [← h.pairK] at eq
  simpa using eq

end Models
end ZF

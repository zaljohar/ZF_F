import ZF.PairCode

/-!
Eliminate a definable binary coding operation from the syntax represented
by ZF.Form. Slots 1 and 2 name H and G. Slot 0 is available for Separation.
All original names, bound and free, are advanced by three places.
-/
namespace ZF.Code.Compile
open SetAx Henkin Function

/-- The result of the coding operation is in slot i. -/
def pairF (i : Nat) : Form :=
  either (both (m (i+1) 1) (both (m (i+2) 1) (both (m i 1)
    (.mem (.pair (.var (i+1)) (.pair (.var (i+2)) (.var i))) (.var 2)))))
    (both (neg (both (m (i+1) 1) (m (i+2) 1)))
      (.eq (.var i) (.pair (.var 1) (.pair (.var (i+1)) (.var (i+2))))))

def graph (i : Nat) : Term → Form
  | .var j => e i (j+3)
  | .zero => .eq (.var i) .zero
  | .pair a b => .ex (i+1) (.ex (i+2)
      (both (graph (i+1) a) (both (graph (i+2) b) (pairF i))))

def atom (r : Nat → Nat → Form) (a b : Term) : Form :=
  let i := max (termBound a) (termBound b) + 3
  .ex i (.ex (i+1) (both (graph i a) (both (graph (i+1) b) (r i (i+1)))))

def translate : Form → Form
  | .bot => .bot
  | .eq a b => atom e a b
  | .mem a b => atom m a b
  | .imp p q => .imp (translate p) (translate q)
  | .ex i p => .ex (i+3) (translate p)

theorem graph_scoped {i : Nat} {a : Term} {u w : Nat → Prop} (hi : w i)
    (ha : a.scoped u) (hu : ∀ j, u j → w (j+3)) (h1 : w 1) (h2 : w 2) :
    (graph i a).scoped w := by
  induction a generalizing i w with
  | var j => exact ⟨hi,hu j ha⟩
  | zero => exact ⟨hi,trivial⟩
  | pair a b ih jh =>
    let z := fun k => k = i+2 ∨ k = i+1 ∨ w k
    have hz : ∀ j, u j → z (j+3) := fun j h => .inr (.inr (hu j h))
    have hz1 : z 1 := .inr (.inr h1)
    have hz2 : z 2 := .inr (.inr h2)
    have g1 := ih (i:=i+1) (w:=z) (.inr (.inl rfl)) ha.1 hz hz1 hz2
    have g2 := jh (i:=i+2) (w:=z) (.inl rfl) ha.2 hz hz1 hz2
    simp only [graph,both,neg,Form.scoped]
    refine ⟨⟨g1,⟨⟨⟨g2,⟨?_,trivial⟩⟩,trivial⟩,trivial⟩⟩,trivial⟩
    simp [pairF,m,both,neg,either,Form.scoped,Term.scoped,hi,h1,h2]

theorem atom_scoped {u w : Nat → Prop} (r : Nat → Nat → Form)
    (hr : ∀ (z : Nat → Prop) i j, z i → z j → (r i j).scoped z)
    {a b : Term} (ha : a.scoped u) (hb : b.scoped u) (hu : ∀ j, u j → w (j+3))
    (h1 : w 1) (h2 : w 2) : (atom r a b).scoped w := by
  let i := max (termBound a) (termBound b) + 3
  let z := fun j => j = i+1 ∨ j = i ∨ w j
  have hz : ∀ j, u j → z (j+3) := fun j h => .inr (.inr (hu j h))
  have hz1 : z 1 := .inr (.inr h1)
  have hz2 : z 2 := .inr (.inr h2)
  have hi : z i := .inr (.inl rfl)
  have hj : z (i+1) := .inl rfl
  have g1 := graph_scoped hi ha hz hz1 hz2
  have g2 := graph_scoped hj hb hz hz1 hz2
  exact ⟨⟨g1,⟨⟨⟨g2,⟨hr z i (i+1) hi hj,trivial⟩⟩,trivial⟩,trivial⟩⟩,trivial⟩

theorem translate_scoped {u w : Nat → Prop} {q : Form} (hq : q.scoped u)
    (hu : ∀ j, u j → w (j+3)) (h1 : w 1) (h2 : w 2) :
    (translate q).scoped w := by
  induction q generalizing u w with
  | bot => trivial
  | eq a b => exact atom_scoped e (fun _ _ _ hi hj => ⟨hi,hj⟩) hq.1 hq.2 hu h1 h2
  | mem a b => exact atom_scoped m (fun _ _ _ hi hj => ⟨hi,hj⟩) hq.1 hq.2 hu h1 h2
  | imp _ _ ih jh => exact ⟨ih hq.1 hu h1 h2,jh hq.2 hu h1 h2⟩
  | ex i _ ih =>
    refine ih (w := fun j => j = i+3 ∨ w j) (u := fun j => j = i ∨ u j) hq ?_
      (.inr h1) (.inr h2)
    rintro j (rfl|hj)
    · exact .inl rfl
    · exact .inr (hu j hj)

variable {M : Type} {s t : Str M} {H G : M} {v : Nat → M}
theorem pair_eval (i : Nat) :
    (pairF i).eval s v ↔ PairRule s (v 1) (v 2) (v (i+1)) (v (i+2)) (v i) := by
  simp only [pairF,evBoth,evEither,evNeg,m,Form.eval,Term.eval,PairRule,Enc]

theorem two_updates {a : Term} {i j : Nat}
    (hi : termBound a + 3 ≤ i) (hj : termBound a + 3 ≤ j) (x y : M) :
    a.eval t (dropV 3 (update (update v i x) j y)) = a.eval t (dropV 3 v) := by
  apply term_agree
  intro k hk
  unfold dropV
  rw [update_of_ne (show k+3 ≠ j by omega),update_of_ne (show k+3 ≠ i by omega)]

theorem graph_eval (it : Interprets s H G t) {a : Term} {i : Nat}
    (hi : termBound a + 3 ≤ i) (h1 : v 1 = H) (h2 : v 2 = G) :
    (graph i a).eval s v ↔ v i = a.eval t (dropV 3 v) := by
  induction a generalizing i v with
  | var j => rfl
  | zero => simp only [graph,Form.eval,Term.eval,it.2.1]
  | pair a b ih jh =>
    have ha : termBound a + 3 ≤ i := by simp only [termBound] at hi; omega
    have hb : termBound b + 3 ≤ i := by simp only [termBound] at hi; omega
    let u := fun x y => update (update v (i+1) x) (i+2) y
    have u1 : ∀ x y, u x y 1 = H := by
      intro x y; unfold u; rw [update_of_ne (show 1 ≠ i+2 by omega),update_of_ne (show 1 ≠ i+1 by omega),h1]
    have u2 : ∀ x y, u x y 2 = G := by
      intro x y; unfold u; rw [update_of_ne (show 2 ≠ i+2 by omega),update_of_ne (show 2 ≠ i+1 by omega),h2]
    have ga (x y : M) : (graph (i+1) a).eval s (u x y) ↔ x = a.eval t (dropV 3 v) := by
      rw [ih (by omega) (u1 x y) (u2 x y)]
      unfold u
      rw [two_updates (by omega) (by omega)]
      simp
    have gb (x y : M) : (graph (i+2) b).eval s (u x y) ↔ y = b.eval t (dropV 3 v) := by
      rw [jh (by omega) (u1 x y) (u2 x y)]
      unfold u
      rw [two_updates (by omega) (by omega)]
      simp
    have pc (x y : M) : (pairF i).eval s (u x y) ↔ v i = t.pair x y := by
      rw [pair_eval,u1,u2,it.2.2]
      simp [u]
    change (∃ x y, (both _ (both _ (pairF i))).eval s (u x y)) ↔ _
    simp only [evBoth,ga,gb,pc,Term.eval]
    simp

theorem atom_eval (it : Interprets s H G t) (r : Nat → Nat → Form) (R : M → M → Prop)
    (hr : ∀ (w : Nat → M) i j, (r i j).eval s w ↔ R (w i) (w j)) (a b : Term)
    (h1 : v 1 = H) (h2 : v 2 = G) :
    (atom r a b).eval s v ↔ R (a.eval t (dropV 3 v)) (b.eval t (dropV 3 v)) := by
  let i := max (termBound a) (termBound b) + 3
  have ha : termBound a + 3 ≤ i := by unfold i; omega
  have hb : termBound b + 3 ≤ i := by unfold i; omega
  let u := fun x y => update (update v i x) (i+1) y
  have u1 : ∀ x y, u x y 1 = H := by
    intro x y; unfold u; rw [update_of_ne (show 1 ≠ i+1 by omega),update_of_ne (show 1 ≠ i by omega),h1]
  have u2 : ∀ x y, u x y 2 = G := by
    intro x y; unfold u; rw [update_of_ne (show 2 ≠ i+1 by omega),update_of_ne (show 2 ≠ i by omega),h2]
  have ga (x y : M) : (graph i a).eval s (u x y) ↔ x = a.eval t (dropV 3 v) := by
    rw [graph_eval it ha (u1 x y) (u2 x y)]
    unfold u
    rw [two_updates (by omega) (by omega)]
    simp
  have gb (x y : M) : (graph (i+1) b).eval s (u x y) ↔ y = b.eval t (dropV 3 v) := by
    rw [graph_eval it (by omega) (u1 x y) (u2 x y)]
    unfold u
    rw [two_updates (by omega) (by omega)]
    simp
  have pc (x y : M) : (r i (i+1)).eval s (u x y) ↔ R x y := by
    rw [hr]; simp [u]
  change (∃ x y, (both (graph i a) (both (graph (i+1) b) (r i (i+1)))).eval s (u x y)) ↔ _
  simp only [evBoth,ga,gb,pc]
  simp

theorem eval (it : Interprets s H G t) (q : Form) (h1 : v 1 = H) (h2 : v 2 = G) :
    (translate q).eval s v ↔ q.eval t (dropV 3 v) := by
  induction q generalizing v with
  | bot => rfl
  | eq a b => exact atom_eval it e Eq (fun _ _ _ => Iff.rfl) _ _ h1 h2
  | mem a b =>
    rw [Form.eval,it.1]
    exact atom_eval it m s.mem (fun _ _ _ => Iff.rfl) _ _ h1 h2
  | imp _ _ ih jh => exact imp_congr (ih h1 h2) (jh h1 h2)
  | ex i q ih =>
    apply exists_congr
    intro x
    rw [ih _ _,drop_update]
    · rw [update_of_ne (show 1 ≠ i+3 by omega),h1]
    · rw [update_of_ne (show 2 ≠ i+3 by omega),h2]

/-- Re-interpret every Separation instance in the definitional expansion.
No axiom of Replacement or general predicate comprehension is used. -/
theorem sep (it : Interprets s H G t) (h : Models s) (A : M) (q : Form) (v : Nat → M) :
    ∃ B, ∀ x, t.mem x B ↔ t.mem x A ∧ q.eval t (update v 0 x) := by
  let w := update (update (padV v 3) 1 H) 2 G
  let p := Form.ex 3 (both (e 3 0) (translate q))
  obtain ⟨B,hB⟩ := h.sep A p w
  refine ⟨B,fun x => ?_⟩
  rw [it.1,hB]
  apply and_congr_right
  intro _
  simp only [p,Form.eval,evBoth,e,Term.eval,update_self,update_of_ne (show 0 ≠ 3 by decide)]
  rw [exists_eq_left]
  rw [eval it q (by simp [w]) (by simp [w])]
  rw [drop_update 3 0 x,drop_fresh (show 0 < 3 by decide)]
  unfold w
  rw [drop_fresh (show 2 < 3 by decide),drop_fresh (show 1 < 3 by decide),drop_pad]

end ZF.Code.Compile

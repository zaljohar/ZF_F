import ZF.ProdBase

/-! Internal functions and projections used in the product. Every term
read from a table is eliminated by a unique defining formula before
using Separation. Undefined entries return the empty set. -/
namespace ZF.Prod
open Stage Codes Function
variable {M : Type} (s : Str M)

def Operation : Nat → M → M → M → Prop
  | 0, f, i, y => Graph s f i y
  | 1, p, _, y => ∃ a, p = s.pair y a
  | _, p, _, y => ∃ a, p = s.pair a y

def Unique (n : Nat) (f i y : M) := ∀ z, Operation s n f i z ↔ z = y
def Value (n : Nat) (f i y : M) :=
  Unique s n f i y ∨ ((¬ ∃ z, Unique s n f i z) ∧ y = s.zero)

theorem value (n : Nat) (f i : M) : ∃ y, Value s n f i y := by
  by_cases e : ∃ z, Unique s n f i z
  · obtain ⟨z,h⟩ := e; exact ⟨z,.inl h⟩
  · exact ⟨s.zero,.inr ⟨e,rfl⟩⟩

noncomputable def get (n : Nat) (f i : M) : M := Classical.choose (value s n f i)
noncomputable abbrev rd (f i : M) := get s 0 f i
noncomputable abbrev fst (x : M) := get s 1 x s.zero
noncomputable abbrev snd (x : M) := get s 2 x s.zero

variable {s} {f i x y : M}
theorem value_iff {n : Nat} : Value s n f i y ↔ y = get s n f i := by
  have e := Classical.choose_spec (value s n f i)
  change Value s n f i (get s n f i) at e
  refine ⟨?_,fun eq => eq.symm ▸ e⟩
  intro d
  rcases d with hy|⟨no,hy⟩ <;> rcases e with a|⟨b,a⟩
  · exact (a y).mp ((hy y).mpr rfl)
  · exact (b ⟨_,hy⟩).elim
  · exact (no ⟨_,a⟩).elim
  · exact hy.trans a.symm

theorem read_eq (e : ∀ z, Graph s f i z ↔ z = x) : rd s f i = x :=
  (value_iff.mp (.inl e : Value s 0 f i x)).symm

theorem fst_pair (h : Models s) (x y : M) : fst s (s.pair x y) = x := by
  symm; apply value_iff.mp; left
  intro z
  change (∃ a, s.pair x y = s.pair z a) ↔ z = x
  exact ⟨fun ⟨_,e⟩ => (h.pair_inj.mp e).1.symm,by rintro rfl; exact ⟨_,rfl⟩⟩

theorem snd_pair (h : Models s) (x y : M) : snd s (s.pair x y) = y := by
  symm; apply value_iff.mp; left
  intro z
  change (∃ a, s.pair x y = s.pair a z) ↔ z = y
  exact ⟨fun ⟨_,e⟩ => (h.pair_inj.mp e).2.symm,by rintro rfl; exact ⟨_,rfl⟩⟩

def Def (s : Str M) (P : M → M → Prop) :=
  ∃ q : Form, ∃ v : Nat → M, ∀ i x, q.eval s (update (update v 0 i) 1 x) ↔ P i x

theorem Def.step (n : Nat) (f i : M → M → M) (p : M → M → M → Prop)
    (d : Def s (fun a b => ∃ z, Value s n (f a b) (i a b) z ∧ p a b z)) :
    Def s (fun a b => p a b (get s n (f a b) (i a b))) := by
  obtain ⟨q,v,e⟩ := d
  exact ⟨q,v,fun a b => (e a b).trans (by simp only [value_iff,exists_eq_left])⟩

open Quote
theorem Def.ofQuote (s : Str M) (P : M → M → Prop) (t : Tree) (n : Nat)
    (v : Nat → M) (ok : t.ok n = true)
    (e : ∀ i x, t.eval s (revEnv n (update (update v 0 i) 1 x)) ↔ P i x) :
    Def s P :=
  ⟨t.compile n,v,fun i x => (t.correct s _ (revEnv n (update (update v 0 i) 1 x)) n
    (fun _ _ => rfl) ok).trans (e i x)⟩

theorem Def.relation {P : M → M → Prop} (d : Def s P) (h : Models s) (N C : M) :
    ∃ R, ∀ i x, Graph s R i x ↔ s.mem i N ∧ s.mem x C ∧ P i x := by
  obtain ⟨q,v,e⟩ := d
  obtain ⟨R,_,r⟩ := relation_for_formula h N C q v
  exact ⟨R,fun i x => (r i x).trans (and_congr_right fun _ => and_congr_right fun _ => e i x)⟩

end ZF.Prod

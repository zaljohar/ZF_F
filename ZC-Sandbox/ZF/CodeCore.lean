import ZF.BoundedNF
import NF.CodeSpace

/-!
A small signature sufficient for recursion, syntax closure, assignment graphs
and truth tables. Pair codes need only be injective, bounded on products, and
admit one closed set. The interpreted operation has each of these properties.
-/
namespace ZF
variable {M : Type} (s : Str M)

structure CodeModels : Prop extends Code.Finite.CodeSpace s where
  ext : ∀ {a b : M}, (∀ x, s.mem x a ↔ s.mem x b) → a = b
  power : ∀ A, ∃ P, ∀ x, s.mem x P ↔ ∀ y, s.mem y x → s.mem y A
  pairBox : ∀ A B, ∃ U, ∀ x y, s.mem x A → s.mem y B → s.mem (s.pair x y) U

variable {s} {t : Str M} {H G : M}

theorem CodeModels.pair_inj (h : CodeModels s) {a b c d : M} :
    s.pair a b = s.pair c d ↔ a = c ∧ b = d := h.free.inj

theorem CodeModels.pair_ne_zero (h : CodeModels s) (a b : M) :
    s.pair a b ≠ s.zero := h.free.ne a b

theorem Code.Interprets.core (i : Code.Interprets s H G t) (h : Models s)
    (a : Code.Admissible s H G) : CodeModels t := by
  refine ⟨⟨i.free h a,?_,?_,?_,Code.Compile.sep i h,⟨H,i.closed a⟩⟩,?_,?_,?_⟩
  · rw [i.1,i.2.1]
    exact h.empty
  · rw [i.1]
    exact h.binUnion
  · rw [i.1]
    exact h.adjoin
  · rw [i.1]
    exact fun h' => h.ext h'
  · rw [i.1]
    exact h.power
  · rw [i.1]
    intro A B
    obtain ⟨W,hw⟩ := Stage.pairBox h A B
    obtain ⟨C,hC⟩ := h.pairing H H
    obtain ⟨D,hD⟩ := Stage.pairBox h C W
    obtain ⟨U,hU⟩ := h.binUnion H D
    refine ⟨U,fun x y hx hy => (hU _).mpr ?_⟩
    rcases (i.2.2 x y (t.pair x y)).mpr rfl with he|⟨_,he⟩
    · exact .inl he.2.2.1
    · rw [he]
      exact .inr (hD _ _ ((hC _).mpr (.inl rfl)) (hw _ _ hx hy))

def SingleValue (p : M → Prop) : Prop := ∃ x, p x ∧ ∀ y, p y → y = x

theorem SingleValue.unique {p : M → Prop} (h : SingleValue p) {x y : M}
    (hx : p x) (hy : p y) : x = y := by
  obtain ⟨z,_,hz⟩ := h
  exact (hz x hx).trans (hz y hy).symm

theorem SingleValue.exists {p : M → Prop} (h : SingleValue p) : ∃ x, p x := by
  obtain ⟨x,hx,_⟩ := h
  exact ⟨x,hx⟩

end ZF

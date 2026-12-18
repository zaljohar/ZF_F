import NF.Least
import NF.Standard
import ZF.Pack

/-!
External adequacy over arbitrary bounded pair algebras whose pair trees are standard.

There is no assumption that an arbitrary external predicate is represented
in the model. Restriction of any such predicate to the subtrees of *one*
standard finite tree is represented by a finite set. This suffices to test
every standard certificate. The proof expressly isolates what it cannot
do when there are externally nonstandard trees.
-/

namespace ZF.Code.Finite
open Direct.DB
variable {M : Type} {s : Str M} {H : M}

inductive Generated (s : Str M) : M → Prop
  | zero : Generated s (o s)
  | pair {a b} : Generated s a → Generated s b → Generated s (c s a b)

def StandardHF (s : Str M) : Prop :=
  ∃ H, Domain s H ∧ ∀ u, s.mem u H → Generated s u

theorem generated_mem {u : M} (hu : Generated s u) (a : Domain s H) : s.mem u H := by
  induction hu with
  | zero => exact a.1
  | pair _ _ ih jh => exact (a.2.1 _ _).mpr ⟨ih,jh⟩

/-- The standard-tree argument only uses these four conditions.
No Separation scheme is needed to restrict an arbitrary external
predicate to the finitely many subtrees of a standard tree. -/
structure LocalSpace (s : Str M) : Prop where
  free : Free s
  empty : ∀ x, ¬ s.mem x s.zero
  binUnion : ∀ x y, ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ s.mem t y
  adjoin : ∀ x a, ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ t = a

theorem CodeSpace.localSpace (h : CodeSpace s) : LocalSpace s :=
  ⟨h.free,h.empty,h.binUnion,h.adjoin⟩

private theorem restrict_adjoin (h : LocalSpace s) (P : M → Prop) (u y : M)
    (r : ∃ b, ∀ t, s.mem t b ↔ s.mem t y ∧ P t) :
    ∃ b, ∀ t, s.mem t b ↔ (s.mem t y ∨ t = u) ∧ P t := by
  obtain ⟨b,hb⟩ := r
  by_cases hu : P u
  · obtain ⟨z,hz⟩ := h.adjoin b u
    refine ⟨z,fun t => (hz t).trans ?_⟩
    rw [hb]
    by_cases e : t = u
    · subst t
      simp [hu]
    · simp [e]
  · refine ⟨b,fun t => (hb t).trans ?_⟩
    by_cases e : t = u
    · subst t
      simp [hu]
    · simp [e]

theorem local_filter (h : LocalSpace s) (P : M → Prop) {u : M} (hu : Generated s u) :
    ∃ A, s.mem u A ∧ Down s A ∧ ∃ b, ∀ t, s.mem t b ↔ s.mem t A ∧ P t := by
  induction hu with
  | zero =>
    obtain ⟨A,hA⟩ := h.adjoin s.zero (o s)
    refine ⟨A,(hA _).mpr (.inr rfl),?_,?_⟩
    · intro x y hm
      rcases (hA _).mp hm with hz | he
      · exact (h.empty _ hz).elim
      · exact (h.free.ne _ _ he).elim
    · obtain ⟨b,hb⟩ := restrict_adjoin h P (o s) s.zero ⟨s.zero,fun t => by simp [h.empty]⟩
      exact ⟨b,fun t => by rw [hb,hA]⟩
  | @pair x y _ _ ih jh =>
    obtain ⟨X,hx,dx,bx,fx⟩ := ih
    obtain ⟨Y,hy,dy,by',fy⟩ := jh
    obtain ⟨A,hA⟩ := h.binUnion X Y
    obtain ⟨B,hB⟩ := h.adjoin A (c s x y)
    obtain ⟨f,hf⟩ := h.binUnion bx by'
    refine ⟨B,(hB _).mpr (.inr rfl),?_,?_⟩
    · intro p q hpq
      have ix : ∀ t, s.mem t X → s.mem t B :=
        fun t ht => (hB t).mpr (.inl ((hA _).mpr (.inl ht)))
      have iy : ∀ t, s.mem t Y → s.mem t B :=
        fun t ht => (hB t).mpr (.inl ((hA _).mpr (.inr ht)))
      rcases (hB _).mp hpq with h'|e
      · rcases (hA _).mp h' with z|z
        · exact ⟨ix _ (dx p q z).1,ix _ (dx p q z).2⟩
        · exact ⟨iy _ (dy p q z).1,iy _ (dy p q z).2⟩
      · obtain ⟨rfl,rfl⟩ := h.free.inj.mp e
        exact ⟨ix _ hx,iy _ hy⟩
    · have fA (t : M) : s.mem t f ↔ s.mem t A ∧ P t := by
        rw [hf,fx,fy,hA,or_and_right]
      obtain ⟨b,hb⟩ := restrict_adjoin h P (c s x y) A ⟨f,fA⟩
      exact ⟨b,fun t => by rw [hb,hB]⟩

/-- Every closed external class contains the conclusions of standard
    certificates. The universal quantification in Guard only needs the
    particular internal finite set built by local_filter. -/
theorem certificate_min (h : LocalSpace s) {P : M → Prop}
    (cl : Closed s (facts s P)) {u t : M} (hu : Generated s u)
    (g : ∀ b, Guard s u b → s.mem t b) : P t := by
  obtain ⟨A,hA,dA,b,hb⟩ := local_filter h P hu
  apply ((hb t).mp (g b ?_)).2
  apply step_mono (P := P) (Q := fun z => s.mem z b) (R := P)
    (S := fun z => Below s z u → s.mem z b) _ _ cl
  · exact fun z hz => ((hb z).mp hz).2
  · exact fun z hz d => (hb z).mpr ⟨d A hA dA,hz⟩

set_option maxHeartbeats 1500000 in
theorem unpack (h : Free s) (d : Data M) : facts s (Fact s d) = d := by
  let A : Nat → M → Prop := fun n z => Fact s d (c s (numCode s n) z)
  have e0 (x : M) : A 0 x ↔ d.num x := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e1 (x : M) : A 1 x ↔ d.fm x := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e2 (x : M) : A 2 x ↔ d.ctx x := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e3 (x y : M) : A 3 (c s x y) ↔ d.has x y := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e4 (x y : M) : A 4 (c s x y) ↔ d.sub x y := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e5 (x y z : M) : A 5 (c s x (c s y z)) ↔ d.ap x y z := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e6 (x y z : M) : A 6 (c s x (c s y z)) ↔ d.ren x y z := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e7 (x y z : M) : A 7 (c s x (c s y z)) ↔ d.rcs x y z := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e8 (x y : M) : A 8 (c s x y) ↔ d.strat x y := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e9 (x y : M) : A 9 (c s x y) ↔ d.pr x y := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  have e10 (x : M) : A 10 x ↔ d.env x := by simp [A, Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
  cases d
  unfold facts
  congr 1 <;> funext _ <;>
    first | exact propext (by first | apply e0 | apply e1 | apply e2 | apply e10)
          | (funext _; exact propext (by first | apply e3 | apply e4 | apply e8 | apply e9))
          | (funext _ _; exact propext (by first | apply e5 | apply e6 | apply e7))

/-- Every externally finite refutation certificate in a bounded pair algebra
    would yield an actual external derivation. -/
theorem local_derivation (h : LocalSpace s) {u : M} (hu : Generated s u)
    (g : ∀ b, Guard s u b → s.mem (bad s) b) : Derives [] .bot := by
  have free : Free s := h.free
  have e := unpack free (standard s)
  have cl : Closed s (facts s (Fact s (standard s))) := by rw [e]; exact standard_closed free
  have badP := certificate_min h cl hu g
  have bad' : (facts s (Fact s (standard s))).pr (o s) (o s) := badP
  rw [e] at bad'
  exact (standard_refutation_iff free).mp bad'

theorem certificate_derivation (h : CodeSpace s) {u : M} (hu : Generated s u)
    (g : ∀ b, Guard s u b → s.mem (bad s) b) : Derives [] .bot :=
  local_derivation h.localSpace hu g

theorem standard_adequacy (h : CodeSpace s) (std : StandardHF s) :
    ConNF s ↔ ¬ Derives [] .bot := by
  have free : Free s := h.free
  refine ⟨fun a => a.external free,?_⟩
  intro hn
  obtain ⟨A,hA,ha⟩ := std
  apply (con_iff h hA).mpr
  rintro ⟨u,hu,g⟩
  exact hn (certificate_derivation h (ha _ hu) g)

end ZF.Code.Finite

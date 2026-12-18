import ZF.EmbedBase
import ZF.TheoryPure

/-!
A coding set H has a binary injection into itself avoiding ∅.
Only the graph G on H × H must be a set. We use an injective extension
to arbitrary objects when discussing formulas whose quantifiers are
unrestricted. Its values outside H are ordinary Kuratowski pairs tagged
by H, so they cannot collide with a value in H.
-/

namespace ZF.Code
variable {M : Type} (s : Str M)

def Enc (H G x y z : M) : Prop :=
  s.mem x H ∧ s.mem y H ∧ s.mem z H ∧ s.mem (s.pair x (s.pair y z)) G

def Admissible (H G : M) : Prop :=
  s.mem s.zero H ∧
  (∀ x y, s.mem x H → s.mem y H →
      ∃ z, Enc s H G x y z ∧ ∀ u, Enc s H G x y u → u = z) ∧
  (∀ x y z, Enc s H G x y z → z ≠ s.zero) ∧
  (∀ x y a b z, Enc s H G x y z → Enc s H G a b z → x = a ∧ y = b)

def PairRule (H G x y z : M) : Prop :=
  Enc s H G x y z ∨
    (¬ (s.mem x H ∧ s.mem y H)) ∧ z = s.pair H (s.pair x y)

def Interprets (H G : M) (t : Str M) : Prop :=
  t.mem = s.mem ∧ t.zero = s.zero ∧ ∀ x y z, PairRule s H G x y z ↔ z = t.pair x y

variable {s} {H G : M} {t : Str M}

private theorem noCycle (h : Models s) {a b c : M}
    (ab : s.mem a b) (bc : s.mem b c) (ca : s.mem c a) : False := by
  obtain ⟨u,hu⟩ := h.pairing a b
  obtain ⟨v,hv⟩ := h.pairing c c
  obtain ⟨w,hw⟩ := h.pairing u v
  obtain ⟨d,hd⟩ := h.union w
  have ha : s.mem a d := (hd _).mpr ⟨u,(hw _).mpr (.inl rfl),(hu _).mpr (.inl rfl)⟩
  have hb : s.mem b d := (hd _).mpr ⟨u,(hw _).mpr (.inl rfl),(hu _).mpr (.inr rfl)⟩
  have hc : s.mem c d := (hd _).mpr ⟨v,(hw _).mpr (.inr rfl),(hv _).mpr (.inl rfl)⟩
  obtain ⟨x,hx,out⟩ := h.foundation d ⟨a,ha⟩
  obtain ⟨y,hy,hm⟩ := (hd x).mp hx
  rcases (hw y).mp hy with rfl|rfl
  · rcases (hu x).mp hm with rfl|rfl
    · exact out _ ca hc
    · exact out _ ab ha
  · rcases (hv x).mp hm with rfl|rfl <;> exact out _ bc hb

theorem tag_outside (h : Models s) (H u : M) : ¬ s.mem (s.pair H u) H := by
  obtain ⟨a,ha⟩ := h.pairing H H
  exact noCycle h ((ha _).mpr (.inl rfl)) ((h.kap H u a).mpr (.inl ha))

theorem Admissible.interpret (h : Admissible s H G) :
    ∃ t, Interprets s H G t := by
  have ht (x y : M) : ∃ z, ∀ u, PairRule s H G x y u ↔ u = z := by
    by_cases hh : s.mem x H ∧ s.mem y H
    · obtain ⟨z,hz,uniq⟩ := h.2.1 x y hh.1 hh.2
      refine ⟨z,fun u => ⟨?_,fun eq => .inl (eq.symm ▸ hz)⟩⟩
      rintro (h' | ⟨hn,_⟩)
      · exact uniq u h'
      · exact (hn hh).elim
    · refine ⟨s.pair H (s.pair x y),fun u => ⟨?_,fun eq => .inr ⟨hh,eq⟩⟩⟩
      rintro (hc | ⟨_,e⟩)
      · exact (hh ⟨hc.1,hc.2.1⟩).elim
      · exact e
  exact ⟨⟨s.mem,s.zero,fun x y => Classical.choose (ht x y)⟩,rfl,rfl,
    fun x y => Classical.choose_spec (ht x y)⟩

theorem Interprets.free (i : Interprets s H G t) (hs : Models s)
    (h : Admissible s H G) : Free t := by
  constructor
  · intro x y a b
    refine ⟨fun e => ?_,fun ⟨ex,ey⟩ => by rw [ex,ey]⟩
    have hx := (i.2.2 x y (t.pair a b)).mpr e.symm
    have ha := (i.2.2 a b (t.pair a b)).mpr rfl
    rcases hx with hx|⟨_,hx⟩ <;> rcases ha with ha|⟨_,ha⟩
    · exact h.2.2.2 x y a b _ hx ha
    · exact (tag_outside hs H _ (ha ▸ hx.2.2.1)).elim
    · exact (tag_outside hs H _ (hx ▸ ha.2.2.1)).elim
    · exact hs.pair_inj.mp (hs.pair_inj.mp (hx.symm.trans ha)).2
  · intro a b eq
    have he := (i.2.2 a b s.zero).mpr (eq.trans i.2.1).symm
    rcases he with he|⟨_,he⟩
    · exact h.2.2.1 _ _ _ he rfl
    · exact hs.pair_ne_zero _ _ he.symm

theorem Interprets.closed (i : Interprets s H G t) (h : Admissible s H G) :
    t.mem t.zero H ∧ ∀ x y, t.mem x H → t.mem y H → t.mem (t.pair x y) H := by
  rw [i.1,i.2.1]
  refine ⟨h.1, ?_⟩
  intro x y hx hy
  obtain ⟨z,hz,_⟩ := h.2.1 x y hx hy
  rw [← (i.2.2 x y z).mp (.inl hz)]
  exact hz.2.2.1

end ZF.Code

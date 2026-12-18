import ZF.QuoteAssignments
import ZF.RecursionBase

/-!
# Annotating the existential binders of typed formulas

A triple consists of a type environment, a plain formula and its annotated
version. The annotation at an existential is local to that binder, even if
another binder occurs at the same depth. Use the least internally closed
relation. Its boundedness follows by separating a set of typed triples.
-/
namespace ZF.Code
variable {M : Type} (s : Str M)

namespace Annot
def lab (X m p q : M) : Prop := s.mem (c s m (c s p q)) X

def Rules (b X : M) : Prop :=
  (∀ m, (store s b).env m → lab s X m (o s) (o s)) ∧
  (∀ m i j k, (store s b).ap m i k → (store s b).ap m j k →
    lab s X m (eqF s i j) (eqF s i j)) ∧
  (∀ m i j k, (store s b).ap m i k → (store s b).ap m j (su s k) →
    lab s X m (memF s i j) (memF s i j)) ∧
  (∀ m p q a b, lab s X m p a → lab s X m q b →
    lab s X m (impF s p q) (impF s a b)) ∧
  (∀ m p k a, (store s b).env m → (store s b).num k →
    lab s X (put s k m) p a → lab s X m (exF s p) (Shift.annEx s k a))

def Valid (b H m p q : M) : Prop := (store s b).strat m p ∧ s.mem q H

variable {s} {b H L : M}

theorem valid_bound (sy : Syntax s (store s b) H) {m p q : M}
    (v : Valid s b H m p q) : s.mem (c s m (c s p q)) H := by
  obtain ⟨trees,_,_,_,_,fm,_,env,_⟩ := (show Syntax s (store s b) H from sy)
  obtain ⟨hm,hp⟩ := Shift.type_ok sy v.1
  exact trees.2 _ _ (env _ hm) (trees.2 _ _ (fm _ hp) v.2)

theorem closed_valid (sy : Syntax s (store s b) H) {X : M}
    (hx : ∀ m p q, lab s X m p q ↔ Valid s b H m p q) : Rules s b X := by
  obtain ⟨trees,_,_,_,num,fm,_,_,_,_,_,_,_,_,_,_,_,sb,se,sm,si,sx⟩ := (show Syntax s (store s b) H from sy)
  have top : ∀ {m p}, (store s b).strat m p → lab s X m p p := by
    intro m p hp
    exact (hx _ _ _).mpr ⟨hp,fm _ (Shift.type_ok sy hp).2⟩
  refine ⟨fun _ hm => top (sb _ hm),fun _ _ _ _ hi hj => top (se _ _ _ _ hi hj),
    fun _ _ _ _ hi hj => top (sm _ _ _ _ hi hj),?_,?_⟩
  · intro m p q a b hp hq
    obtain ⟨sp,ha⟩ := (hx _ _ _).mp hp
    obtain ⟨sq,hb⟩ := (hx _ _ _).mp hq
    have ht := num _ (Shift.ns sy (Shift.ns sy (Shift.nz sy)))
    exact (hx _ _ _).mpr ⟨si _ _ _ sp sq,trees.2 _ _ ht (trees.2 _ _ ha hb)⟩
  · intro m p k a _ hk hp
    obtain ⟨sp,ha⟩ := (hx _ _ _).mp hp
    have ht := num _ (Shift.ns sy (Shift.ns sy (Shift.ns sy (Shift.nz sy))))
    exact (hx _ _ _).mpr ⟨sx _ _ _ hk sp,trees.2 _ _ ht (trees.2 _ _ (num _ hk) ha)⟩

theorem valid_set (h : CodeModels s) (sy : Syntax s (store s b) H) :
    ∃ X, Rules s b X ∧ ∀ m p q, lab s X m p q ↔ Valid s b H m p q := by
  obtain ⟨X,hX⟩ : ∃ X, ∀ z, s.mem z X ↔ s.mem z H ∧
      ∃ m p q, z = c s m (c s p q) ∧ Valid s b H m p q := by code_sep h
  have hx : ∀ m p q, lab s X m p q ↔ Valid s b H m p q := by
    intro m p q
    refine (hX _).trans ⟨?_,?_⟩
    · rintro ⟨_,m',p',q',e,v⟩
      obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
      exact v
    · exact fun v => ⟨valid_bound sy v,m,p,q,rfl,v⟩
  exact ⟨X,closed_valid sy hx,hx⟩

end Annot

open Annot
def ExactLab (b H L : M) : Prop :=
  (∀ z, s.mem z L → s.mem z H) ∧
  Rules s b L ∧ (∀ X, Rules s b X → ∀ z, s.mem z L → s.mem z X)

variable {s} {b H L : M}

theorem ExactLab.valid (exactL : ExactLab s b H L) (h : CodeModels s)
    (sy : Syntax s (store s b) H) {m p q : M}
    (hl : lab s L m p q) : Valid s b H m p q := by
  obtain ⟨X,hx,iffX⟩ := valid_set h sy
  exact (iffX _ _ _).mp (exactL.2.2 X hx _ hl)

theorem exactLabels (h : CodeModels s) (sy : Syntax s (store s b) H) :
    ∃ L, ExactLab s b H L := by
  obtain ⟨X,hx,ex⟩ := valid_set h sy
  obtain ⟨L,hL⟩ : ∃ L, ∀ z, s.mem z L ↔ s.mem z H ∧ ∀ Y, Rules s b Y → s.mem z Y := by
    code_sep h
  have add (m p q) (hy : ∀ Y, Rules s b Y → lab s Y m p q) : lab s L m p q :=
    (hL _).mpr ⟨valid_bound sy ((ex _ _ _).mp (hy X hx)),hy⟩
  have get (Y) (hy : Rules s b Y) {m p q} (hl : lab s L m p q) : lab s Y m p q :=
    ((hL _).mp hl).2 _ hy
  refine ⟨L,fun _ hz => ((hL _).mp hz).1,?_,fun Y hy _ hz => ((hL _).mp hz).2 Y hy⟩
  exact ⟨fun m hm => add _ _ _ fun _ hy => hy.1 m hm,
    fun m i j k hi hj => add _ _ _ fun _ hy => hy.2.1 m i j k hi hj,
    fun m i j k hi hj => add _ _ _ fun _ hy => hy.2.2.1 m i j k hi hj,
    fun m p q a b hp hq => add _ _ _ fun Y hy =>
      hy.2.2.2.1 m p q a b (get Y hy hp) (get Y hy hq),
    fun m p k a hm hk hp => add _ _ _ fun Y hy =>
      hy.2.2.2.2 m p k a hm hk (get Y hy hp)⟩

theorem ExactLab.unique (h : CodeModels s) {L' : M}
    (hl : ExactLab s b H L) (hl' : ExactLab s b H L') : L = L' :=
  h.ext fun z => ⟨hl.2.2 L' hl'.2.1 z,hl'.2.2 L hl.2.1 z⟩

end ZF.Code

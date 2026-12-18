import NF.LeastStep
import NF.CodeSpace
import ZF.Separate

/-!
Finitary closure inside a bounded pair algebra of ZC.

A derivation certificate is a finite pair tree. Its subtrees supply all
the facts used by the derivation. A proposed fact follows within this
tree if every set respecting the rules at these possible conclusions
must contain it. This characterization uses neither a truth predicate
nor any quantification over external subsets.
-/
namespace ZF.Code.Finite
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {M : Type} (s : Str M)

def Down (u : M) : Prop :=
  ∀ a b, s.mem (c s a b) u → s.mem a u ∧ s.mem b u

def Below (t u : M) : Prop :=
  ∀ A, s.mem u A → Down s A → s.mem t A

def Guard (u b : M) : Prop :=
  Step s (store s b) (facts s (fun t => Below s t u → s.mem t b))

def Forces (H : M) (P : M → Prop) : Prop :=
  ∃ u, s.mem u H ∧ ∀ b, Guard s u b → P b

def Reach (H t : M) : Prop := Forces s H (fun b => s.mem t b)

def reachQ : Relation 2 (fun {_} r v => Reach r (v 1) (v 0)) := by reify_fo

variable {s} {H b : M}

theorem exists_reach (h : CodeSpace s) (H : M) :
    ∃ z, ∀ t, s.mem t z ↔ s.mem t H ∧ Reach s H t := by
  obtain ⟨b,hb⟩ := h.sep H reachQ.form (fun _ => H)
  refine ⟨b,fun t => ?_⟩
  rw [hb,reachQ.correct]
  exact Iff.rfl

theorem guard_mono {u v : M} (uv : Below s u v) (hb : Guard s v b) : Guard s u b := by
  apply step_mono (P := fun t => s.mem t b) (Q := fun t => s.mem t b)
    (R := fun t => Below s t v → s.mem t b) (fun _ e => e) _ hb
  exact fun _ k z => k (fun _ m p => z _ (uv _ m p) p)

variable (hzero : s.mem (o s) H)
  (hc : ∀ x y, s.mem (c s x y) H ↔ s.mem x H ∧ s.mem y H)
  (hb : ∀ t, s.mem t b ↔ s.mem t H ∧ Reach s H t)

include hc in
theorem join {P Q : M → Prop} (p : Forces s H P) (q : Forces s H Q) :
    Forces s H (fun a => P a ∧ Q a) := by
  obtain ⟨u,hu,fu⟩ := p
  obtain ⟨v,hv,fv⟩ := q
  refine ⟨c s u v,(hc _ _).mpr ⟨hu,hv⟩, ?_⟩
  intro a ha
  exact ⟨fu a (guard_mono (fun _ m d => (d _ _ m).1) ha),
    fv a (guard_mono (fun _ m d => (d _ _ m).2) ha)⟩

include hc hb in
theorem fire {P : M → Prop} {t : M} (p : Forces s H P) (ht : s.mem t H)
    (step : ∀ u a, Guard s u a → P a → Below s t u → s.mem t a) :
    s.mem t b := by
  obtain ⟨u,hu,f⟩ := p
  refine (hb _).mpr ⟨ht,c s u t,(hc _ _).mpr ⟨hu,ht⟩, ?_⟩
  intro a ha
  exact step _ _ ha (f _ (guard_mono (fun _ m d => (d _ _ m).1) ha))
    (fun _ m d => (d _ _ m).2)

include hb hc in
theorem fire0 {t : M} (ht : s.mem t H)
    (step : ∀ u a, Guard s u a → Below s t u → s.mem t a) : s.mem t b :=
  fire hc hb (P := fun _ => True) ⟨t,ht,fun _ _ => trivial⟩ ht (fun u a h _ => step u a h)

include hb hc in
theorem fire1 {x t : M} (p : s.mem x b) (ht : s.mem t H)
    (step : ∀ u a, Guard s u a → s.mem x a → Below s t u → s.mem t a) : s.mem t b :=
  fire hc hb ((hb _).mp p).2 ht step

include hb hc in
theorem fire2 {x y t : M} (p : s.mem x b) (q : s.mem y b) (ht : s.mem t H)
    (step : ∀ u a, Guard s u a → s.mem x a → s.mem y a → Below s t u → s.mem t a) :
    s.mem t b :=
  fire hc hb (join hc ((hb _).mp p).2 ((hb _).mp q).2) ht
    (fun u a h w => step u a h w.1 w.2)

include hb hc in
theorem fire3 {x y z t : M} (p : s.mem x b) (q : s.mem y b) (r : s.mem z b) (ht : s.mem t H)
    (step : ∀ u a, Guard s u a → s.mem x a → s.mem y a → s.mem z a → Below s t u → s.mem t a) :
    s.mem t b :=
  fire hc hb (join hc ((hb _).mp p).2 (join hc ((hb _).mp q).2 ((hb _).mp r).2)) ht
    (fun u a h w => step u a h w.1 w.2.1 w.2.2)

include hb hc in
theorem fire4 {x y z w t : M} (p : s.mem x b) (q : s.mem y b) (r : s.mem z b)
    (v : s.mem w b) (ht : s.mem t H)
    (step : ∀ u a, Guard s u a → s.mem x a → s.mem y a → s.mem z a → s.mem w a →
      Below s t u → s.mem t a) : s.mem t b :=
  fire hc hb (join hc (join hc ((hb _).mp p).2 ((hb _).mp q).2)
    (join hc ((hb _).mp r).2 ((hb _).mp v).2)) ht
    (fun u a h h' => step u a h h'.1.1 h'.1.2 h'.2.1 h'.2.2)

include hzero hb hc in
/-- Both closure properties are required. A conclusion stays in H by the
    constituent and tree constructor laws, and the finite supporting
    trees for the premises can be joined before adding the conclusion. -/
theorem reach_closed : Closed s (store s b) := by
  have hall := closed_all hzero hc
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · refine fire0 hc hb (hall.1.1) ?_
    intro u zR hh
    exact hh.1.1
  · intro i h0
    refine fire1 hc hb h0 (hall.1.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.1.2.1 i p0
  · refine fire0 hc hb (hall.1.2.2.1) ?_
    intro u zR hh
    exact hh.1.2.2.1
  · intro i j h0 h1
    refine fire2 hc hb h0 h1 (hall.1.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.1 i j p0 p1
  · intro i j h0 h1
    refine fire2 hc hb h0 h1 (hall.1.2.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.1 i j p0 p1
  · intro p q h0 h1
    refine fire2 hc hb h0 h1 (hall.1.2.2.2.2.2.1 p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.1 p q p0 p1
  · intro p h0
    refine fire1 hc hb h0 (hall.1.2.2.2.2.2.2.1 p ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.1.2.2.2.2.2.2.1 p p0
  · refine fire0 hc hb (hall.1.2.2.2.2.2.2.2.1) ?_
    intro u zR hh
    exact hh.1.2.2.2.2.2.2.2.1
  · intro p g h0 h1
    refine fire2 hc hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.1 p g ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.1 p g p0 p1
  · intro p g h0 h1
    refine fire2 hc hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.2.1 p g ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.2.1 p g p0 p1
  · intro p q g h0 h1
    refine fire2 hc hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.2.2.1 p q g ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.2.2.1 p q g p0 p1
  · intro g h0
    refine fire1 hc hb h0 (hall.1.2.2.2.2.2.2.2.2.2.2.2.1 g ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.1.2.2.2.2.2.2.2.2.2.2.2.1 g p0
  · intro p g h h0 h1
    refine fire2 hc hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.2.2.2.2 p g h ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.2.2.2.2 p g h p0 p1
  · refine fire0 hc hb (hall.2.1.1) ?_
    intro u zR hh
    exact hh.2.1.1
  · intro k m h0 h1
    refine fire2 hc hb h0 h1 (hall.2.1.2.1 k m ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.1.2.1 k m p0 p1
  · intro m h0
    refine fire1 hc hb h0 (hall.2.1.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.1.2.2.1 m p0
  · intro i h0
    refine fire1 hc hb h0 (hall.2.1.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.1.2.2.2.1 i p0
  · intro i h0
    refine fire1 hc hb h0 (hall.2.1.2.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.1.2.2.2.2.1 i p0
  · refine fire0 hc hb (hall.2.1.2.2.2.2.2) ?_
    intro u zR hh
    exact hh.2.1.2.2.2.2.2
  · intro i h0
    refine fire1 hc hb h0 (hall.2.2.1.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.1 i p0
  · intro k m h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.1.2.1 k m ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.1 k m p0 p1
  · intro k m i j h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.1.2.2.1 k m i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.2.1 k m i j p0 p1
  · intro m h0
    refine fire1 hc hb h0 (hall.2.2.1.2.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.1 m p0
  · intro m i j h0
    refine fire1 hc hb h0 (hall.2.2.1.2.2.2.2.1 m i j ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.1 m i j p0
  · intro i h0
    refine fire1 hc hb h0 (hall.2.2.1.2.2.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.2.1 i p0
  · intro i j h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.1.2.2.2.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.2.2.2.2.2.1 i j p0 p1
  · intro i h0
    refine fire1 hc hb h0 (hall.2.2.1.2.2.2.2.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.2.2.2.1 i p0
  · intro i j h0 h1 h2
    refine fire2 hc hb h0 h1 (hall.2.2.1.2.2.2.2.2.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1 h2) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.2.2.2.2.2.2.2.1 i j p0 p1 h2
  · intro j h0
    refine fire1 hc hb h0 (hall.2.2.1.2.2.2.2.2.2.2.2.2 j ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.2.2.2.2.2 j p0
  · intro m h0
    refine fire1 hc hb h0 (hall.2.2.2.1.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.1 m p0
  · intro m i j a b h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.1 m i j a b ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.1 m i j a b p0 p1
  · intro m i j a b h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.2.1 m i j a b ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.1 m i j a b p0 p1
  · intro m p q a b h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.2.2.1 m p q a b ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.1 m p q a b p0 p1
  · intro m p q h0
    refine fire1 hc hb h0 (hall.2.2.2.1.2.2.2.2.1 m p q ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.2.2.2.2.1 m p q p0
  · intro m h0
    refine fire1 hc hb h0 (hall.2.2.2.1.2.2.2.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.2.2.2.2.2.1 m p0
  · intro m p q g h h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.1 m p q g h ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.1 m p q g h p0 p1
  · intro m h0
    refine fire1 hc hb h0 (hall.2.2.2.1.2.2.2.2.2.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.2.2.2.2.2.2.2.1 m p0
  · intro m i j a h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.1 m i j a ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.1 m i j a p0 p1
  · intro m i j a h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.2.1 m i j a ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.2.1 m i j a p0 p1
  · intro m p q h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 m p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 m p q p0 p1
  · intro m p k h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2 m p k ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2 m p k p0 p1
  · intro p g h0
    refine fire1 hc hb h0 (hall.2.2.2.2.1 p g ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.1 p g p0
  · intro g h p h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.2.2.1 g h p ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.1 g h p p0 p1
  · intro m g h p q h0 h1 h2
    refine fire3 hc hb h0 h1 h2 (hall.2.2.2.2.2.2.1 m g h p q ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1) ?_
    intro u zR hh p0 p1 p2
    exact hh.2.2.2.2.2.2.1 m g h p q p0 p1 p2
  · intro g p q h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.2.2.2.2.1 g p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.1 g p q p0 p1
  · intro g p h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.2.2.2.2.2.1 g p ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.2.1 g p p0 p1
  · intro g p h0
    refine fire1 hc hb h0 (hall.2.2.2.2.2.2.2.2.2.1 g p ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.2.2.2.2.2.1 g p p0
  · intro g p q h0
    refine fire1 hc hb h0 (hall.2.2.2.2.2.2.2.2.2.2.1 g p q ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.2.2.2.2.2.2.1 g p q p0
  · intro g p q h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.2.2.2.2.2.2.2.2.1 g p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.2.2.2.2.1 g p q p0 p1
  · intro g p i a h0 h1 h2
    refine fire3 hc hb h0 h1 h2 (hall.2.2.2.2.2.2.2.2.2.2.2.2.1 g p i a ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1) ?_
    intro u zR hh p0 p1 p2
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.1 g p i a p0 p1 p2
  · intro g h p q b h0 h1 h2 h3
    refine fire4 hc hb h0 h1 h2 h3 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g h p q b ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1 ((hb _).mp h3).1) ?_
    intro u zR hh p0 p1 p2 p3
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g h p q b p0 p1 p2 p3
  · intro g i h0 h1
    refine fire2 hc hb h0 h1 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i p0 p1
  · intro g i j p a b h0 h1 h2 h3
    refine fire4 hc hb h0 h1 h2 h3 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i j p a b ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1 ((hb _).mp h3).1) ?_
    intro u zR hh p0 p1 p2 p3
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i j p a b p0 p1 p2 p3
  · intro g h0
    refine fire1 hc hb h0 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g p0
  · intro g m p i q h0 h1 h2 h3
    refine fire4 hc hb h0 h1 h2 h3 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g m p i q ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1 ((hb _).mp h3).1) ?_
    intro u zR hh p0 p1 p2 p3
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g m p i q p0 p1 p2 p3

end ZF.Code.Finite

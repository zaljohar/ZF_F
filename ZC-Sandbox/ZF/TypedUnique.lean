import ZF.TypedTable

/-!
# Canonical typed satisfaction

Two tables satisfying the recursive clauses for exactly the generated
annotations agree at every relevant argument. The induction ranges over
the model's annotations, including its potentially nonstandard formulas.
-/
namespace ZF.Code
open Annot

variable {M : Type} (s : Str M)

/-- Satisfaction clauses only. Dummy slots do not appear in any evaluation clause. -/
def TypedTruth (b u a E L T : M) : Prop :=
  Shift.Evaluation s (store s b) (tables s u s.zero a s.zero s.zero)
    (Shift.read s E s.zero L T)

/-- The two typed model conditions on extensionality and comprehension. -/
def TypedConditions (b u a E L T : M) : Prop :=
  Shift.TypedTheory s (store s b) (tables s u s.zero a s.zero s.zero)
    (Shift.read s E s.zero L T)

def AgreeTables (a T T' m q : M) : Prop :=
  ∀ v, s.mem v a → (s.mem (c s m (c s v q)) T ↔ s.mem (c s m (c s v q)) T')

variable {s} {H b u a E L L' T T' : M}

theorem typed_unique (h : CodeModels s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (hl : ExactLab s b H L)
    (ev : TypedTruth s b u a E L T) (ev' : TypedTruth s b u a E L T') :
    ∀ m p q, lab s L m p q → AgreeTables s a T T' m q := by
  obtain ⟨X,hX⟩ : ∃ X, ∀ z, s.mem z X ↔ s.mem z L ∧
      ∃ m p q, z = c s m (c s p q) ∧ AgreeTables s a T T' m q := by code_sep h
  have get {m p q} (hx : lab s X m p q) : lab s L m p q ∧ AgreeTables s a T T' m q := by
    obtain ⟨hp,m',p',q',eq,he⟩ := (hX _).mp hx
    obtain ⟨rfl,eq'⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
    exact ⟨hp,he⟩
  have add {m p q} (hp : lab s L m p q) (he : AgreeTables s a T T' m q) :
      lab s X m p q := (hX _).mpr ⟨hp,m,p,q,rfl,he⟩
  have closed : Rules s b X := by
    obtain ⟨hb,he,hm,hi,hx⟩ := ev
    obtain ⟨hb',he',hm',hi',hx'⟩ := ev'
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro m hme
      exact add (hb m hme).1 fun w hw =>
        iff_of_false ((hb m hme).2 _ hw) ((hb' m hme).2 _ hw)
    · intro m i j k qi qj
      apply add (he _ _ _ _ qi qj).1
      intro w hw
      obtain ⟨x,ex⟩ := ((full _).mp hw).2.1 i (Shift.app sy qi).2.1
      obtain ⟨y,ey⟩ := ((full _).mp hw).2.1 j (Shift.app sy qj).2.1
      exact ((he m i j k qi qj).2 w x y hw ex ey).trans
        ((he' m i j k qi qj).2 w x y hw ex ey).symm
    · intro m i j k qi qj
      apply add (hm _ _ _ _ qi qj).1
      intro w hw
      obtain ⟨x,ex⟩ := ((full _).mp hw).2.1 i (Shift.app sy qi).2.1
      obtain ⟨y,ey⟩ := ((full _).mp hw).2.1 j (Shift.app sy qj).2.1
      exact ((hm m i j k qi qj).2 w x y hw ex ey).trans
        ((hm' m i j k qi qj).2 w x y hw ex ey).symm
    · intro m p q i j xi xj
      obtain ⟨lp,ep⟩ := get xi
      obtain ⟨lq,eq⟩ := get xj
      apply add (hi _ _ _ _ _ lp lq).1
      intro w hw
      exact ((hi _ _ _ _ _ lp lq).2 w hw).trans
        ((imp_congr (ep w hw) (eq w hw)).trans ((hi' _ _ _ _ _ lp lq).2 w hw).symm)
    · intro m p k i hm hk xi
      obtain ⟨lp,ep⟩ := get xi
      apply add (hx _ _ _ _ hm hk lp).1
      intro w hw
      refine ((hx _ _ _ _ hm hk lp).2 w hw).trans
        (Iff.trans ?_ ((hx' _ _ _ _ hm hk lp).2 w hw).symm)
      exact exists_congr fun _ => exists_congr fun v => and_congr Iff.rfl
        (and_congr_right fun hv => ep v hv.1)
  exact fun _ _ _ hp => (get (hl.2.2 X closed _ hp)).2

theorem typed_invariant (h : CodeModels s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a)
    (hl : ExactLab s b H L) (ev : TypedTruth s b u a E L T)
    (hl' : ExactLab s b H L') (ev' : TypedTruth s b u a E L' T') :
    TypedConditions s b u a E L T ↔ TypedConditions s b u a E L' T' := by
  obtain rfl := ExactLab.unique h hl hl'
  have agree := typed_unique h sy full hl ev ev'
  unfold TypedConditions Shift.TypedTheory
  refine and_congr Iff.rfl ?_
  exact forall_congr' fun w => forall_congr' fun m => forall_congr' fun p =>
    forall_congr' fun q => forall_congr' fun i => forall_congr' fun k =>
      imp_congr_right fun _ => imp_congr_right fun hp => imp_congr_right fun _ =>
        exists_congr fun _ => and_congr Iff.rfl
          (forall_congr' fun _ => forall_congr' fun v => imp_congr_right fun _ =>
            imp_congr_right fun hv => iff_congr Iff.rfl (agree m p q hp v hv.1))

theorem typed_quantifiers (h : CodeModels s) (good : TreeRec.Good s H)
    (sy : Syntax s (store s b) H) (full : FullAssignments s b u a) (E : M) :
    (∃ L T, ExactLab s b H L ∧ TypedTruth s b u a E L T ∧ TypedConditions s b u a E L T) ↔
    (∀ L T, ExactLab s b H L → TypedTruth s b u a E L T → TypedConditions s b u a E L T) := by
  constructor
  · rintro ⟨L,T,hl,ev,cond⟩ L' T' hl' ev'
    exact (typed_invariant h sy full hl ev hl' ev').mp cond
  · intro all
    obtain ⟨L,T,hl,ev⟩ := typedTables h good sy full E
    exact ⟨L,T,hl,ev,all L T hl ev⟩

end ZF.Code

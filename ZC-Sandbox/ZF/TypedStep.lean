import ZF.TypedLabels
import ZF.TruthLocal

/-! Recursion on the annotated formula. The value of a node is a set of
pairs (type environment, valuation). At membership atoms only the two
consecutive links certified by the type environment are used. -/

namespace ZF.Code.TypedBuild
open TreeRec TruthBuild
variable {M : Type} (s : Str M)

def atom (b E m v i j : M) :=
  ∃ k x y, (store s b).ap m i k ∧ s.mem (c s i x) v ∧ s.mem (c s j y) v ∧
    (Shift.read s E (o s) (o s) (o s)).edge k (su s k) x y

def move (b u a v x w : M) :=
  s.mem x u ∧ Push s (store s b) (tables s u (o s) a (o s) (o s)) v x w

def next (b u a E X G m v f : M) : Prop :=
  (∃ i j x y, f = eqF s i j ∧ s.mem (c s i x) v ∧ s.mem (c s j y) v ∧ x = y) ∨
  (∃ i j, f = memF s i j ∧ atom s b E m v i j) ∨
  (∃ p q, f = impF s p q ∧ (prev s X G (c s m v) p → prev s X G (c s m v) q)) ∨
  (∃ k p x w, f = Shift.annEx s k p ∧ move s b u a v x w ∧
    prev s X G (c s (put s k m) w) p)

def rule (b u a E A X G f y : M) : Prop :=
  ∀ z, s.mem z y ↔ s.mem z A ∧ ∃ m v, z = c s m v ∧ next s b u a E X G m v f

def action (w : Nat → M) :=
  rule s (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 2) (w 1) (w 0)

def nextQ : Relation 9 action := by reify_fo

variable {s} {X F G D b u a m E A v : M}

theorem bot (h : CodeModels s) : ¬ next s b u a E X G m v (o s) := by
  rintro (⟨i,j,x,y,hf,_⟩|⟨i,j,hf,_⟩|⟨p,q,hf,_⟩|⟨k,p,x,w,hf,_⟩)
  all_goals exact h.pair_ne_zero _ _ hf.symm

theorem eq (h : CodeModels s) {i j : M} :
    next s b u a E X G m v (eqF s i j) ↔
      ∃ x y, s.mem (c s i x) v ∧ s.mem (c s j y) v ∧ x = y := by
  constructor
  · rintro (⟨l,r,x,y,hf,hx,hy,he⟩|⟨l,r,hf,_⟩|⟨p,q,hf,_⟩|⟨k,p,x,w,hf,_⟩)
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp hf).2
      exact ⟨x,y,hx,hy,he⟩
    · exact (tag_ne h (show 0 ≠ 1 by decide) hf).elim
    · exact (tag_ne h (show 0 ≠ 2 by decide) hf).elim
    · exact (tag_ne h (show 0 ≠ 3 by decide) hf).elim
  · rintro ⟨x,y,hx,hy,he⟩
    exact .inl ⟨i,j,x,y,rfl,hx,hy,he⟩

theorem mem (h : CodeModels s) {i j : M} :
    next s b u a E X G m v (memF s i j) ↔ atom s b E m v i j := by
  constructor
  · rintro (⟨l,r,x,y,hf,_⟩|⟨l,r,hf,ha⟩|⟨p,q,hf,_⟩|⟨k,p,x,w,hf,_⟩)
    · exact (tag_ne h (show 1 ≠ 0 by decide) hf).elim
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp hf).2
      exact ha
    · exact (tag_ne h (show 1 ≠ 2 by decide) hf).elim
    · exact (tag_ne h (show 1 ≠ 3 by decide) hf).elim
  · exact fun ha => .inr (.inl ⟨i,j,rfl,ha⟩)

theorem imp (h : CodeModels s) {p q : M} :
    next s b u a E X G m v (impF s p q) ↔ (prev s X G (c s m v) p → prev s X G (c s m v) q) := by
  constructor
  · rintro (⟨l,r,x,y,hf,_⟩|⟨l,r,hf,_⟩|⟨l,r,hf,ha⟩|⟨k,p,x,w,hf,_⟩)
    · exact (tag_ne h (show 2 ≠ 0 by decide) hf).elim
    · exact (tag_ne h (show 2 ≠ 1 by decide) hf).elim
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp hf).2
      exact ha
    · exact (tag_ne h (show 2 ≠ 3 by decide) hf).elim
  · exact fun ha => .inr (.inr (.inl ⟨p,q,rfl,ha⟩))

theorem ex (h : CodeModels s) {k p : M} :
    next s b u a E X G m v (Shift.annEx s k p) ↔
      ∃ x w, move s b u a v x w ∧ prev s X G (c s (put s k m) w) p := by
  constructor
  · rintro (⟨l,r,x,y,hf,_⟩|⟨l,r,hf,_⟩|⟨l,r,hf,_⟩|⟨j,q,x,w,hf,ha⟩)
    · exact (tag_ne h (show 3 ≠ 0 by decide) hf).elim
    · exact (tag_ne h (show 3 ≠ 1 by decide) hf).elim
    · exact (tag_ne h (show 3 ≠ 2 by decide) hf).elim
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp hf).2
      exact ⟨x,w,ha⟩
  · rintro ⟨x,w,ha⟩
    exact .inr (.inr (.inr ⟨k,p,x,w,rfl,ha⟩))

theorem next_local (h : CodeModels s) (hd : Down s D) (hfg : Agree s F G D)
    {i j : M} (hj : s.mem j D) :
    next s b u a E X F m v (c s i j) ↔ next s b u a E X G m v (c s i j) := by
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
  · exact exists_congr fun p => exists_congr fun q => and_congr_right fun he => by
      obtain ⟨hp,hq⟩ := hd p q (show s.mem (c s p q) D from (h.pair_inj.mp he).2 ▸ hj)
      exact imp_congr (prev_congr hfg _ hp) (prev_congr hfg _ hq)
  · exact exists_congr fun k => exists_congr fun p => exists_congr fun _ =>
      exists_congr fun _ => and_congr_right fun he => by
        have hp := (hd k p (show s.mem (c s k p) D from (h.pair_inj.mp he).2 ▸ hj)).2
        exact and_congr Iff.rfl (prev_congr hfg _ hp)

theorem rule_local (h : CodeModels s) (hd : Down s D) (hfg : Agree s F G D)
    {i j y : M} (hj : s.mem j D) :
    rule s b u a E A X F (c s i j) y ↔ rule s b u a E A X G (c s i j) y :=
  forall_congr' fun _ => iff_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (next_local h hd hfg hj)))

theorem rule_base (h : CodeModels s) {y : M} :
    rule s b u a E A X F (o s) y ↔ rule s b u a E A X G (o s) y :=
  forall_congr' fun _ => iff_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
      (iff_of_false (bot h) (bot h))))

theorem total (h : CodeModels s) (hw : Pwr s A X) (b u a E g f : M) :
    SingleValue (fun y => s.mem y X ∧ rule s b u a E A X g f y) := by
  obtain ⟨y,hy⟩ : ∃ y, ∀ z, s.mem z y ↔ s.mem z A ∧ ∃ m v, z = c s m v ∧ next s b u a E X g m v f := by
    code_sep h
  exact ⟨y,⟨(hw y).mpr (fun v hv => ((hy v).mp hv).1),hy⟩,
    fun z hz => h.ext (fun v => (hz.2 v).trans (hy v).symm)⟩

end ZF.Code.TypedBuild

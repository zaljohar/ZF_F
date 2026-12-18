import ZF.Pack
import ZF.ShiftBase
import ZF.CodeSep

/-!
Internal generation of the types of proof codes. A code is generated
when it belongs to every set closed under the constructor clauses.
Every use of structural induction is an application of this condition to
a specific set in the structure, obtained by first-order Separation.
-/
namespace ZF.Code

def FmInd {M : Type} (s : Str M) (d : Data M) : Prop :=
  ∀ X, s.mem (o s) X →
    (∀ i j, d.num i → d.num j → s.mem (eqF s i j) X) →
    (∀ i j, d.num i → d.num j → s.mem (memF s i j) X) →
    (∀ p q, d.fm p → d.fm q → s.mem p X → s.mem q X → s.mem (impF s p q) X) →
    (∀ p, d.fm p → s.mem p X → s.mem (exF s p) X) →
    ∀ p, d.fm p → s.mem p X

def CtxInd {M : Type} (s : Str M) (d : Data M) : Prop :=
  ∀ X, s.mem (o s) X →
    (∀ p g, d.fm p → d.ctx g → s.mem g X → s.mem (c s p g) X) →
    ∀ g, d.ctx g → s.mem g X

namespace Gen
variable {M : Type} (s : Str M)

def N (i : M) : Prop :=
  ∀ X, s.mem (o s) X → (∀ a, s.mem a X → s.mem (su s a) X) → s.mem i X

def F (p : M) : Prop :=
  ∀ X, s.mem (o s) X →
    (∀ i j, N s i → N s j → s.mem (eqF s i j) X) →
    (∀ i j, N s i → N s j → s.mem (memF s i j) X) →
    (∀ a b, s.mem a X → s.mem b X → s.mem (impF s a b) X) →
    (∀ a, s.mem a X → s.mem (exF s a) X) → s.mem p X

def C (g : M) : Prop :=
  ∀ X, s.mem (o s) X → (∀ p a, F s p → s.mem a X → s.mem (c s p a) X) → s.mem g X

def E (m : M) : Prop :=
  ∀ X, s.mem (o s) X →
    (∀ k a, N s k → s.mem a X → s.mem (put s k a) X) →
    (∀ a, s.mem a X → s.mem (lift s a) X) →
    (∀ i, N s i → s.mem (inst s i) X) →
    (∀ i, N s i → s.mem (delt s i) X) →
    s.mem (rais s) X → s.mem m X

variable {s} {i j k a b m p q g H : M}

theorem n0 (s : Str M) : N s (o s) := fun _ z _ => z
theorem ns (hi : N s i) : N s (su s i) := fun X z r => r _ (hi X z r)
theorem f0 (s : Str M) : F s (o s) := fun _ z _ _ _ _ => z
theorem fe (hi : N s i) (hj : N s j) : F s (eqF s i j) :=
  fun _ _ e _ _ _ => e _ _ hi hj
theorem fr (hi : N s i) (hj : N s j) : F s (memF s i j) :=
  fun _ _ _ r _ _ => r _ _ hi hj
theorem fi (hp : F s p) (hq : F s q) : F s (impF s p q) :=
  fun X z e r f a => f _ _ (hp X z e r f a) (hq X z e r f a)
theorem fx (hp : F s p) : F s (exF s p) :=
  fun X z e r f a => a _ (hp X z e r f a)
theorem c0 (s : Str M) : C s (o s) := fun _ z _ => z
theorem cc (hp : F s p) (hg : C s g) : C s (c s p g) :=
  fun X z r => r _ _ hp (hg X z r)
theorem e0 (s : Str M) : E s (o s) := fun _ z _ _ _ _ _ => z
theorem ep (hk : N s k) (hm : E s m) : E s (put s k m) :=
  fun X z p l i d r => p _ _ hk (hm X z p l i d r)
theorem el (hm : E s m) : E s (lift s m) :=
  fun X z p l i d r => l _ (hm X z p l i d r)
theorem ei (hi : N s i) : E s (inst s i) := fun _ _ _ _ t _ _ => t _ hi
theorem ed (hi : N s i) : E s (delt s i) := fun _ _ _ _ _ t _ => t _ hi
theorem er (s : Str M) : E s (rais s) := fun _ _ _ _ _ _ t => t

abbrev In (s : Str M) (H x : M) := s.mem x H

theorem nn (t : Trees s H) (hi : N s i) : In s H i :=
  hi H t.1 (fun _ h => t.2 _ _ h t.1)

theorem fnB (t : Trees s H) (hp : F s p) : In s H p :=
  hp H t.1
    (fun _ _ hi hj => t.2 _ _ t.1 (t.2 _ _ (nn t hi) (nn t hj)))
    (fun _ _ hi hj => t.2 _ _ (nn t (ns (n0 s))) (t.2 _ _ (nn t hi) (nn t hj)))
    (fun _ _ ha hb => t.2 _ _ (nn t (ns (ns (n0 s)))) (t.2 _ _ ha hb))
    (fun _ ha => t.2 _ _ (nn t (ns (ns (ns (n0 s))))) ha)

theorem cnB (t : Trees s H) (hg : C s g) : In s H g :=
  hg H t.1 (fun _ _ hp ha => t.2 _ _ (fnB t hp) ha)

theorem enB (t : Trees s H) (hm : E s m) : In s H m :=
  hm H t.1 (fun _ _ hk ha => t.2 _ _ t.1 (t.2 _ _ (nn t hk) ha))
    (fun _ ha => t.2 _ _ (nn t (ns (n0 s))) ha)
    (fun _ hi => t.2 _ _ (nn t (ns (ns (n0 s)))) (nn t hi))
    (fun _ hi => t.2 _ _ (nn t (ns (ns (ns (n0 s))))) (nn t hi))
    (t.2 _ _ (nn t (ns (ns (ns (ns (n0 s)))))) t.1)

variable (h : CodeModels s) (t : Trees s H)
include h t

theorem numCases (hi : N s i) :
    i = o s ∨ ∃ j, N s j ∧ i = su s j := by
  have hX : ∃ X, ∀ x, s.mem x X ↔ s.mem x H ∧ N s x ∧
      (x = o s ∨ ∃ j, N s j ∧ x = su s j) := by code_sep h
  obtain ⟨X, hx⟩ := hX
  have z := (hx _).mpr ⟨t.1,n0 s,.inl rfl⟩
  refine ((hx i).mp (hi X z ?_)).2.2
  intro j hj
  have hj' := ((hx _).mp hj).2.1
  exact (hx _).mpr ⟨nn t (ns hj'),ns hj',.inr ⟨j,hj',rfl⟩⟩

theorem ctxCases (hg : C s (c s p g)) : F s p ∧ C s g := by
  have hX : ∃ X, ∀ x, s.mem x X ↔ s.mem x H ∧ C s x ∧
      (x = o s ∨ ∃ q a, F s q ∧ C s a ∧ x = c s q a) := by code_sep h
  obtain ⟨X, hx⟩ := hX
  have z := (hx _).mpr ⟨t.1,c0 s,.inl rfl⟩
  have step : ∀ q a, F s q → s.mem a X → s.mem (c s q a) X := by
    intro q a hq ha
    have ha' := ((hx _).mp ha).2.1
    exact (hx _).mpr ⟨cnB t (cc hq ha'),cc hq ha',.inr ⟨q,a,hq,ha',rfl⟩⟩
  rcases ((hx _).mp (hg X z step)).2.2 with e|⟨q,a,hq,ha,e⟩
  · exact (h.pair_ne_zero _ _ e).elim
  obtain ⟨rfl, rfl⟩ := h.pair_inj.mp e
  exact ⟨hq,ha⟩

theorem fmCases (hp : F s p) :
    p = o s ∨ (∃ i j, N s i ∧ N s j ∧ p = eqF s i j) ∨
    (∃ i j, N s i ∧ N s j ∧ p = memF s i j) ∨
    (∃ a b, F s a ∧ F s b ∧ p = impF s a b) ∨ (∃ a, F s a ∧ p = exF s a) := by
  have hX : ∃ X, ∀ x, s.mem x X ↔ s.mem x H ∧ F s x ∧
      (x = o s ∨ (∃ i j, N s i ∧ N s j ∧ x = eqF s i j) ∨
      (∃ i j, N s i ∧ N s j ∧ x = memF s i j) ∨
      (∃ a b, F s a ∧ F s b ∧ x = impF s a b) ∨ (∃ a, F s a ∧ x = exF s a)) := by
    code_sep h
  obtain ⟨X,hx⟩ := hX
  suffices s.mem p X from ((hx _).mp this).2.2
  apply hp X
  · exact (hx _).mpr ⟨t.1,f0 s,.inl rfl⟩
  · intro i j hi hj
    exact (hx _).mpr ⟨fnB t (fe hi hj),fe hi hj,.inr (.inl ⟨i,j,hi,hj,rfl⟩)⟩
  · intro i j hi hj
    exact (hx _).mpr ⟨fnB t (fr hi hj),fr hi hj,.inr (.inr (.inl ⟨i,j,hi,hj,rfl⟩))⟩
  · intro a b ha hb
    have ha' := ((hx _).mp ha).2.1
    have hb' := ((hx _).mp hb).2.1
    exact (hx _).mpr ⟨fnB t (fi ha' hb'),fi ha' hb',
      .inr (.inr (.inr (.inl ⟨a,b,ha',hb',rfl⟩)))⟩
  · intro a ha
    have ha' := ((hx _).mp ha).2.1
    exact (hx _).mpr ⟨fnB t (fx ha'),fx ha',.inr (.inr (.inr (.inr ⟨a,ha',rfl⟩)))⟩

theorem impCases (hp : F s (impF s p q)) : F s p ∧ F s q := by
  have ha := fmCases h t hp
  simp [impF,eqF,memF,exF,two,one,three,su,c,o,h.pair_inj,
    h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at ha
  exact ha

theorem eqCases (hp : F s (eqF s i j)) : N s i ∧ N s j := by
  have ha := fmCases h t hp
  simp [impF,eqF,memF,exF,two,one,three,su,c,o,h.pair_inj,
    h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at ha
  exact ha

theorem envCases (hm : E s m) :
    m = o s ∨ (∃ k a, N s k ∧ E s a ∧ m = put s k a) ∨
    (∃ a, E s a ∧ m = lift s a) ∨ (∃ i, N s i ∧ m = inst s i) ∨
    (∃ i, N s i ∧ m = delt s i) ∨ m = rais s := by
  have hX : ∃ X, ∀ x, s.mem x X ↔ s.mem x H ∧ E s x ∧
      (x = o s ∨ (∃ k a, N s k ∧ E s a ∧ x = put s k a) ∨
      (∃ a, E s a ∧ x = lift s a) ∨ (∃ i, N s i ∧ x = inst s i) ∨
      (∃ i, N s i ∧ x = delt s i) ∨ x = rais s) := by code_sep h
  obtain ⟨X,hx⟩ := hX
  suffices s.mem m X from ((hx _).mp this).2.2
  apply hm X
  · exact (hx _).mpr ⟨t.1,e0 s,.inl rfl⟩
  · intro k a hk ha
    have ha' := ((hx _).mp ha).2.1
    exact (hx _).mpr ⟨enB t (ep hk ha'),ep hk ha',.inr (.inl ⟨k,a,hk,ha',rfl⟩)⟩
  · intro a ha
    have ha' := ((hx _).mp ha).2.1
    exact (hx _).mpr ⟨enB t (el ha'),el ha',.inr (.inr (.inl ⟨a,ha',rfl⟩))⟩
  · intro i hi
    exact (hx _).mpr ⟨enB t (ei hi),ei hi,.inr (.inr (.inr (.inl ⟨i,hi,rfl⟩)))⟩
  · intro i hi
    exact (hx _).mpr ⟨enB t (ed hi),ed hi,.inr (.inr (.inr (.inr (.inl ⟨i,hi,rfl⟩))))⟩
  · exact (hx _).mpr ⟨enB t (er s),er s,.inr (.inr (.inr (.inr (.inr rfl))))⟩

theorem liftCases (hm : E s (lift s m)) : E s m := by
  have ha := envCases h t hm
  simp [put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
    h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at ha
  exact ha

theorem putCases (hm : E s (put s k m)) : N s k ∧ E s m := by
  have ha := envCases h t hm
  simp [put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
    h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at ha
  exact ha

end Gen
end ZF.Code

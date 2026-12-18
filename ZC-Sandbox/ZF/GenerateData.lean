import ZF.GenerateMap

/-!
Assemble the predicates for internal finite syntax. No satisfaction or
consistency statement appears among the generation clauses. The contextual
relations used only as upper bounds in syntaxRules contain all well-typed
pairs. The semantic construction later supplies its own contextual relations.
-/
namespace ZF.Code.Gen
variable {M : Type} (s : Str M)

def S (m p : M) : Prop :=
  E s m ∧ F s p ∧
  ∀ X,
    (∀ u, E s u → s.mem (c s u (o s)) X) →
    (∀ u i j a, A s u i a → A s u j a → s.mem (c s u (eqF s i j)) X) →
    (∀ u i j a, A s u i a → A s u j (su s a) → s.mem (c s u (memF s i j)) X) →
    (∀ u r q, s.mem (c s u r) X → s.mem (c s u q) X → s.mem (c s u (impF s r q)) X) →
    (∀ u r k, E s u → N s k → s.mem (c s (put s k u) r) X → s.mem (c s u (exF s r)) X) →
    s.mem (c s m p) X

def raw : Data M where
  num := N s
  fm := F s
  ctx := C s
  env := E s
  has p g := F s p ∧ C s g
  sub g a := C s g ∧ C s a
  ap := A s
  ren _ _ _ := False
  rcs _ _ _ := False
  strat := S s
  pr _ _ := False

variable {s} {m p q i j a k H : M}

theorem sob (hm : E s m) : S s m (o s) :=
  ⟨hm,f0 s,fun _ z _ _ _ _ => z _ hm⟩
theorem seq (hi : A s m i a) (hj : A s m j a) : S s m (eqF s i j) :=
  ⟨hi.1.1,fe hi.1.2.1 hj.1.2.1,fun _ _ e _ _ _ => e _ _ _ _ hi hj⟩
theorem smem (hi : A s m i a) (hj : A s m j (su s a)) : S s m (memF s i j) :=
  ⟨hi.1.1,fr hi.1.2.1 hj.1.2.1,fun _ _ _ r _ _ => r _ _ _ _ hi hj⟩
theorem simpF (hp : S s m p) (hq : S s m q) : S s m (impF s p q) :=
  ⟨hp.1,fi hp.2.1 hq.2.1,fun X z e r f b =>
    f _ _ _ (hp.2.2 X z e r f b) (hq.2.2 X z e r f b)⟩
theorem sexF (hm : E s m) (hk : N s k) (hp : S s (put s k m) p) : S s m (exF s p) :=
  ⟨hm,fx hp.2.1,fun X z e r f b => b _ _ _ hm hk (hp.2.2 X z e r f b)⟩

theorem bounded (t : Trees s H) : Bounded s H (raw s) :=
  ⟨fun _ => nn t,fun _ => fnB t,fun _ => cnB t,fun _ => enB t,
    fun _ _ h => ⟨fnB t h.1,cnB t h.2⟩,fun _ _ h => ⟨cnB t h.1,cnB t h.2⟩,
    fun _ _ _ h => ⟨enB t h.1.1,nn t h.1.2.1,nn t h.1.2.2⟩,
    fun _ _ _ h => False.elim h,fun _ _ _ h => False.elim h,
    fun _ _ h => ⟨enB t h.1,fnB t h.2.1⟩,fun _ _ h => False.elim h⟩

theorem sr (s : Str M) : syntaxRules s (raw s) :=
  ⟨n0 s,fun _ => ns,f0 s,fun _ _ => fe,fun _ _ => fr,fun _ _ => fi,fun _ => fx,c0 s,
    fun _ _ => cc,fun _ _ hp hg => ⟨hp,cc hp hg⟩,
    fun _ _ _ hq hp => ⟨hp.1,cc hq hp.2⟩,fun _ hg => ⟨c0 s,hg⟩,
    fun _ _ _ hp hg => ⟨cc hp.1 hg.1,hg.2⟩⟩

theorem erules (s : Str M) : envRules s (raw s) :=
  ⟨e0 s,fun _ _ => ep,fun _ => el,fun _ => ei,fun _ => ed,er s⟩

theorem mr (s : Str M) : mapRules s (raw s) :=
  ⟨fun _ => ap0,fun _ _ => apP0,fun _ _ _ _ => apPS,fun _ => apL0,fun _ _ _ => apLS,
    fun _ => apI0,fun _ _ => apIS,fun _ => apD0,fun _ _ => apDS,fun _ => apR⟩

variable (h : CodeModels s) (t : Trees s H)
include h t

theorem syntax_raw : Syntax s (raw s) H := by
  refine ⟨t,sr s,erules s,mr s,fun _ => nn t,fun _ => fnB t,fun _ => cnB t,fun _ => enB t,
    fun _ => numCases h t,fun _ _ => ctxCases h t,fun _ _ => impCases h t,
    fun _ _ => eqCases h t,fun _ => liftCases h t,fun _ _ _ ha => ha.1,
    ?_,?_,fun _ _ hs => ⟨hs.1,hs.2.1⟩, fun _ => sob,fun _ _ _ _ => seq,fun _ _ _ _ => smem,
    fun _ _ _ => simpF,?_⟩
  · intro m i j k hj hk
    exact (total h t hj.1.1 i hj.1.2.1).unique hj hk
  · intro m i hm hi
    exact (total h t hm i hi).exists
  · intro m p k hk hp
    exact sexF (putCases h t hp.1).2 hk hp

theorem numInd : Shift.NumInd s (raw s) := by
  intro X z ns' i hi
  have hY : ∃ Y, ∀ a, s.mem a Y ↔ s.mem a H ∧ N s a ∧ s.mem a X := by code_sep h
  obtain ⟨Y,hy⟩ := hY
  suffices s.mem i Y from ((hy _).mp this).2.2
  apply hi Y ((hy _).mpr ⟨t.1,n0 s,z⟩)
  intro a ha
  obtain ⟨_,hn,hx⟩ := (hy a).mp ha
  exact (hy _).mpr ⟨nn t (ns hn),ns hn,ns' _ hn hx⟩

theorem fmInd : FmInd s (raw s) := by
  intro X z e r f b p hp
  have hY : ∃ Y, ∀ a, s.mem a Y ↔ s.mem a H ∧ F s a ∧ s.mem a X := by code_sep h
  obtain ⟨Y,hy⟩ := hY
  suffices s.mem p Y from ((hy _).mp this).2.2
  apply hp Y ((hy _).mpr ⟨t.1,f0 s,z⟩)
  · intro i j hi hj
    exact (hy _).mpr ⟨fnB t (fe hi hj),fe hi hj,e _ _ hi hj⟩
  · intro i j hi hj
    exact (hy _).mpr ⟨fnB t (fr hi hj),fr hi hj,r _ _ hi hj⟩
  · intro u v hu hv
    obtain ⟨_,fu,xu⟩ := (hy _).mp hu
    obtain ⟨_,fv,xv⟩ := (hy _).mp hv
    exact (hy _).mpr ⟨fnB t (fi fu fv),fi fu fv,f _ _ fu fv xu xv⟩
  · intro u hu
    obtain ⟨_,fu,xu⟩ := (hy _).mp hu
    exact (hy _).mpr ⟨fnB t (fx fu),fx fu,b _ fu xu⟩

theorem ctxInd : CtxInd s (raw s) := by
  intro X z r g hg
  have hY : ∃ Y, ∀ a, s.mem a Y ↔ s.mem a H ∧ C s a ∧ s.mem a X := by code_sep h
  obtain ⟨Y,hy⟩ := hY
  suffices s.mem g Y from ((hy _).mp this).2.2
  apply hg Y ((hy _).mpr ⟨t.1,c0 s,z⟩)
  intro p a hp ha
  obtain ⟨_,ca,xa⟩ := (hy _).mp ha
  exact (hy _).mpr ⟨cnB t (cc hp ca),cc hp ca,r _ _ hp ca xa⟩

set_option maxHeartbeats 2000000 in
theorem stratInd : Shift.StratInd s (raw s) := by
  intro X z e r f b m p hp
  have hY : ∃ Y, ∀ a, s.mem a Y ↔ s.mem a H ∧
      ∃ u q, a = c s u q ∧ S s u q ∧ s.mem a X := by code_sep h
  obtain ⟨Y,hy⟩ := hY
  have introY {u q} (hu : S s u q) (hx : s.mem (c s u q) X) : s.mem (c s u q) Y :=
    (hy _).mpr ⟨t.2 _ _ (enB t hu.1) (fnB t hu.2.1),u,q,rfl,hu,hx⟩
  have elimY {u q} (hu : s.mem (c s u q) Y) : S s u q ∧ s.mem (c s u q) X := by
    obtain ⟨_,u',q',he,hs,hx⟩ := (hy _).mp hu
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp he
    exact ⟨hs,hx⟩
  suffices s.mem (c s m p) Y from (elimY this).2
  apply hp.2.2 Y
  · intro u hu
    exact introY (sob hu) (z _ hu)
  · intro u i j a hi hj
    exact introY (seq hi hj) (e _ _ _ _ hi hj)
  · intro u i j a hi hj
    exact introY (smem hi hj) (r _ _ _ _ hi hj)
  · intro u q v hq hv
    obtain ⟨sq,xq⟩ := elimY hq
    obtain ⟨sv,xv⟩ := elimY hv
    exact introY (simpF sq sv) (f _ _ _ sq sv xq xv)
  · intro u q k hu hk hq
    obtain ⟨sq,xq⟩ := elimY hq
    exact introY (sexF hu hk sq) (b _ _ _ hu hk sq xq)

end ZF.Code.Gen

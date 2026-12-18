import ZF.ShiftBase

/-! Internal induction on powers of the shift. -/
namespace ZF.Code.Shift

theorem codeSeparate {M : Type} {s : Str M} (h : CodeModels s)
    {n : Nat} {P : {X : Type} → Str X → (Nat → X) → Prop}
    (q : Relation n P) (A : M) (v : Nat → M) :
    ∃ B, ∀ x, s.mem x B ↔ s.mem x A ∧ P s (Function.update v 0 x) := by
  obtain ⟨B,hB⟩ := h.sep A q.form v
  exact ⟨B,fun x => (hB x).trans (and_congr_right fun _ => q.correct s _)⟩

variable {M : Type} {s : Str M} {d : Data M} {e : Sem M} {t : Typed M} {H : M}

theorem nz (h : Syntax s d H) : d.num (o s) := h.2.1.1
theorem ns (h : Syntax s d H) {i : M} (hi : d.num i) : d.num (su s i) := h.2.1.2.1 _ hi
theorem app (h : Syntax s d H) {m i k : M} (ha : d.ap m i k) :
    d.env m ∧ d.num i ∧ d.num k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ha',_⟩ := h
  exact ha' _ _ _ ha

theorem ap_unique (h : Syntax s d H) {m i k k' : M} (ha : d.ap m i k) (hb : d.ap m i k') :
    k = k' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ := h
  exact hu _ _ _ _ ha hb

theorem ap_total (h : Syntax s d H) {m i : M} (hm : d.env m) (hi : d.num i) :
    ∃ k, d.ap m i k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := h
  exact ht _ _ hm hi

theorem type_ok (h : Syntax s d H) {m p : M} (ha : d.strat m p) : d.env m ∧ d.fm p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ho,_⟩ := h
  exact ho _ _ ha

def At (s : Str M) (e : Sem M) (t : Typed M) (k : M) : Prop :=
  Bij e t k ∧
  ∀ x y a b, e.obj x → e.obj y → e.obj a → e.obj b →
    t.pow k x a → t.pow (su s k) y b →
    (t.edge k (su s k) a b ↔ e.rel x y)

theorem base (hp : Powers s d e t) (hl : Links s d e t) : At s e t (o s) := by
  have z := hp.2.1
  refine ⟨⟨fun x hx => ⟨x,hx,(z x x hx hx).mpr rfl⟩,
    fun x hx => ⟨x,hx,(z x x hx hx).mpr rfl⟩,?_,?_⟩,?_⟩
  · intro x a b hx ha hb qa qb
    exact ((z _ _ hx ha).mp qa).symm.trans ((z _ _ hx hb).mp qb)
  · intro x y a hx hy ha qx qy
    exact ((z _ _ hx ha).mp qx).trans ((z _ _ hy ha).mp qy).symm
  · intro x y a b hx hy ha hb qa qb
    have eqa := (z _ _ hx ha).mp qa
    subst a
    exact (hl.2 x y b hx hy hb qb).symm

theorem step (hs : Syntax s d H) (hp : Powers s d e t) (hl : Links s d e t)
    {k : M} (hk : d.num k) (ih : At s e t k) : At s e t (su s k) := by
  have oneB := hp.1
  have kB := ih.1
  have recu := hp.2.2 k
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,ha,qa⟩ := kB.1 _ hx
    obtain ⟨b,hb,qb⟩ := oneB.1 _ ha
    exact ⟨b,hb,(recu _ _ hk hx hb).mpr ⟨a,ha,qa,qb⟩⟩
  · intro b hb
    obtain ⟨a,ha,qa⟩ := oneB.2.1 _ hb
    obtain ⟨x,hx,qx⟩ := kB.2.1 _ ha
    exact ⟨x,hx,(recu _ _ hk hx hb).mpr ⟨a,ha,qx,qa⟩⟩
  · intro x b b' hx hb hb' q q'
    obtain ⟨a,ha,qa,qb⟩ := (recu _ _ hk hx hb).mp q
    obtain ⟨a',ha',qa',qb'⟩ := (recu _ _ hk hx hb').mp q'
    have hh := kB.2.2.1 _ _ _ hx ha ha' qa qa'
    subst a'
    exact oneB.2.2.1 _ _ _ ha hb hb' qb qb'
  · intro x y b hx hy hb q q'
    obtain ⟨a,ha,qa,qb⟩ := (recu _ _ hk hx hb).mp q
    obtain ⟨a',ha',qa',qb'⟩ := (recu _ _ hk hy hb).mp q'
    have hh := oneB.2.2.2 _ _ _ ha ha' hb qb qb'
    subst a'
    exact kB.2.2.2 _ _ _ hx hy ha qa qa'
  · intro x y a b hx hy ha hb qa qb
    obtain ⟨a',ha',qx,qf⟩ := (recu _ _ hk hx ha).mp qa
    obtain ⟨b',hb',qy,qg⟩ := (hp.2.2 _ _ _ (ns hs hk) hy hb).mp qb
    exact (hl.1 _ _ _ _ _ _ hk (ns hs hk) ha' hb' ha hb qf qg).trans
      (ih.2 _ _ _ _ hx hy ha' hb' qx qy)

def atPred (s : Str M) (v : Nat → M) :=
  At s (tables s (v 1) (v 2) (v 3) (v 4) (v 5))
    (read s (v 6) (v 7) (v 8) (v 9)) (v 0)

def atForm : Relation 10 atPred := by reify_fo

def slots (u r a t l E F L T b : M) : Nat → M
  | 1 => u
  | 2 => r
  | 3 => a
  | 4 => t
  | 5 => l
  | 6 => E
  | 7 => F
  | 8 => L
  | 9 => T
  | _ => b

/-- ZC Separation supplies the induction instance. No induction on the
    external Lean naturals is used to cover the model's natural numbers. -/
theorem powers_all (z : CodeModels s) {u r a t l E F L T : M}
    (hs : Syntax s d H) (hi : NumInd s d)
    (hp : Powers s d (tables s u r a t l) (read s E F L T))
    (hl : Links s d (tables s u r a t l) (read s E F L T)) :
    ∀ k, d.num k → At s (tables s u r a t l) (read s E F L T) k := by
  obtain ⟨X,hX⟩ := codeSeparate z atForm H (slots u r a t l E F L T (o s))
  have hx : ∀ k, s.mem k X ↔ s.mem k H ∧ At s (tables s u r a t l) (read s E F L T) k := hX
  have hH := hs.2.2.2.2.1
  have h0 := (hx _).mpr ⟨hH _ (nz hs),base hp hl⟩
  have hsuc : ∀ i, d.num i → s.mem i X → s.mem (su s i) X := by
    intro i hn hm
    exact (hx _).mpr ⟨hH _ (ns hs hn),step hs hp hl hn ((hx i).mp hm).2⟩
  exact fun k hk => ((hx k).mp (hi X h0 hsuc k hk)).2

end ZF.Code.Shift

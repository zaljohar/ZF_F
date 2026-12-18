import ZF.GenerateBase

/-!
The internal substitution graph is the least relation on admissible
triples containing the ten map rules. Immediate inversion is proved by
Separation, and totality and functionality by internal environment induction.
-/
namespace ZF.Code.Gen
variable {M : Type} (s : Str M)

def Args (m i j : M) := E s m ∧ N s i ∧ N s j

def Step (R : M → M → M → Prop) (m i j : M) : Prop :=
  (m = o s ∧ j = o s) ∨
  (∃ k r, m = put s k r ∧ i = o s ∧ j = k) ∨
  (∃ k r a, m = put s k r ∧ i = su s a ∧ R r a j) ∨
  (∃ r, m = lift s r ∧ i = o s ∧ j = o s) ∨
  (∃ r a b, m = lift s r ∧ i = su s a ∧ j = su s b ∧ R r a b) ∨
  (∃ k, m = inst s k ∧ i = o s ∧ j = k) ∨
  (∃ k a, m = inst s k ∧ i = su s a ∧ j = a) ∨
  (∃ k, m = delt s k ∧ i = k ∧ j = o s) ∨
  (∃ k, m = delt s k ∧ i ≠ k ∧ j = su s (su s i)) ∨
  (m = rais s ∧ j = su s i)

def Read (X m i j : M) : Prop := s.mem (c s m (c s i j)) X

def A (m i j : M) : Prop :=
  Args s m i j ∧
    ∀ X, (∀ r a b, Args s r a b → Step s (Read s X) r a b → Read s X r a b) →
      Read s X m i j

variable {s} {m i j k a b H : M}

theorem stepMono {P Q : M → M → M → Prop}
    (pq : ∀ r x y, P r x y → Q r x y) (hp : Step s P m i j) : Step s Q m i j := by
  rcases hp with z | p | ⟨k,r,a,he,hi,hr⟩ | l | ⟨r,a,b,he,hi,hj,hr⟩ | rest
  · exact .inl z
  · exact .inr (.inl p)
  · exact .inr (.inr (.inl ⟨k,r,a,he,hi,pq _ _ _ hr⟩))
  · exact .inr (.inr (.inr (.inl l)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨r,a,b,he,hi,hj,pq _ _ _ hr⟩))))
  · exact .inr (.inr (.inr (.inr (.inr rest))))

theorem intoA (arg : Args s m i j) (ha : Step s (A s) m i j) : A s m i j :=
  ⟨arg,fun X cl => cl _ _ _ arg (stepMono (fun _ _ _ h => h.2 X cl) ha)⟩

theorem ap0 (hi : N s i) : A s (o s) i (o s) :=
  intoA ⟨e0 s,hi,n0 s⟩ (.inl ⟨rfl,rfl⟩)
theorem apP0 (hk : N s k) (hm : E s m) : A s (put s k m) (o s) k :=
  intoA ⟨ep hk hm,n0 s,hk⟩ (.inr (.inl ⟨k,m,rfl,rfl,rfl⟩))
theorem apPS (hk : N s k) (ha : A s m i j) : A s (put s k m) (su s i) j :=
  intoA ⟨ep hk ha.1.1,ns ha.1.2.1,ha.1.2.2⟩ (.inr (.inr (.inl ⟨k,m,i,rfl,rfl,ha⟩)))
theorem apL0 (hm : E s m) : A s (lift s m) (o s) (o s) :=
  intoA ⟨el hm,n0 s,n0 s⟩ (.inr (.inr (.inr (.inl ⟨m,rfl,rfl,rfl⟩))))
theorem apLS (ha : A s m i j) : A s (lift s m) (su s i) (su s j) :=
  intoA ⟨el ha.1.1,ns ha.1.2.1,ns ha.1.2.2⟩
    (.inr (.inr (.inr (.inr (.inl ⟨m,i,j,rfl,rfl,rfl,ha⟩)))))
theorem apI0 (hi : N s i) : A s (inst s i) (o s) i :=
  intoA ⟨ei hi,n0 s,hi⟩ (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,rfl,rfl,rfl⟩))))))
theorem apIS (hi : N s i) (hj : N s j) : A s (inst s i) (su s j) j :=
  intoA ⟨ei hi,ns hj,hj⟩ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j,rfl,rfl,rfl⟩)))))))
theorem apD0 (hi : N s i) : A s (delt s i) i (o s) :=
  intoA ⟨ed hi,hi,n0 s⟩ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,rfl,rfl,rfl⟩))))))))
theorem apDS (hi : N s i) (hj : N s j) (hne : j ≠ i) : A s (delt s i) j (su s (su s j)) :=
  intoA ⟨ed hi,hj,ns (ns hj)⟩
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,rfl,hne,rfl⟩)))))))))
theorem apR (hi : N s i) : A s (rais s) i (su s i) :=
  intoA ⟨er s,hi,ns hi⟩ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))))))))

variable (h : CodeModels s) (t : Trees s H)
include h t

set_option maxHeartbeats 1000000 in
theorem fromA (ha : A s m i j) : Step s (A s) m i j := by
  have hX : ∃ X, ∀ x, s.mem x X ↔ s.mem x H ∧
      ∃ r a b, x = c s r (c s a b) ∧ Args s r a b ∧ Step s (A s) r a b := by
    code_sep h
  obtain ⟨X,hx⟩ := hX
  have elim (r a b : M) (hr : Read s X r a b) : Args s r a b ∧ Step s (A s) r a b := by
    obtain ⟨_,r',a',b',he,hg⟩ := (hx _).mp hr
    obtain ⟨rfl,he'⟩ := h.pair_inj.mp he
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp he'
    exact hg
  suffices Read s X m i j from (elim _ _ _ this).2
  apply ha.2 X
  intro r a b hg hs
  have hm := t.2 _ _ (enB t hg.1) (t.2 _ _ (nn t hg.2.1) (nn t hg.2.2))
  exact (hx _).mpr ⟨hm,r,a,b,rfl,hg,
    stepMono (fun u v w hu => (elim u v w hu).elim intoA) hs⟩


def Total (s : Str M) (m : M) := ∀ i, N s i → SingleValue (fun j => A s m i j)

set_option maxHeartbeats 1000000 in
theorem total (hm : E s m) : Total s m := by
  have hX : ∃ X, ∀ r, s.mem r X ↔ s.mem r H ∧ E s r ∧
      ∀ i, N s i → ∃ j, A s r i j ∧ ∀ k, A s r i k → k = j := by code_sep h
  obtain ⟨X,hx⟩ := hX
  have introX {r} (hr : E s r) (ht : Total s r) : s.mem r X :=
    (hx _).mpr ⟨enB t hr,hr,ht⟩
  have elimX {r} (hr : s.mem r X) : E s r ∧ Total s r := ((hx _).mp hr).2
  suffices s.mem m X from (elimX this).2
  apply hm X
  · apply introX (e0 s)
    intro i hi
    refine ⟨_,ap0 hi,fun j hj => ?_⟩
    have u := fromA h t hj
    simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,
      Ne.symm (h.pair_ne_zero _ _)] at u
    exact u
  · intro k r hk hr
    obtain ⟨hr,ht⟩ := elimX hr
    apply introX (ep hk hr)
    intro i hi
    rcases numCases h t hi with rfl|⟨a,ha,rfl⟩
    · refine ⟨_,apP0 hk hr,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      exact u
    · obtain ⟨b,hb,ub⟩ := ht a ha
      refine ⟨_,apPS hk hb,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      obtain ⟨_,_,⟨rfl,rfl⟩,ha⟩ := u
      exact ub _ ha
  · intro r hr
    obtain ⟨hr,ht⟩ := elimX hr
    apply introX (el hr)
    intro i hi
    rcases numCases h t hi with rfl|⟨a,ha,rfl⟩
    · refine ⟨_,apL0 hr,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      exact u
    · obtain ⟨b,hb,ub⟩ := ht a ha
      refine ⟨_,apLS hb,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      obtain ⟨k,rfl,hk⟩ := u
      exact congrArg (su s) (ub _ hk)
  · intro r hr
    apply introX (ei hr)
    intro i hi
    rcases numCases h t hi with rfl|⟨a,ha,rfl⟩
    · refine ⟨_,apI0 hr,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      exact u
    · refine ⟨_,apIS hr ha,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      exact u
  · intro r hr
    apply introX (ed hr)
    intro i hi
    by_cases hir : i = r
    · subst i
      refine ⟨_,apD0 hr,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      exact u
    · refine ⟨_,apDS hr hi hir,fun j hj => ?_⟩
      have u := fromA h t hj
      simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
        h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
      exact (u.resolve_left (fun e => hir e.1)).2
  · apply introX (er s)
    intro i hi
    refine ⟨_,apR hi,fun j hj => ?_⟩
    have u := fromA h t hj
    simp [Step, put,lift,inst,delt,rais,one,two,three,four,su,c,o,h.pair_inj,
      h.pair_ne_zero,Ne.symm (h.pair_ne_zero _ _)] at u
    exact u

end ZF.Code.Gen

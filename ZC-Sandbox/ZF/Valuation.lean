import ZF.Interface

/-! Arithmetic on the indices here is internal. The case split uses the
predecessor property of a syntax table, without induction on external ℕ. -/
namespace ZF.Code

variable {M : Type} {s : Str M} {d : Data M} {e : Sem M} {H : M}

private theorem agree_at {v w i x : M} (asgn : Assignments s d e)
    (hv : e.val v) (hw : e.val w) (hi : d.num i)
    (hx : e.get v i x) (hy : e.get w i x) (y : M) : e.get v i y ↔ e.get w i y := by
  have uniq := asgn.2.2.2.1
  constructor
  · intro h
    rw [uniq v _ _ _ hv hi h hx]
    exact hy
  · intro h
    rw [uniq w _ _ _ hw hi h hy]
    exact hx

/-- Lifting a renaming through a binder preserves a common head and acts
on the old assignment at the successor indices. -/
theorem pull_up (sy : Syntax s d H) (asgn : Assignments s d e) {m v w x a b : M}
    (hm : d.env m) (_hv : e.val v) (hw : Pull d e m v w) (_hx : e.obj x)
    (ha : Push s d e v x a) (hb : Push s d e w x b) : Pull d e (lift s m) a b := by
  obtain ⟨_,syn,_,maps,_,_,_,_,casesN,_,_,_,_,typed,uniq,total,_⟩ := sy
  obtain ⟨_,_,_,lift0,liftS,_⟩ := maps
  refine ⟨hb.1,fun i j y hij => ?_⟩
  rcases casesN i (typed _ _ _ hij).2.1 with rfl | ⟨k,hk,rfl⟩
  · rw [uniq _ _ _ _ hij (lift0 _ hm)]
    exact agree_at asgn hb.1 ha.1 syn.1 hb.2.1 ha.2.1 y
  · obtain ⟨l,hkl⟩ := total m k hm hk
    rw [uniq _ _ _ _ hij (liftS m k l hkl)]
    exact (hb.2.2 k y hk).trans
      ((hw.2 k l y hkl).trans (ha.2.2 l y (typed _ _ _ hkl).2.2).symm)

/-- Opening the innermost binder uses the old value at index i. -/
theorem pull_inst (sy : Syntax s d H) (asgn : Assignments s d e) {v i x w : M}
    (hv : e.val v) (hi : d.num i) (hx : e.get v i x)
    (hw : Push s d e v x w) : Pull d e (inst s i) v w := by
  obtain ⟨_,syn,_,maps,_,_,_,_,casesN,_,_,_,_,typed,uniq,_⟩ := sy
  obtain ⟨_,_,_,_,_,inst0,instS,_⟩ := maps
  refine ⟨hw.1,fun j k y hjk => ?_⟩
  rcases casesN j (typed _ _ _ hjk).2.1 with rfl | ⟨l,hl,rfl⟩
  · rw [uniq _ _ _ _ hjk (inst0 i hi)]
    have uniqGet := asgn.2.2.2.1
    constructor
    · intro hy
      rw [uniqGet w _ _ _ hw.1 syn.1 hy hw.2.1]
      exact hx
    · intro hy
      rw [uniqGet v _ _ _ hv hi hy hx]
      exact hw.2.1
  · rw [uniq _ _ _ _ hjk (instS i l hi hl)]
    exact hw.2.2 l y hl

/-- Raising free indices discards the fresh head. -/
theorem pull_raise (sy : Syntax s d H) (_asgn : Assignments s d e) {v x w : M}
    (hv : e.val v) (hw : Push s d e v x w) : Pull d e (rais s) w v := by
  obtain ⟨_,_,_,maps,_,_,_,_,_,_,_,_,_,typed,uniq,_⟩ := sy
  obtain ⟨_,_,_,_,_,_,_,_,_,raise⟩ := maps
  refine ⟨hv,fun i j y hij => ?_⟩
  have hi := (typed _ _ _ hij).2.1
  rw [uniq _ _ _ _ hij (raise i hi)]
  exact (hw.2.2 i y hi).symm

/-- The two binders in a comprehension formula insert the witness first
and the tested element second. Pullback by delta is exactly the intended
update in the original assignment. -/
theorem pull_delt (sy : Syntax s d H) {v a b x y w i : M}
    (hi : d.num i) (ha : Push s d e v y a) (hb : Push s d e a x b)
    (hw : Pull d e (delt s i) b w) : Upd d e v i x w := by
  obtain ⟨_,syn,_,maps,_⟩ := sy
  obtain ⟨_,_,_,_,_,_,_,delta0,deltaS,_⟩ := maps
  refine ⟨hw.1,(hw.2 _ _ _ (delta0 i hi)).mpr hb.2.1,fun j z hj hne => ?_⟩
  exact (hw.2 _ _ _ (deltaS i j hi hj hne)).trans
    ((hb.2.2 _ z (syn.2.1 j hj)).trans (ha.2.2 j z hj))

end ZF.Code

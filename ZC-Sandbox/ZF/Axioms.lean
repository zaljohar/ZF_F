import ZF.Interface

/-! Internal truth of the two nonlogical NF rules.

The variables, formula codes, substitutions and valuations range over the
domain of the ambient structure. In particular this argument never assumes
that its variable indices are standard natural numbers.
-/
namespace ZF.Code

variable {M : Type} {s : Str M} {d : Data M} {e : Sem M}
variable {p q v : M}

private theorem fmImp (hy : syntaxRules s d) (hp : d.fm p) (hq : d.fm q) :
    d.fm (impF s p q) := hy.2.2.2.2.2.1 _ _ hp hq
private theorem fmEx (hy : syntaxRules s d) (hp : d.fm p) :
    d.fm (exF s p) := hy.2.2.2.2.2.2.1 _ hp
private theorem fmNeg (hy : syntaxRules s d) (hp : d.fm p) :
    d.fm (negF s p) := fmImp hy hp hy.2.2.1
private theorem fmAll (hy : syntaxRules s d) (hp : d.fm p) :
    d.fm (allF s p) := fmNeg hy (fmEx hy (fmNeg hy hp))
private theorem fmAnd (hy : syntaxRules s d) (hp : d.fm p) (hq : d.fm q) :
    d.fm (andF s p q) := fmNeg hy (fmImp hy hp (fmNeg hy hq))
private theorem fmIff (hy : syntaxRules s d) (hp : d.fm p) (hq : d.fm q) :
    d.fm (iffF s p q) := fmAnd hy (fmImp hy hp hq) (fmImp hy hq hp)

theorem fm_ext (hy : syntaxRules s d) : d.fm (extF s) := by
  have h0 := hy.1
  have h1 : d.num (one s) := hy.2.1 _ h0
  have h2 : d.num (two s) := hy.2.1 _ h1
  have he := hy.2.2.2.1 _ _ h1 h0
  have hm := hy.2.2.2.2.1
  exact fmAll hy (fmAll hy (fmImp hy
    (fmAll hy (fmIff hy (hm _ _ h0 h2) (hm _ _ h0 h1))) he))

theorem fm_comp (hy : syntaxRules s d) {q : M} (hq : d.fm q) :
    d.fm (compF s q) := by
  have h0 := hy.1
  have h1 : d.num (one s) := hy.2.1 _ h0
  exact fmEx hy (fmAll hy (fmIff hy (hy.2.2.2.2.1 _ _ h0 h1) hq))

private theorem satNeg (hy : syntaxRules s d) (tr : Truth s d e)
    (hv : e.val v) (hp : d.fm p) : e.sat v (negF s p) ↔ ¬ e.sat v p := by
  rw [negF, tr.2.2.2.1 _ _ _ hv hp hy.2.2.1]
  exact ⟨fun h a => tr.1 _ hv (h a), fun h a => (h a).elim⟩

private theorem satAnd (hy : syntaxRules s d) (tr : Truth s d e)
    (hv : e.val v) (hp : d.fm p) (hq : d.fm q) :
    e.sat v (andF s p q) ↔ e.sat v p ∧ e.sat v q := by
  rw [andF, satNeg hy tr hv (fmImp hy hp (fmNeg hy hq)),
      tr.2.2.2.1 _ _ _ hv hp (fmNeg hy hq), satNeg hy tr hv hq]
  simp

private theorem satIff (hy : syntaxRules s d) (tr : Truth s d e)
    (hv : e.val v) (hp : d.fm p) (hq : d.fm q) :
    e.sat v (iffF s p q) ↔ (e.sat v p ↔ e.sat v q) := by
  rw [iffF, satAnd hy tr hv (fmImp hy hp hq) (fmImp hy hq hp),
      tr.2.2.2.1 _ _ _ hv hp hq, tr.2.2.2.1 _ _ _ hv hq hp]
  exact iff_iff_implies_and_implies.symm

private theorem satAll (hy : syntaxRules s d) (tr : Truth s d e)
    (hv : e.val v) (hp : d.fm p) :
    e.sat v (allF s p) ↔ ∀ x w, e.obj x → Push s d e v x w → e.sat w p := by
  rw [allF, satNeg hy tr hv (fmEx hy (fmNeg hy hp)),
      tr.2.2.2.2.1 _ _ hv (fmNeg hy hp)]
  constructor
  · intro h x w hx hw
    exact Classical.byContradiction fun hn =>
      h ⟨x,w,hx,hw,(satNeg hy tr hw.1 hp).mpr hn⟩
  · rintro h ⟨x,w,hx,hw,hn⟩
    exact (satNeg hy tr hw.1 hp).mp hn (h _ _ hx hw)

/-- The two outer binders choose y and z. In the antecedent, after
pushing x, their indices are 2 and 1 respectively. -/
theorem sat_ext {H : M} (sy : Syntax s d H) (asgn : Assignments s d e)
    (tr : Truth s d e) (nf : NFconditions d e) {v : M} (hv : e.val v) :
    e.sat v (extF s) := by
  have hy := sy.2.1
  have h0 := hy.1
  have h1 : d.num (one s) := hy.2.1 _ h0
  have h2 : d.num (two s) := hy.2.1 _ h1
  have he := hy.2.2.2.1 _ _ h1 h0
  have hm := hy.2.2.2.2.1
  have hf := fmIff hy (hm _ _ h0 h2) (hm _ _ h0 h1)
  have hi := fmImp hy (fmAll hy hf) he
  apply (satAll hy tr hv (fmAll hy hi)).mpr
  intro y vy oy py
  apply (satAll hy tr py.1 hi).mpr
  intro z vz oz pz
  apply (tr.2.2.2.1 _ _ _ pz.1 (fmAll hy hf) he).mpr
  intro hall
  have gy : e.get vz (one s) y := (pz.2.2 _ _ h0).mpr py.2.1
  apply (tr.2.1 _ _ _ _ _ pz.1 h1 h0 gy pz.2.1).mpr
  apply nf.1 _ _ oy oz
  intro x ox
  obtain ⟨vx,px⟩ := asgn.2.2.2.2.2.1 vz x pz.1 ox
  have hvx := (satAll hy tr pz.1 hf).mp hall _ _ ox px
  have iff0 := (satIff hy tr px.1 (hm _ _ h0 h2) (hm _ _ h0 h1)).mp hvx
  have gy' : e.get vx (two s) y := (px.2.2 _ _ h1).mpr gy
  have gz' : e.get vx (one s) z := (px.2.2 _ _ h0).mpr pz.2.1
  exact (tr.2.2.1 _ _ _ _ _ px.1 h0 h2 px.2.1 gy').symm.trans
    (iff0.trans (tr.2.2.1 _ _ _ _ _ px.1 h0 h1 px.2.1 gz'))

/-- After pushing y then x, the comprehension substitution recovers the
original assignment with slot i updated to x. The witness y is fresh. -/
theorem sat_comp {H : M} (sy : Syntax s d H) (asgn : Assignments s d e)
    (tr : Truth s d e) (nf : NFconditions d e) {v m p i q : M}
    (hv : e.val v) (hs : d.strat m p) (hi : d.num i) (hq : d.fm q)
    (he : ∀ v w, e.val v → Pull d e (delt s i) v w → (e.sat v q ↔ e.sat w p)) :
    e.sat v (compF s q) := by
  have hy := sy.2.1
  have h0 := hy.1
  have h1 : d.num (one s) := hy.2.1 _ h0
  have hm := hy.2.2.2.2.1 _ _ h0 h1
  have hf := fmIff hy hm hq
  obtain ⟨y,oy,hyc⟩ := nf.2 v m p i hv hs hi
  obtain ⟨vy,py⟩ := asgn.2.2.2.2.2.1 v y hv oy
  apply (tr.2.2.2.2.1 _ _ hv (fmAll hy hf)).mpr
  refine ⟨y,vy,oy,py,(satAll hy tr py.1 hf).mpr ?_⟩
  intro x vx ox px
  apply (satIff hy tr px.1 hm hq).mpr
  have gy : e.get vx (one s) y := (px.2.2 _ _ h0).mpr py.2.1
  rw [tr.2.2.1 _ _ _ _ _ px.1 h0 h1 px.2.1 gy]
  have hd : d.env (delt s i) := sy.2.2.1.2.2.2.2.1 i hi
  obtain ⟨w,pw⟩ := asgn.2.2.2.2.2.2 _ _ hd px.1
  have maps := sy.2.2.2.1
  have hid : d.ap (delt s i) i (o s) := maps.2.2.2.2.2.2.2.1 _ hi
  have hu : Upd d e v i x w := by
    refine ⟨pw.1,(pw.2 _ _ _ hid).mpr px.2.1,?_⟩
    intro j z hj hji
    have hδ := maps.2.2.2.2.2.2.2.2.1 i j hi hj hji
    exact (pw.2 _ _ z hδ).trans
      ((px.2.2 _ z (hy.2.1 j hj)).trans (py.2.2 _ z hj))
  exact (hyc x w ox hu).trans (he vx w px.1 pw).symm

end ZF.Code

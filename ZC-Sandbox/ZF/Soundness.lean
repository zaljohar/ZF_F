import ZF.Axioms
import ZF.Transport
import ZF.Quote
import ZF.Statements
import ZF.Proof

/-! Soundness of the coded NF deduction rules in arbitrary models of ZC.
 The argument constructs an internal set of valid sequents by a single
 first-order Separation instance. It never inducts on an external list. -/
namespace ZF.Code
variable {M : Type} {s : Str M} {d : Data M} {e : Sem M} {H : M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem inv_proof (sy : Syntax s d H) (asgn : Assignments s d e)
    (tr : Truth s d e) (nf : NFconditions d e) :
    proofRules s (invariantData d e) := by
  obtain ⟨_,syn,_,_,_,_,_,_,_,uncons,unimp,uneq,_⟩ := id sy
  obtain ⟨_,_,b,eq,_,im,ex,_,_,_⟩ := id syn
  obtain ⟨_,get,typed,_,_,push,pull⟩ := id asgn
  obtain ⟨no,eqv,_,iv,xv,_,add⟩ := id tr
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p g hp
    exact ⟨hp.2.1, hp.1, hp.2.2⟩
  · intro g h p gh hp
    exact ⟨gh.2.1,hp.2.1,fun v hv vh => hp.2.2 v hv (gh.2.2 v hv vh)⟩
  · intro m g h p q gp gh pq
    refine ⟨gh.2.2.1,pq.2.2.1,fun v hv vh => ?_⟩
    obtain ⟨w,hw⟩ := pull m v gh.1 hv
    exact (pq.2.2.2 v w hv hw).mpr (gp.2.2 w hw.1 ((gh.2.2.2 v w hv hw).mp vh))
  · intro g p q hp hq
    refine ⟨hp.1,hq.2.1,fun v hv vg => ?_⟩
    exact hq.2.2 v hv ((add v p g hv hp.2.1 hp.1).mpr ⟨hp.2.2 v hv vg,vg⟩)
  · intro g p fp hg
    exact ⟨hg.1,fp,fun v hv vg => False.elim (no v hv (hg.2.2 v hv vg))⟩
  · intro g p h
    obtain ⟨fn,cg⟩ := uncons (negF s p) g h.1
    have fp := (unimp p (o s) fn).1
    refine ⟨cg,fp,fun v hv vg => ?_⟩
    apply Classical.byContradiction
    intro hn
    have vn := (iv v p (o s) hv fp b).mpr (fun vp => False.elim (hn vp))
    exact no v hv (h.2.2 v hv ((add v _ _ hv fn cg).mpr ⟨vn,vg⟩))
  · intro g p q h
    obtain ⟨fp,cg⟩ := uncons p g h.1
    have fq := h.2.1
    refine ⟨cg,im p q fp fq, fun v hv vg => (iv v p q hv fp fq).mpr fun vp => ?_⟩
    exact h.2.2 v hv ((add v p g hv fp cg).mpr ⟨vp,vg⟩)
  · intro g p q h hp
    obtain ⟨fp,fq⟩ := unimp p q h.2.1
    exact ⟨h.1,fq,fun v hv vg => (iv v p q hv fp fq).mp (h.2.2 v hv vg) (hp.2.2 v hv vg)⟩
  · intro g p i a hi pa ga
    have fp := pa.2.1
    refine ⟨ga.1,ex p fp,fun v hv vg => ?_⟩
    obtain ⟨x,hx⟩ := get v i hv hi
    have ox := typed v i x hv hi hx
    obtain ⟨w,hw⟩ := push v x hv ox
    exact (xv v p hv fp).mpr ⟨x,w,ox,hw,
      (pa.2.2.2 v w hv (pull_inst sy asgn hv hi hx hw)).mp (ga.2.2 v hv vg)⟩
  · intro g h p q l gp gh ql hl
    obtain ⟨fp,ch⟩ := uncons p h hl.1
    refine ⟨gp.1,ql.2.1,fun v hv vg => ?_⟩
    obtain ⟨x,w,_,hw,wp⟩ := (xv v p hv fp).mp (gp.2.2 v hv vg)
    have raise := pull_raise sy asgn hv hw
    have wh := (gh.2.2.2 w v hw.1 raise).mpr vg
    exact (ql.2.2.2 w v hw.1 raise).mp
      (hl.2.2 w hw.1 ((add w p h hw.1 fp ch).mpr ⟨wp,wh⟩))
  · intro g i cg hi
    refine ⟨cg,eq i i hi hi,fun v hv _ => ?_⟩
    obtain ⟨x,hx⟩ := get v i hv hi
    exact (eqv v i i x x hv hi hi hx hx).mpr rfl
  · intro g i j p a l ge pa pl ga
    obtain ⟨hi,hj⟩ := uneq i j ge.2.1
    refine ⟨ge.1,pl.2.2.1,fun v hv vg => ?_⟩
    obtain ⟨x,hx⟩ := get v i hv hi
    obtain ⟨y,hy⟩ := get v j hv hj
    have same := (eqv v i j x y hv hi hj hx hy).mp (ge.2.2 v hv vg)
    subst y
    obtain ⟨w,hw⟩ := push v x hv (typed v i x hv hi hx)
    exact (pl.2.2.2 v w hv (pull_inst sy asgn hv hj hy hw)).mpr
      ((pa.2.2.2 v w hv (pull_inst sy asgn hv hi hx hw)).mp (ga.2.2 v hv vg))
  · intro g cg
    exact ⟨cg,fm_ext syn,fun _ hv _ => sat_ext sy asgn tr nf hv⟩
  · intro g m p i q cg hi hs hq
    exact ⟨cg,fm_comp syn hq.2.2.1,fun _ hv _ =>
      sat_comp sy asgn tr nf hv hs hi hq.2.2.1 hq.2.2.2⟩

theorem inv_closed (sy : Syntax s d H) (asgn : Assignments s d e)
    (tr : Truth s d e) (nf : NFconditions d e) :
    Closed s (invariantData d e) :=
  ⟨inv_syntax sy tr,sy.2.2.1,sy.2.2.2.1,inv_ren sy asgn tr,inv_proof sy asgn tr nf⟩

theorem inv_excludes (asgn : Assignments s d e) (tr : Truth s d e) :
    ¬ (invariantData d e).pr (o s) (o s) := by
  obtain ⟨v,hv⟩ := asgn.1
  intro h
  exact tr.1 v hv (h.2.2 v hv (tr.2.2.2.2.2.1 v hv))

/-- This predicate contains no proof predicate. The model data are parameters
to an actual first-order comprehension instance. -/
def invariantFact (s : Str M) (b u r a t l x : M) :=
  Fact s (invariantData (store s b) (tables s u r a t l)) x


/-- Model-to-database step for an arbitrary free pairing. The only
set formation still to justify is the indicated Separation instance. -/
theorem free_consistency (hf : Free s) (w : InternalModel s)
    (sep : ∀ K b u r a t l, ∃ B, ∀ x, s.mem x B ↔
      s.mem x K ∧ invariantFact s b u r a t l x) : ConNF s := by
  obtain ⟨K,b,u,r,a,t,l,sy,asgn,tr,nf⟩ := w
  obtain ⟨B,hB⟩ := sep K b u r a t l
  have eqB := pack hf sy.1.1 sy.1.2 (inv_bounded sy (tables s u r a t l)) hB
  refine ⟨B,?_⟩
  rw [eqB]
  exact ⟨inv_closed sy asgn tr nf, inv_excludes asgn tr⟩

def invariantRelation : Relation 7 (fun s v => invariantFact s (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 0)) := by reify_fo
end ZF.Code

import ZF.ProdPlay
import ZF.ProdWeak

namespace ZF.Prod
open Stage Codes Ultra Inc
variable {M : Type} {s : Str M} {N U A B D E S P V X Y Z R : M}
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000

/-- Transfer the weak closure laws and a full back-and-forth system in
one product. The index set and every bound in a run belong to the
model of Zermelo set theory. -/
theorem passage (h : Models s) : Passage s := by
  intro N T hn ht
  obtain ⟨D,E,S,P,V,X,Y,rows,boxD,boxV⟩ := family_rows h ht
  obtain ⟨I,U,hi,hu⟩ := free h
  have eq : I = N := h.ext fun x => (hi x).trans (hn x).symm
  subst I
  obtain ⟨Z,z⟩ := reps h hu.1 D X
  have r : Env s N U D E S P V X Z := ⟨h,hn,hu,rows,boxD,z⟩
  obtain ⟨R,m⟩ := mem_rel h hu.1 E Z
  obtain ⟨A,ha,la⟩ := r.witness (q:=fun i x => x = rd s S i) (by product_def)
    (all hu.1 fun i hi => ⟨_,(rows i hi).1,rfl⟩)
  obtain ⟨B,hb,lb⟩ := r.witness (q:=fun i x => x = rd s P i) (by product_def)
    (all hu.1 fun i hi => ⟨_,(rows i hi).2.1,rfl⟩)
  obtain ⟨W,w⟩ := r.strategy m ha hb la lb boxV
  refine ⟨Z,R,A,B,W,ha,hb,?_,w⟩
  apply ((r.weak m ha hb).iff hu.1).mpr
  refine (la.and hu.1 lb).map hu.1 ?_
  intro i hi e
  rw [e.1,e.2]
  exact (rows _ hi).2.2.1

def passageSentence : Sentence Passage := by reify_fo
theorem passage_closed : passageSentence.form.Closed := by check_fo_closed

def ProductPassage := purify passageSentence.form

theorem passage_pure : PureForm ProductPassage ∧ ProductPassage.Closed :=
  ⟨purify_pure _,purify_closed passage_closed⟩

theorem zc_passage : Proves PureZC ProductPassage := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ s h v
  exact (passageSentence.correct s v).mpr (passage h)
end ZF.Prod

import ZF.Interface
import ZF.Pack

/-! A definable invariant for every internal inference. We are free to
    overapproximate the generated judgments, because the rules are positive.
    In particular substitution facts are interpreted by semantic transport
    along an assignment map, not by an assumed substitution theorem. -/
namespace ZF.Code

variable {M : Type} (d : Data M) (e : Sem M)
def invariantData : Data M where
  num := d.num
  env := d.env
  fm := d.fm
  ctx := d.ctx
  ap := d.ap
  strat := d.strat
  has p g := d.fm p ∧ d.ctx g ∧ ∀ v, e.val v → e.ass v g → e.sat v p
  sub g h := d.ctx g ∧ d.ctx h ∧ ∀ v, e.val v → e.ass v h → e.ass v g
  ren m p q := d.env m ∧ d.fm p ∧ d.fm q ∧ ∀ v w, e.val v → Pull d e m v w →
    (e.sat v q ↔ e.sat w p)
  rcs m g h := d.env m ∧ d.ctx g ∧ d.ctx h ∧ ∀ v w, e.val v → Pull d e m v w →
    (e.ass v h ↔ e.ass w g)
  pr g p := d.ctx g ∧ d.fm p ∧ ∀ v, e.val v → e.ass v g → e.sat v p

variable {s : Str M} {d e} {H : M}

theorem inv_bounded (sy : Syntax s d H) (e : Sem M) :
    Bounded s H (invariantData d e) := by
  obtain ⟨_,_,_,_,n,f,g,m,_,_,_,_,_,ap,_,_,st,_⟩ := sy
  refine ⟨n,f,g,m,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ h => ⟨f _ h.1, g _ h.2.1⟩
  · exact fun _ _ h => ⟨g _ h.1, g _ h.2.1⟩
  · intro a i j h
    obtain ⟨ha,hi,hj⟩ := ap a i j h
    exact ⟨m _ ha,n _ hi,n _ hj⟩
  · exact fun _ _ _ h => ⟨m _ h.1,f _ h.2.1, f _ h.2.2.1⟩
  · exact fun _ _ _ h => ⟨m _ h.1,g _ h.2.1, g _ h.2.2.1⟩
  · exact fun a p h => ⟨m _ (st a p h).1, f _ (st a p h).2⟩
  · exact fun _ _ h => ⟨g _ h.1, f _ h.2.1⟩

theorem inv_syntax (sy : Syntax s d H) (tr : Truth s d e) :
    syntaxRules s (invariantData d e) := by
  obtain ⟨z,u,b,eq,mem,im,ex,nil,cons,_⟩ := sy.2.1
  obtain ⟨_,_,_,_,_,empty,add⟩ := tr
  refine ⟨z,u,b,eq,mem,im,ex,nil,cons,?_,?_,?_,?_⟩
  · intro p g fp cg
    exact ⟨fp,cons p g fp cg,fun v hv h => ((add v p g hv fp cg).mp h).1⟩
  · intro p q g fq h
    obtain ⟨fp,cg,hp⟩ := h
    exact ⟨fp,cons q g fq cg,fun v hv hg => hp v hv ((add v q g hv fq cg).mp hg).2⟩
  · exact fun g cg => ⟨nil,cg,fun v hv _ => empty v hv⟩
  · intro p g h hp hg
    obtain ⟨fp,ch,pp⟩ := hp
    obtain ⟨cg,_,gg⟩ := hg
    exact ⟨cons p g fp cg,ch, fun v hv hh => (add v p g hv fp cg).mpr ⟨pp v hv hh,gg v hv hh⟩⟩

end ZF.Code

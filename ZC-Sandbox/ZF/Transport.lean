import ZF.Valuation
import ZF.Validity
namespace ZF.Code

variable {M : Type} {s : Str M} {d : Data M} {e : Sem M} {H : M}

/-- The semantic transport relation contains every atomic, composite and
quantified renaming, including non-injective maps. -/
theorem inv_ren (sy : Syntax s d H) (asgn : Assignments s d e)
    (tr : Truth s d e) : renameRules s (invariantData d e) := by
  obtain ⟨_,syn,_,_,_,_,_,_,_,_,_,_,il,ap,_,_,_,bs,es,ms,is',xs⟩ := id sy
  obtain ⟨_,_,b,eq,mem,im,ex,nil,cons,_⟩ := syn
  obtain ⟨no,eqv,mv,iv,xv,empty,add⟩ := tr
  obtain ⟨_,read,_,_,_,push,_⟩ := id asgn
  refine ⟨?_,?_,?_,?_,?_,?_,?_,bs,es,ms,is',xs⟩
  · intro m hm
    exact ⟨hm,b,b,fun v _ hv hw => iff_of_false (no v hv) (no _ hw.1)⟩
  · intro m i j a l ia jl
    obtain ⟨hm,ni,na⟩ := ap m i a ia
    obtain ⟨_,nj,nl⟩ := ap m j l jl
    refine ⟨hm,eq i j ni nj,eq a l na nl,fun v w hv hw => ?_⟩
    obtain ⟨x,hx⟩ := read v a hv na
    obtain ⟨y,hy⟩ := read v l hv nl
    exact (eqv v a l x y hv na nl hx hy).trans
      (eqv w i j x y hw.1 ni nj ((hw.2 i a x ia).mpr hx) ((hw.2 j l y jl).mpr hy)).symm
  · intro m i j a l ia jl
    obtain ⟨hm,ni,na⟩ := ap m i a ia
    obtain ⟨_,nj,nl⟩ := ap m j l jl
    refine ⟨hm,mem i j ni nj,mem a l na nl,fun v w hv hw => ?_⟩
    obtain ⟨x,hx⟩ := read v a hv na
    obtain ⟨y,hy⟩ := read v l hv nl
    exact (mv v a l x y hv na nl hx hy).trans
      (mv w i j x y hw.1 ni nj ((hw.2 i a x ia).mpr hx) ((hw.2 j l y jl).mpr hy)).symm
  · intro m p q a l hp hq
    obtain ⟨hm,fp,fa,pa⟩ := hp
    obtain ⟨_,fq,fl,ql⟩ := hq
    refine ⟨hm,im p q fp fq,im a l fa fl,fun v w hv hw => ?_⟩
    exact (iv v a l hv fa fl).trans
      ((imp_congr (pa v w hv hw) (ql v w hv hw)).trans (iv w p q hw.1 fp fq).symm)
  · intro m p q h
    obtain ⟨hl,fp,fq,pr⟩ := h
    have hm := il m hl
    refine ⟨hm,ex p fp,ex q fq,fun v w hv hw => ?_⟩
    apply (xv v q hv fq).trans
    refine Iff.trans ?_ (xv w p hw.1 fp).symm
    constructor
    · rintro ⟨x,a,hx,ha,qa⟩
      obtain ⟨z,hz⟩ := push w x hw.1 hx
      exact ⟨x,z,hx,hz,(pr a z ha.1 (pull_up sy asgn hm hv hw hx ha hz)).mp qa⟩
    · rintro ⟨x,z,hx,hz,pz⟩
      obtain ⟨a,ha⟩ := push v x hv hx
      exact ⟨x,a,hx,ha,(pr a z ha.1 (pull_up sy asgn hm hv hw hx ha hz)).mpr pz⟩
  · intro m hm
    exact ⟨hm,nil,nil,fun v w hv hw => iff_of_true (empty v hv) (empty w hw.1)⟩
  · intro m p q g h hp hg
    obtain ⟨hm,fp,fq,pq⟩ := hp
    obtain ⟨_,cg,ch,gh⟩ := hg
    refine ⟨hm,cons p g fp cg,cons q h fq ch,fun v w hv hw => ?_⟩
    exact (add v q h hv fq ch).trans
      ((and_congr (pq v w hv hw) (gh v w hv hw)).trans (add w p g hw.1 fp cg).symm)

end ZF.Code

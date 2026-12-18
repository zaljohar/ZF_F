import ZF.TruthLocal
namespace ZF.Code.TruthBuild
open TreeRec
variable {M : Type} {s : Str M} {H X G K b u r a t l : M}

def solutions (s : Str M) (H X b u r a G : M) :=
  FunOn s G H X ∧ ∀ x y, s.mem x H → s.mem y X → (Eval s G x y ↔ rule s b u r a X G x y)
def contexts (s : Str M) (H X t a K : M) :=
  FunOn s K H X ∧ ∀ x y, s.mem x H → s.mem y X → (Eval s K x y ↔ listRule s t a X K x y)

theorem tabulate (h : CodeModels s) (sy : Syntax s (store s b) H)
    (asgn : Assignments s (store s b) (tables s u r a (o s) (o s)))
    (sol : solutions s H X b u r a G)
    (ft : ∀ v p, s.mem v a → s.mem p H → (s.mem (c s v p) t ↔ prev s X G v p))
    (ctx : contexts s H X t a K)
    (fl : ∀ v g, s.mem v a → s.mem g H → (s.mem (c s v g) l ↔ prev s X K v g)) :
    Truth s (store s b) (tables s u r a t l) := by
  obtain ⟨_,syn,_,_,_,fH,gH,_⟩ := sy
  obtain ⟨_,_,bot,eq,mem,im,ex,nil,cons,_⟩ := syn
  have uniq := asgn.2.2.2.1
  have evalT {v p} (hv : s.mem v a) (hp : (store s b).fm p) :
      s.mem (c s v p) t ↔ step s b u r a X G v p := by
    have hin := fH p hp
    exact (ft _ _ hv hin).trans ((read_value sol.1 hin
      (P := fun z => s.mem z a ∧ step s b u r a X G z p)
      (fun y hy => sol.2 p y hin hy) v).trans (and_iff_right hv))
  have evalG {v g} (hv : s.mem v a) (hg : (store s b).ctx g) :
      s.mem (c s v g) l ↔ ctxStep s t X K v g := by
    have hin := gH g hg
    exact (fl _ _ hv hin).trans ((read_value ctx.1 hin
      (P := fun z => s.mem z a ∧ ctxStep s t X K z g)
      (fun y hy => ctx.2 g y hin hy) v).trans (and_iff_right hv))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv he
    exact step_bot h v ((evalT hv bot).mp he)
  · intro v i j x y hv hi hj hx hy
    refine ((evalT hv (eq i j hi hj)).trans (step_eq h)).trans ?_
    constructor
    · rintro ⟨i',j',ha,hb,hij⟩
      exact (uniq v i x i' hv hi hx ha).trans (hij.trans (uniq v j j' y hv hj hb hy))
    · exact fun he => ⟨x,y,hx,hy,he⟩
  · intro v i j x y hv hi hj hx hy
    refine ((evalT hv (mem i j hi hj)).trans (step_mem h)).trans ?_
    constructor
    · rintro ⟨i',j',ha,hb,hij⟩
      obtain rfl := uniq v i x i' hv hi hx ha
      obtain rfl := uniq v j y j' hv hj hy hb
      exact hij
    · exact fun he => ⟨x,y,hx,hy,he⟩
  · intro v p q hv hp hq
    exact ((evalT hv (im p q hp hq)).trans (step_imp h)).trans
      (imp_congr (ft v p hv (fH p hp)).symm (ft v q hv (fH q hq)).symm)
  · intro v p hv hp
    refine ((evalT hv (ex p hp)).trans (step_ex h)).trans ?_
    exact exists_congr fun x => exists_congr fun w => and_congr Iff.rfl
      (and_congr_right fun hw => (ft w p hw.1 (fH p hp)).symm)
  · intro v hv
    exact (evalG hv nil).mpr (.inl rfl)
  · intro v p g hv hp hg
    exact ((evalG hv (cons p g hp hg)).trans (step_cons h)).trans
      (and_congr Iff.rfl (fl v g hv (gH g hg)).symm)
end ZF.Code.TruthBuild

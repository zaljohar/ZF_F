import ZF.TypedStep
import ZF.Recursion

/-! The internal evaluation tables exist for arbitrary E.
No comprehension principle for E enters this construction. -/
namespace ZF.Code
namespace TypedBuild
open TreeRec TruthBuild
variable {M : Type} {s : Str M} {H X G b u a E L T A : M}

def solutions (s : Str M) (H X b u a E A G : M) :=
  FunOn s G H X ∧ ∀ x y, s.mem x H → s.mem y X →
    (Eval s G x y ↔ rule s b u a E A X G x y)

def Flat (s : Str M) (H a X G T : M) :=
  ∀ m v q, s.mem m H → s.mem v a → s.mem q H →
    (s.mem (c s m (c s v q)) T ↔ prev s X G (c s m v) q)

theorem flatten (h : CodeModels s) (H a X G : M) : ∃ T, Flat s H a X G T := by
  obtain ⟨B,hB⟩ := pairBox h a H
  obtain ⟨C,hC⟩ := pairBox h H B
  obtain ⟨T,hT⟩ : ∃ T, ∀ z, s.mem z T ↔ s.mem z C ∧
      ∃ m v q, z = c s m (c s v q) ∧ prev s X G (c s m v) q := by code_sep h
  refine ⟨T,fun m v q hm hv hq =>
    (hT _).trans ⟨?_,fun hx => ⟨hC _ _ hm (hB _ _ hv hq),m,v,q,rfl,hx⟩⟩⟩
  rintro ⟨_,m',v',q',e,hx⟩
  obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
  exact hx

theorem equations (h : CodeModels s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (hl : ExactLab s b H L)
    (box : ∀ m v, s.mem m H → s.mem v a → Eval s A m v)
    (sol : solutions s H X b u a E A G)
    (ft : Flat s H a X G T) :
    Shift.Evaluation s (store s b) (tables s u (o s) a (o s) (o s))
      (Shift.read s E (o s) L T) := by
  obtain ⟨_,_,_,_,_,_,_,hEnv,_⟩ := (show Syntax s (store s b) H from sy)
  have flat {m p q v} (lab : Annot.lab s L m p q) (hv : s.mem v a) :
      s.mem (c s m (c s v q)) T ↔ prev s X G (c s m v) q := by
    obtain ⟨hsp,hq⟩ := hl.valid h sy lab
    exact ft _ _ _ (hEnv _ (Shift.type_ok sy hsp).1) hv hq
  have read {m p q v} (lab : Annot.lab s L m p q) (hv : s.mem v a) :
      s.mem (c s m (c s v q)) T ↔ next s b u a E X G m v q := by
    obtain ⟨hsp,hq⟩ := hl.valid h sy lab
    refine (flat lab hv).trans ((read_value sol.1 hq
      (P := fun z => s.mem z A ∧ ∃ j w, z = c s j w ∧ next s b u a E X G j w q)
      (fun y hy => sol.2 q y hq hy) _).trans ?_)
    refine ⟨?_,fun hx => ⟨box _ _ (hEnv _ (Shift.type_ok sy hsp).1) hv,m,v,rfl,hx⟩⟩
    rintro ⟨_,j,w,e,hx⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact hx
  obtain ⟨lb,le,lm,li,lx⟩ := hl.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro m hm
    have hq := lb m hm
    exact ⟨hq,fun _ hv he => bot h ((read hq hv).mp he)⟩
  · intro m i j k hi hj
    have hq := le m i j k hi hj
    refine ⟨hq,?_⟩
    intro v x y hv hx hy
    have uniq := ((full v).mp hv).2.2
    refine ((read hq hv).trans (eq h)).trans ⟨?_,fun e => ⟨x,y,hx,hy,e⟩⟩
    rintro ⟨i',j',ha,hb,hij⟩
    exact (uniq i x i' (Shift.app sy hi).2.1 hx ha).trans
      (hij.trans (uniq j j' y (Shift.app sy hj).2.1 hb hy))
  · intro m i j k hi hj
    have hq := lm m i j k hi hj
    refine ⟨hq,?_⟩
    intro v x y hv hx hy
    have uniq := ((full v).mp hv).2.2
    refine ((read hq hv).trans (mem h)).trans ⟨?_,fun e => ⟨k,x,y,hi,hx,hy,e⟩⟩
    rintro ⟨k',i',j',hk,ha,hb,hij⟩
    obtain rfl := Shift.ap_unique sy hi hk
    obtain rfl := uniq i x i' (Shift.app sy hi).2.1 hx ha
    obtain rfl := uniq j y j' (Shift.app sy hj).2.1 hy hb
    exact hij
  · intro m p q x y hx hy
    have hq := li m p q x y hx hy
    refine ⟨hq,fun v hv => ?_⟩
    exact ((read hq hv).trans (imp h)).trans
      (imp_congr (flat hx hv).symm (flat hy hv).symm)
  · intro m p k x hm hk hx
    have hq := lx m p k x hm hk hx
    refine ⟨hq,fun v hv => ((read hq hv).trans (ex h)).trans ?_⟩
    apply exists_congr
    intro y
    apply exists_congr
    intro w
    exact ⟨fun ⟨⟨hy,hw⟩,hp⟩ => ⟨hy,hw,(flat hx hw.1).mpr hp⟩,
      fun ⟨hy,hw,hp⟩ => ⟨⟨hy,hw⟩,(flat hx hw.1).mp hp⟩⟩

def slots (b u a E A X : M) : Nat → M
  | 3 => b
  | 4 => u
  | 5 => a
  | 6 => E
  | 7 => A
  | _ => X

theorem recSolution (h : CodeModels s) (hh : Good s H) (hw : Pwr s A X)
    (b u a E : M) : ∃ G, solutions s H X b u a E A G := by
  exact recursion h (X := X) hh nextQ (slots b u a E A X)
    (fun f g _ => total h hw b u a E g f)
    (fun y F G _ => rule_base (X := X) (A := A) (b := b) (u := u) (a := a) (E := E)
      (F := F) (G := G) (y := y) h)
    (fun i j y F G D _ _ _ hd _ hj agree =>
      rule_local (X := X) (A := A) (b := b) (u := u) (a := a) (E := E)
        (F := F) (G := G) (i := i) (y := y) h hd agree hj)

end TypedBuild

variable {M : Type} {s : Str M} {H b u a : M}

theorem typedTables (h : CodeModels s) (good : TreeRec.Good s H)
    (sy : Syntax s (store s b) H) (full : FullAssignments s b u a) (E : M) :
    ∃ L T, ExactLab s b H L ∧
      Shift.Evaluation s (store s b) (tables s u s.zero a s.zero s.zero)
        (Shift.read s E s.zero L T) := by
  obtain ⟨L,hl⟩ := exactLabels h sy
  obtain ⟨A,hA⟩ := TreeRec.pairBox h H a
  obtain ⟨X,hX⟩ := h.power A
  obtain ⟨G,sol⟩ := TypedBuild.recSolution h good (A := A) (X := X) hX b u a E
  obtain ⟨T,flat⟩ := TypedBuild.flatten h H a X G
  exact ⟨L,T,hl,TypedBuild.equations h sy full hl hA sol flat⟩

end ZF.Code

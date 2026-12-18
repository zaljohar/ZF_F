import ZF.TruthStep
import ZF.RecursionBase
namespace ZF.Code.TruthBuild
open TreeRec
variable {M : Type} {s : Str M} {X F G D A H : M}
def Pwr (s : Str M) (A X : M) := ∀ x, s.mem x X ↔ ∀ y, s.mem y x → s.mem y A

theorem step_total (h : CodeModels s) (hw : Pwr s A X) (b u r x g : M) :
    SingleValue (fun y => s.mem y X ∧ rule s b u r A X g x y) := by
  obtain ⟨y,hy⟩ : ∃ y, ∀ v, s.mem v y ↔ s.mem v A ∧ step s b u r A X g v x := by
    code_sep h
  exact ⟨y,⟨(hw y).mpr (fun v hv => ((hy v).mp hv).1),hy⟩,
    fun z hz => h.ext (fun v => (hz.2 v).trans (hy v).symm)⟩

theorem ctx_total (h : CodeModels s) (hw : Pwr s A X) (t x g : M) :
    SingleValue (fun y => s.mem y X ∧ listRule s t A X g x y) := by
  obtain ⟨y,hy⟩ : ∃ y, ∀ v, s.mem v y ↔ s.mem v A ∧ ctxStep s t X g v x := by
    code_sep h
  exact ⟨y,⟨(hw y).mpr (fun v hv => ((hy v).mp hv).1),hy⟩,
    fun z hz => h.ext (fun v => (hz.2 v).trans (hy v).symm)⟩

theorem prev_congr (hfg : Agree s F G D) (v : M) {p : M} (hp : s.mem p D) :
    prev s X F v p ↔ prev s X G v p :=
  exists_congr fun y => and_congr_right fun _ => and_congr_left fun _ => hfg p y hp

theorem rule_local (h : CodeModels s) (hd : Down s D) (hfg : Agree s F G D)
    (b u r a i j y : M) (hj : s.mem j D) :
    rule s b u r a X F (c s i j) y ↔ rule s b u r a X G (c s i j) y := by
  apply forall_congr'
  intro v
  apply iff_congr Iff.rfl
  refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_)))
  · exact exists_congr fun p => exists_congr fun q => and_congr_right fun he => by
      obtain ⟨hp,hq⟩ := hd p q (show s.mem (c s p q) D from (h.pair_inj.mp he).2 ▸ hj)
      exact imp_congr (prev_congr hfg v hp) (prev_congr hfg v hq)
  · exact exists_congr fun p => exists_congr fun _ => exists_congr fun w =>
      and_congr_right fun he => and_congr Iff.rfl
        (and_congr Iff.rfl (prev_congr hfg w (show s.mem p D from (h.pair_inj.mp he).2 ▸ hj)))

theorem list_local (h : CodeModels s) (hfg : Agree s F G D)
    (t a i j y : M) (hj : s.mem j D) :
    listRule s t a X F (c s i j) y ↔ listRule s t a X G (c s i j) y := by
  apply forall_congr'
  intro v
  exact iff_congr Iff.rfl (and_congr Iff.rfl
    ((step_cons h).trans ((and_congr Iff.rfl (prev_congr hfg v hj)).trans (step_cons h).symm)))

theorem rule_base (h : CodeModels s) (b u r a y : M) :
    rule s b u r a X F (o s) y ↔ rule s b u r a X G (o s) y :=
  forall_congr' fun v => iff_congr Iff.rfl (and_congr Iff.rfl
    (iff_of_false (step_bot h v) (step_bot h v)))

theorem list_base (t a y : M) :
    listRule s t a X F (o s) y ↔ listRule s t a X G (o s) y :=
  forall_congr' fun _ => iff_congr Iff.rfl (and_congr Iff.rfl
    (iff_of_true (Or.inl rfl) (Or.inl rfl)))

theorem read_value {p : M} (ha : FunOn s G H X) (hp : s.mem p H)
    {P : M → Prop} (defn : ∀ y, s.mem y X →
      (Eval s G p y ↔ ∀ v, s.mem v y ↔ P v)) (v : M) :
    prev s X G v p ↔ P v := by
  obtain ⟨y,⟨hy,ey⟩,_⟩ := ha p hp
  exact ⟨fun ⟨z,hz,ez,hv⟩ => ((defn z hz).mp ez v).mp hv,
    fun hv => ⟨y,hy,ey,((defn y hy).mp ey v).mpr hv⟩⟩

theorem flatten (h : CodeModels s) (A H X G : M) :
    ∃ t, ∀ v p, s.mem v A → s.mem p H → (s.mem (c s v p) t ↔ prev s X G v p) := by
  obtain ⟨B,hB⟩ := pairBox h A H
  obtain ⟨t,ht⟩ : ∃ t, ∀ z, s.mem z t ↔ s.mem z B ∧
      ∃ v p, z = c s v p ∧ prev s X G v p := by code_sep h
  refine ⟨t,fun v p hv hp => (ht _).trans ⟨?_,fun hx => ⟨hB v p hv hp,v,p,rfl,hx⟩⟩⟩
  rintro ⟨_,w,q,he,hq⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp he
  exact hq

end ZF.Code.TruthBuild

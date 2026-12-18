import ZF.ProdLarge

/-! Realize the quotient by taking a single representative of every
equivalence class inside the power set of a fixed function space. -/
namespace ZF.Prod
open Stage Codes Ultra
variable {M : Type} {s : Str M} {N U A B D E S P V X Z : M}
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def Same (s : Str M) (U f g : M) :=
  Large s U (fun i => ∃ x y, Value s 0 f i x ∧ Value s 0 g i y ∧ x = y)

theorem same_iff (u : IsUltra s N U) {f g} :
    Same s U f g ↔ Large s U (fun i => rd s f i = rd s g i) := by
  apply large_iff u
  intro i _
  simp only [value_iff]
  exact ⟨fun ⟨x,y,hx,hy,e⟩ => hx.symm.trans (e.trans hy),fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem same_refl (u : IsUltra s N U) (f) : Same s U f f :=
  (same_iff u).mpr (all u fun _ _ => rfl)

theorem Same.symm (u : IsUltra s N U) {f g} (a : Same s U f g) : Same s U g f :=
  (same_iff u).mpr (((same_iff u).mp a).mp (fun _ e => e.symm))

theorem Same.trans (u : IsUltra s N U) {f g j} (a : Same s U f g) (b : Same s U g j) :
    Same s U f j :=
  (same_iff u).mpr ((((same_iff u).mp a).and u ((same_iff u).mp b)).mp (fun _ e => e.1.trans e.2))

def Section (s : Str M) (N D X f : M) :=
  Map s N X f ∧ ∀ i, s.mem i N → s.mem (rd s f i) (rd s D i)

def SectionFO (s : Str M) (N D X f : M) :=
  Map s N X f ∧ ∀ i x d, s.mem i N → Value s 0 f i x → Value s 0 D i d → s.mem x d

theorem section_iff {f} : SectionFO s N D X f ↔ Section s N D X f := by
  constructor
  · rintro ⟨m,b⟩
    exact ⟨m,fun i hi => b i _ _ hi (value_iff.mpr rfl) (value_iff.mpr rfl)⟩
  · rintro ⟨m,b⟩
    refine ⟨m,fun i x d hi hx hd => ?_⟩
    rw [value_iff.mp hx,value_iff.mp hd]
    exact b _ hi

def Reps (s : Str M) (N U D X Z : M) :=
  (∀ f, s.mem f Z → Section s N D X f) ∧
  (∀ f, Section s N D X f → ∃ g, s.mem g Z ∧ Same s U f g) ∧
  (∀ f g, s.mem f Z → s.mem g Z → Same s U f g → f = g)

def Class (s : Str M) (U F f A : M) :=
  ∀ g, s.mem g A ↔ s.mem g F ∧ Same s U f g

def Chosen (s : Str M) (U F c f : M) :=
  ∃ A, Class s U F f A ∧ Graph s c A f

theorem reps (h : Models s) (u : IsUltra s N U) (D X : M) :
    ∃ Z, Reps s N U D X Z := by
  obtain ⟨L,l⟩ := product h N X
  obtain ⟨Q,q⟩ := h.power L
  obtain ⟨F,j⟩ : ∃ F, ∀ f, s.mem f F ↔ s.mem f Q ∧ SectionFO s N D X f := by separate_fo h
  have ff (f) : s.mem f F ↔ Section s N D X f := by
    rw [j,section_iff]
    exact ⟨And.right,fun a => ⟨(q _).mpr (fun z hz => (l z).mpr (a.1.1 _ hz)),a⟩⟩
  obtain ⟨H,e⟩ := h.power F
  obtain ⟨c,ch⟩ := h.choice H
  obtain ⟨Z,z⟩ : ∃ Z, ∀ f, s.mem f Z ↔ s.mem f F ∧ Chosen s U F c f := by separate_fo h
  have det (f A) (a : Class s U F f A) (mf : s.mem f F) :
      ∃ g, s.mem g A ∧ ∀ y, Graph s c A y ↔ y = g :=
    ch A ((e A).mpr (fun g m => ((a g).mp m).1)) ⟨f,(a f).mpr ⟨mf,same_refl u _⟩⟩
  have eq (f g A) (a : Class s U F f A) (r : Same s U f g) :
      Class s U F g A := fun x => (a x).trans (and_congr_right fun _ =>
        ⟨Same.trans u (Same.symm u r),Same.trans u r⟩)
  refine ⟨Z,fun f m => (ff _).mp ((z _).mp m).1,?_,?_⟩
  · intro f mf
    obtain ⟨A,a⟩ : ∃ A, Class s U F f A := by unfold Class; separate_fo h
    obtain ⟨g,mg,sel⟩ := det _ _ a ((ff f).mpr mf)
    obtain ⟨m,r⟩ := (a _).mp mg
    exact ⟨g,(z g).mpr ⟨m,A,eq f g A a r,(sel g).mpr rfl⟩,r⟩
  · intro f g mf mg r
    obtain ⟨m,A,a,fa⟩ := (z _).mp mf
    obtain ⟨_,B,b,gb⟩ := (z _).mp mg
    obtain ⟨k,_,sel⟩ := det _ _ a m
    have ab := h.ext (a:=A) (b:=B) (fun x => (eq f g A a r x).trans (b x).symm)
    subst B
    exact ((sel _).mp fa).trans ((sel _).mp gb).symm

structure Env (s : Str M) (N U D E S P V X Z : M) : Prop where
  h : Models s
  num : Omega s N
  free : Free s N U
  rows : Rows s N D E S P V
  box : ∀ i, s.mem i N → Sub s (rd s D i) X
  reps : Reps s N U D X Z

namespace Env
variable (r : Env s N U D E S P V X Z)
include r

theorem mem {f} (hf : s.mem f Z) (i) (hi : s.mem i N) :
    s.mem (rd s f i) (rd s D i) := (r.reps.1 f hf).2 i hi

theorem equal {f g} (hf : s.mem f Z) (hg : s.mem g Z) :
    f = g ↔ Large s U (fun i => rd s f i = rd s g i) :=
  ⟨by rintro rfl; exact all r.free.1 fun _ _ => rfl,
   fun a => r.reps.2.2 f g hf hg ((same_iff r.free.1).mpr a)⟩

theorem witness {q : M → M → Prop} (d : Def s q)
    (l : Large s U (fun i => ∃ x, s.mem x (rd s D i) ∧ q i x)) :
    ∃ f, s.mem f Z ∧ Large s U (fun i => q i (rd s f i)) := by
  have da : Def s (fun i x => s.mem x (rd s D i)) := by product_def
  have base (i) (hi : s.mem i N) : ∃ x, s.mem x X ∧ s.mem x (rd s D i) :=
    ⟨_,r.box i hi _ (r.rows i hi).1,(r.rows i hi).1⟩
  obtain ⟨f,m,b,ll⟩ := choose_large r.h r.free.1 da d base (l.map r.free.1 (by
    rintro i hi ⟨x,mx,qx⟩; exact ⟨x,r.box i hi _ mx,mx,qx⟩))
  obtain ⟨g,mg,fg⟩ := r.reps.2.1 f ⟨m,b⟩
  exact ⟨g,mg,(ll.and r.free.1 ((same_iff r.free.1).mp fg)).mp
    (fun i e => e.2 ▸ e.1)⟩

end Env
end ZF.Prod

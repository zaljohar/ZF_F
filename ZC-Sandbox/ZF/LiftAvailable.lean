import ZF.NormAvailable
import ZF.LiftGraphs

/-!
# The set of available assignment predicates

Separation on the power set of the assignment domain suffices. Each
graph in Z gives a binary atom, since membership in Z includes an
internal representative in the incidence basis.
-/
namespace ZF.Code.Norm
open Stage Inc Shift Lift
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {M : Type} {s : Str M} {b u r a Z C i j : M}
local notation "D" => (store s b)
local notation "J₀" => (tables s u r a (o s) (o s))

def AvailableFamily (s : Str M) (b u r a C : M) :=
  ∀ P, s.mem P C ↔ (∀ v, s.mem v P → s.mem v a) ∧ Available s b u r a P

theorem family (z : CodeModels s) (b u r a : M) : ∃ C, AvailableFamily s b u r a C := by
  obtain ⟨T,hT⟩ := z.power a
  obtain ⟨C,hC⟩ : ∃ C, ∀ P, s.mem P C ↔ s.mem P T ∧ Available s b u r a P := by code_sep z
  exact ⟨C,fun P => (hC P).trans (and_congr (hT _) Iff.rfl)⟩

theorem AvailableFamily.atom (cF : AvailableFamily s b u r a C)
    (z : CodeModels s) (w : Basis s u r) (full : FullAssignments s b u a)
    (ni : (D).num i) (nj : (D).num j) {R : M → M → Prop} (hR : Binary s u r R) :
    ∃ P, s.mem P C ∧ ∀ v x y, s.mem v a → Graph s v i x → Graph s v j y →
      (s.mem v P ↔ R x y) := by
  obtain ⟨A,hA,e⟩ := hR
  obtain ⟨P,hP⟩ : ∃ P, ∀ v, s.mem v P ↔ s.mem v a ∧
    ∃ x y, Graph s v i x ∧ Graph s v j y ∧ Edge s u r A x y := by code_sep z
  have p : ∀ v x y, s.mem v a → Graph s v i x → Graph s v j y → (s.mem v P ↔ R x y) := by
    intro v x y hv hx hy
    have t := (full v).mp hv
    refine (hP _).trans (Iff.trans ?_ (e _ _ (t.typed z hx).2 (t.typed z hy).2))
    refine ⟨?_,fun g => ⟨hv,x,y,hx,hy,g⟩⟩
    rintro ⟨_,d,f,hd,hf,g⟩
    obtain rfl := t.2.2 i x d ni hx hd
    obtain rfl := t.2.2 j y f nj hy hf
    exact g
  exact ⟨P,(cF _).mpr ⟨fun _ m => ((hP _).mp m).1,
    Available.atom w full z ni nj ⟨A,hA,e⟩ p⟩,p⟩

theorem assemble (z : CodeModels s) (w : Basis s u r) (g : Graphs s u r Z)
    (full : FullAssignments s b u a)
    (ex : ∀ P V, Available s b u r a P → (∀ v, s.mem v a →
      (s.mem v V ↔ ∃ x w, s.mem x u ∧ Push s D J₀ v x w ∧ s.mem w P)) → Available s b u r a V)
    (sec : ∀ P v i, Available s b u r a P → s.mem v a → (D).num i → ∃ y, s.mem y u ∧
      ∀ x w, s.mem x u → Upd D J₀ v i x w → (s.mem (c s x y) r ↔ s.mem w P)) :
    ∃ C, Algebra s b u r a Z C := by
  obtain ⟨C,f⟩ := family z b u r a
  refine ⟨C,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨P,hP⟩ : ∃ P, ∀ v, s.mem v P ↔ s.mem v a ∧ ¬ s.mem v a := by code_sep z
    have bot : ∀ v, s.mem v a → ¬ s.mem v P := fun v hv hp => ((hP v).mp hp).2 hv
    exact ⟨P,(f _).mpr ⟨fun _ m => ((hP _).mp m).1,Available.bot w bot⟩,bot⟩
  · exact fun _ _ ni nj => f.atom z w full ni nj (diagonal w)
  · exact fun _ _ _ ni nj hR => f.atom z w full ni nj ((g _).mp hR).2
  · intro P Q hp hq
    obtain ⟨V,hV⟩ : ∃ V, ∀ v, s.mem v V ↔ s.mem v a ∧ (s.mem v P → s.mem v Q) := by code_sep z
    have t : ∀ v, s.mem v a → (s.mem v V ↔ (s.mem v P → s.mem v Q)) :=
      fun v hv => (hV _).trans ⟨And.right,fun e => ⟨hv,e⟩⟩
    exact ⟨V,(f _).mpr ⟨fun _ m => ((hV _).mp m).1,
      Available.imp w ((f _).mp hp).2 ((f _).mp hq).2 t⟩,t⟩
  · intro P hp
    obtain ⟨V,hV⟩ : ∃ V, ∀ v, s.mem v V ↔ s.mem v a ∧
      ∃ x w, s.mem x u ∧ Push s D J₀ v x w ∧ s.mem w P := by code_sep z
    have t : ∀ v, s.mem v a →
        (s.mem v V ↔ ∃ x w, s.mem x u ∧ Push s D J₀ v x w ∧ s.mem w P) :=
      fun v hv => (hV _).trans ⟨And.right,fun e => ⟨hv,e⟩⟩
    exact ⟨V,(f _).mpr ⟨fun _ m => ((hV _).mp m).1,ex _ _ ((f _).mp hp).2 t⟩,t⟩
  · exact fun _ _ _ hp => sec _ _ _ ((f _).mp hp).2

end ZF.Code.Norm

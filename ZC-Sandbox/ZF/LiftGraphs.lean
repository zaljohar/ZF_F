import ZF.LiftAlgebra

namespace ZF.Code.Lift
open Stage Inc
variable {M : Type} (s : Str M)

def Graphs (u r Z : M) := ∀ R, s.mem R Z ↔
  (∀ z, s.mem z R → ∃ x y, s.mem x u ∧ s.mem y u ∧ z = c s x y) ∧
  Binary s u r (fun x y => s.mem (c s x y) R)

variable {s} {u r Z A : M}

theorem graphs (h : CodeModels s) (u r : M) : ∃ Z, Graphs s u r Z := by
  obtain ⟨B,hB⟩ := TreeRec.pairBox h u u
  obtain ⟨P,hP⟩ := h.power B
  obtain ⟨Z,v⟩ : ∃ Z, ∀ R, s.mem R Z ↔ s.mem R P ∧
      (∀ z, s.mem z R → ∃ x y, s.mem x u ∧ s.mem y u ∧ z = c s x y) ∧
      Binary s u r (fun x y => s.mem (c s x y) R) := by code_sep h
  refine ⟨Z,fun R => (v _).trans ⟨And.right,fun g => ⟨(hP _).mpr ?_,g⟩⟩⟩
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := g.1 z hz
  exact hB _ _ hx hy

theorem Graphs.pack (g : Graphs s u r Z) (h : CodeModels s)
    {T : M → M → Prop} (t : Binary s u r T) :
    ∃ R, s.mem R Z ∧ ∀ x y, s.mem x u → s.mem y u → (s.mem (c s x y) R ↔ T x y) := by
  obtain ⟨a,ha,v⟩ := t
  obtain ⟨B,hB⟩ := TreeRec.pairBox h u u
  obtain ⟨R,e⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z B ∧
      ∃ x y, s.mem x u ∧ s.mem y u ∧ z = c s x y ∧ Edge s u r a x y := by code_sep h
  have m : ∀ x y, s.mem x u → s.mem y u → (s.mem (c s x y) R ↔ Edge s u r a x y) := by
    intro x y hx hy
    refine (e _).trans ⟨?_,fun t => ⟨hB _ _ hx hy,x,y,hx,hy,rfl,t⟩⟩
    rintro ⟨_,i,j,_,_,eq,p⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact p
  refine ⟨R,(g _).mpr ⟨?_,a,ha,fun _ _ hx hy => (m _ _ hx hy).symm⟩,
    fun _ _ hx hy => (m _ _ hx hy).trans (v _ _ hx hy)⟩
  intro z hz
  obtain ⟨_,x,y,hx,hy,d,_⟩ := (e _).mp hz
  exact ⟨x,y,hx,hy,d⟩

end ZF.Code.Lift

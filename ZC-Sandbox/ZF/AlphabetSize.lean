import ZF.AlphabetPower

/-! Closure of internal embeddability under binary products. -/
namespace ZF.Alphabet
open Stage Window Codes Skolem
set_option maxHeartbeats 3000000
variable {M : Type} (s : Str M)

def Sized (J D : M) := ∃ e, Emb s J D e

variable {s} {J D E A B p : M}

theorem sized (h : Models s) (R : M → M → Prop)
    (sep : ∀ L, ∃ U, ∀ t, s.mem t U ↔ s.mem t L ∧ ∃ x y, t = s.pair x y ∧ R x y)
    (total : ∀ x, s.mem x D → ∃ y, s.mem y J ∧ R x y)
    (inj : ∀ x y z, s.mem x D → s.mem y D → R x z → R y z → x = y) :
    Sized s J D := by
  obtain ⟨L,hL⟩ := pairBox h D J
  obtain ⟨U,u⟩ := sep L
  have tu : Total s D J U := by
    intro x hx
    obtain ⟨y,hy,m⟩ := total _ hx
    exact ⟨y,hy,(u _).mpr ⟨hL _ _ hx hy,x,y,rfl,m⟩⟩
  obtain ⟨g,k,q⟩ := select h tu
  have read {x y} (m : Graph s g x y) : R x y := by
    obtain ⟨_,a,b,eq,r⟩ := (u _).mp (k _ m).2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact r
  refine ⟨g,?_,fun x y z hx hy v w => inj x y z hx hy (read v) (read w)⟩
  intro x hx
  obtain ⟨y,hy,_,v⟩ := q _ hx
  exact ⟨y,hy,v⟩

theorem sizedSub (h : Models s) (a : Sub s D J) : Sized s J D :=
  sized h Eq (by intro L; separate_fo h) (fun x hx => ⟨x,a _ hx,rfl⟩)
    (fun _ _ _ _ _ e f => e.trans f.symm)

theorem sizedProd (h : Models s) (pair : Pairing s J p)
    (prod : ProductSpace s A B D) (a : Sized s J A) (b : Sized s J B) : Sized s J D := by
  obtain ⟨e,se⟩ := a
  obtain ⟨f,sf⟩ := b
  let R := fun t z => ∃ x y i j, t = s.pair x y ∧ s.mem x A ∧ s.mem y B ∧
    s.mem i J ∧ s.mem j J ∧ Graph s e x i ∧ Graph s f y j ∧ Graph s p (s.pair i j) z
  apply sized h R (by intro L; separate_fo h)
  · intro t ht
    obtain ⟨x,y,hx,hy,rfl⟩ := (prod _).mp ht
    obtain ⟨i,hi,k⟩ := se.1 x hx
    obtain ⟨j,hj,l⟩ := sf.1 y hy
    obtain ⟨z,hz,g⟩ := pair.1 _ _ hi hj
    exact ⟨z,hz,x,y,i,j,rfl,hx,hy,hi,hj,(k _).mpr rfl,(l _).mpr rfl,g⟩
  · rintro _ _ z _ _ ⟨x,y,i,j,rfl,hx,hy,hi,hj,k,l,g⟩
      ⟨x',y',i',j',rfl,hx',hy',hi',hj',k',l',g'⟩
    obtain ⟨rfl,rfl⟩ := pair.2 _ _ _ _ _ hi hj hi' hj' g g'
    obtain rfl := se.2 _ _ _ hx hx' k k'
    obtain rfl := sf.2 _ _ _ hy hy' l l'
    rfl

def Finsets (s : Str M) (D T : M) := ∀ t, s.mem t T ↔ FinIn s D t

theorem finsets (h : Models s) (D : M) : ∃ T, Finsets s D T := by
  obtain ⟨P,p⟩ := h.power D
  obtain ⟨T,t⟩ : ∃ T, ∀ x, s.mem x T ↔ s.mem x P ∧ KFinite s x := by separate_fo h
  exact ⟨T,fun x => (t _).trans ⟨fun w => ⟨w.2,(p _).mp w.1⟩,
    fun w => ⟨(p _).mpr w.2,w.1⟩⟩⟩

end ZF.Alphabet

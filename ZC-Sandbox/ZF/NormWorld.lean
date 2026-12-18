import ZF.NormFormula
import ZF.LiftStep
import ZF.LiftGraphs

/-!
# Testing assignment predicates by families of labelled points

A point representing an assignment is a non-singleton. Each coordinate
is read along an available graph to a singleton representing its value.
Labels need not cover every point. To add one variable we pair the point
with the encoded value. The two members have different sorts, so
unordered pairs suffice. This avoids tuple lengths and external recursion
on the number of coordinates.
-/
namespace ZF.Code.Norm
open Stage Inc Shift Lift
variable {M : Type} (s : Str M) (b u r a : M)

def Maps (E x d : M) := s.mem x u ∧ s.mem d u ∧ Graph s E x d
def Image (E d : M) := ∃ x, Maps s u E x d

def Encoding (E : M) :=
  (∀ x, s.mem x u → ∃ d, Maps s u E x d) ∧
  (∀ x d y e, Maps s u E x d → Maps s u E y e → (x = y ↔ d = e)) ∧
  Unary s u r (Image s u E) ∧
  ∀ R, s.mem R u → ∃ Q, s.mem Q u ∧
    ∀ x d y e, Maps s u E x d → Maps s u E y e →
      (Edge s u r Q d e ↔ Edge s u r R x y)

def Sorted (E : M) := ∀ x d, Maps s u E x d → IsSingle s u r d
def Label (L t v : M) := s.mem t u ∧ s.mem v a ∧ Graph s L t v

def World (E L : M) :=
  Encoding s u r E ∧ Sorted s u r E ∧
  (∀ t v, Label s u a L t v → ¬ IsSingle s u r t) ∧
  ∀ i, (store s b).num i → ∃ R, s.mem R u ∧
    ∀ t v x d, Label s u a L t v → Maps s u E x d →
      (Edge s u r R t d ↔ Graph s v i x)

def Available (P : M) :=
  ∀ E L, World s b u r a E L → ∃ A, s.mem A u ∧
    ∀ t v, Label s u a L t v → (Graph s r t A ↔ s.mem v P)

variable {s b u r a} {E L x y d e t v G P Q : M}

theorem codeTwo (z : CodeModels s) (X Y : M) (p : M → M → Prop)
    (sep : ∀ B, ∃ f, ∀ m, s.mem m f ↔ s.mem m B ∧ ∃ x y, m = c s x y ∧ p x y) :
    ∃ f, ∀ x y, s.mem x X → s.mem y Y → (Graph s f x y ↔ p x y) := by
  obtain ⟨B,hB⟩ := TreeRec.pairBox z X Y
  obtain ⟨f,v⟩ := sep B
  refine ⟨f,fun x y hx hy => (v _).trans ⟨?_,fun h => ⟨hB _ _ hx hy,x,y,rfl,h⟩⟩⟩
  rintro ⟨_,i,j,eq,h⟩
  obtain ⟨rfl,rfl⟩ := z.pair_inj.mp eq
  exact h

theorem different (ht : ¬ IsSingle s u r t) (hd : IsSingle s u r d) : t ≠ d :=
  fun h => ht (h.symm ▸ hd)

theorem not_single_pair {p : M} (ht : s.mem t u) (hd : s.mem d u) (ne : t ≠ d)
    (q : Pair s u r t d p) : ¬ IsSingle s u r p := by
  rintro ⟨x,_,v⟩
  exact ne (((v _ ht).mp ((q _ ht).mpr (.inl rfl))).trans
    ((v _ hd).mp ((q _ hd).mpr (.inr rfl))).symm)

theorem allUnary (w : Basis s u r) : Unary s u r (fun _ => True) := by
  obtain ⟨x,hx⟩ := w.2.1
  have h := mem_unary (r:=r) hx
  exact unary_iff (join w h (compl w h)) fun _ _ => iff_true_intro (Classical.em _)

end ZF.Code.Norm

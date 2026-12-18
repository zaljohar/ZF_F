import ZF.AutoSep

/-! Basic operations and the internal von Neumann natural numbers.
Induction requires a formula in the first-order language. -/

namespace ZF
namespace Models
variable {M : Type} {s : Str M}

theorem binUnion (h : Models s) (x y : M) :
    ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ s.mem t y := by
  obtain ⟨p,hp⟩ := h.pairing x y
  obtain ⟨z,hz⟩ := h.union p
  refine ⟨z,fun t => (hz t).trans ?_⟩
  constructor
  · rintro ⟨a,ha,ht⟩
    rcases (hp a).mp ha with rfl|rfl
    · exact .inl ht
    · exact .inr ht
  · rintro (hx|hy)
    · exact ⟨x,(hp x).mpr (.inl rfl),hx⟩
    · exact ⟨y,(hp y).mpr (.inr rfl),hy⟩

theorem adjoin (h : Models s) (x a : M) :
    ∃ z, ∀ t, s.mem t z ↔ s.mem t x ∨ t = a := by
  obtain ⟨p,hp⟩ := h.pairing a a
  obtain ⟨z,hz⟩ := h.binUnion x p
  exact ⟨z,fun t => by simp [hz,hp]⟩

theorem mem_irrefl (h : Models s) (x : M) : ¬ s.mem x x := by
  obtain ⟨p,hp⟩ := h.pairing x x
  have hx := (hp x).mpr (.inl rfl)
  obtain ⟨y,hy,hm⟩ := h.foundation p ⟨x,hx⟩
  have he : y = x := ((hp y).mp hy).elim id id
  subst y
  exact fun hxx => hm x hxx hx

end Models

namespace Stage
open Function
variable {M : Type} (s : Str M)

def Succ (n k : M) := ∀ t, s.mem t k ↔ s.mem t n ∨ t = n
def Ind (A : M) := s.mem s.zero A ∧ ∀ n, s.mem n A → ∃ k, s.mem k A ∧ Succ s n k
def Num (n : M) := ∀ A, Ind s A → s.mem n A
def Up (n i : M) := i = n ∨ s.mem i n
def Tr (n : M) := ∀ i j, s.mem i n → s.mem j i → s.mem j n
def Next (n : M) := ∀ i k, s.mem i n → Succ s i k → Up s n k

def Graph (f i x : M) := s.mem (s.pair i x) f

variable {s}

theorem succEq (h : Models s) {i k l : M} (hk : Succ s i k) (hl : Succ s i l) : k = l :=
  h.ext fun j => (hk j).trans (hl j).symm

theorem succMem {n k : M} (hk : Succ s n k) : s.mem n k :=
  (hk n).mpr (.inr rfl)

theorem numZero (s : Str M) : Num s s.zero := fun _ ha => ha.1

theorem succNum (h : Models s) {i k : M} (hi : Num s i) (hk : Succ s i k) : Num s k := by
  intro a ha
  obtain ⟨l,hl,he⟩ := ha.2 i (hi a ha)
  exact (succEq h he hk) ▸ hl

/-- Only formulas with a verified first-order representation are eligible
for induction over the model's numbers. Slot zero carries the index. -/
theorem numInd {r : Nat} {P : {X : Type} → Str X → (Nat → X) → Prop}
    (h : Models s) (q : Relation r P) (v : Nat → M)
    (hz : P s (update v 0 s.zero))
    (hs : ∀ n k, Succ s n k → P s (update v 0 n) → P s (update v 0 k))
    (n : M) (hn : Num s n) : P s (update v 0 n) := by
  obtain ⟨A,ha,hsA⟩ := h.infinity
  obtain ⟨B,hB⟩ := separate h q A v
  have hI : Ind s B := by
    refine ⟨(hB _).mpr ⟨ha,hz⟩,fun i hi => ?_⟩
    obtain ⟨hai,hpi⟩ := (hB _).mp hi
    obtain ⟨k,hak,hk⟩ := hsA i hai
    exact ⟨k,(hB _).mpr ⟨hak,hs i k hk hpi⟩,hk⟩
  exact ((hB n).mp (hn B hI)).2

theorem strip {n k i : M} (ht : Tr s n) (hi : Up s n i) (hk : s.mem k i) :
    s.mem k n := by
  rcases hi with rfl|hi
  · exact hk
  · exact ht _ _ hi hk

theorem succTr {n k : M} (hk : Succ s n k) (ht : Tr s n) : Tr s k := by
  intro i j hi hj
  apply (hk j).mpr
  left
  exact strip ht ((hk i).mp hi).symm hj

theorem promote {n k i : M} (hk : Succ s n k) (hi : Up s n i) : s.mem i k :=
  (hk i).mpr hi.symm

/-- The least inductive set is obtained by Separation inside an inductive set. -/
def Omega (s : Str M) (N : M) := ∀ i, s.mem i N ↔ Num s i

theorem numbers (h : Models s) : ∃ N, Omega s N := by
  obtain ⟨A,hA⟩ : ∃ A, Ind s A := h.infinity
  obtain ⟨N,hN⟩ : ∃ N, ∀ i, s.mem i N ↔ s.mem i A ∧ Num s i := by separate_fo h
  exact ⟨N,fun i => (hN i).trans ⟨And.right,fun hi => ⟨hi A hA,hi⟩⟩⟩

def Good (s : Str M) (n : M) := Tr s n ∧ Up s n s.zero ∧ Next s n

theorem numGood (h : Models s) {n : M} (hn : Num s n) : Good s n := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ i, s.mem i A ↔ s.mem i N ∧ Good s i := by separate_fo h
  have ind : Ind s A := by
    constructor
    · exact (hA _).mpr ⟨(hN _).mpr (numZero s),fun i _ hi => (h.empty i hi).elim,
        .inl rfl, fun i _ hi => (h.empty i hi).elim⟩
    intro i hi
    obtain ⟨ni,tr,z,cl⟩ := (hA _).mp hi
    obtain ⟨k,hk⟩ := h.adjoin i i
    refine ⟨k,(hA _).mpr ⟨(hN _).mpr (succNum h ((hN _).mp ni) hk),
      succTr hk tr,.inr (promote hk z),?_⟩,hk⟩
    intro x y hx hy
    rcases (hk x).mp hx with hx|rfl
    · exact .inr (promote hk (cl x y hx hy))
    · exact .inl (succEq h hy hk)
  exact ((hA n).mp (hn A ind)).2

theorem numLt (h : Models s) {i j : M} (ni : Num s i) (hj : s.mem j i) : Num s j := by
  obtain ⟨X,hX⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z X ∧
      ∀ y, s.mem y z → s.mem y X := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hX _).mpr (numZero s),fun y hy => (h.empty y hy).elim⟩,?_⟩
    intro a ha
    obtain ⟨na,ht⟩ := (hA a).mp ha
    obtain ⟨k,hk⟩ := h.adjoin a a
    refine ⟨k,(hA k).mpr ⟨(hX k).mpr (succNum h ((hX a).mp na) hk),?_⟩,hk⟩
    intro y hy
    rcases (hk y).mp hy with hey|rfl
    · exact ht _ hey
    · exact na
  exact (hX j).mp (((hA i).mp (ni A ind)).2 j hj)

theorem splitNum (h : Models s) {i : M} (ni : Num s i) :
    i = s.zero ∨ ∃ j, Num s j ∧ Succ s j i := by
  obtain ⟨X,hX⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z X ∧
      (z = s.zero ∨ ∃ j, s.mem j X ∧ Succ s j z) := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hX _).mpr (numZero s),.inl rfl⟩,?_⟩
    intro a ha
    have na := ((hA a).mp ha).1
    obtain ⟨k,hk⟩ := h.adjoin a a
    exact ⟨k,(hA k).mpr ⟨(hX k).mpr (succNum h ((hX a).mp na) hk),.inr ⟨a,na,hk⟩⟩,hk⟩
  simpa only [show ∀ i, s.mem i X ↔ Num s i from hX] using ((hA i).mp (ni A ind)).2

end Stage
end ZF

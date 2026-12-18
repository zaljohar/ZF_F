import ZF.MatchHorizon

/-!
# A four-level tagged factor

Lower points form level 0. Upper points are sets of lower points and
sit at level 1. Level 2 consists of sets of upper points, and level 3
of sets of level-2 objects. Membership only goes one step upwards.
Level-2 and level-3 objects represent lower and upper graphs respectively.
-/
namespace ZF.Factor
open Stage
variable {M : Type} (s : Str M)
set_option maxHeartbeats 3000000

def Layer (X Y D E i j : M) :=
  (∀ x, s.mem x X → s.mem (s.pair i x) D) ∧
  (∀ y, s.mem y Y → s.mem (s.pair j y) D) ∧
  (∀ x q, Graph s E (s.pair i x) q ↔
      ∃ y, q = s.pair j y ∧ s.mem x X ∧ s.mem y Y ∧ s.mem x y) ∧
  (∀ p y, Graph s E p (s.pair j y) ↔
      ∃ x, p = s.pair i x ∧ s.mem x X ∧ s.mem y Y ∧ s.mem x y)

def Step (X Y i j p q : M) :=
  ∃ x y, p = s.pair i x ∧ q = s.pair j y ∧ s.mem x X ∧ s.mem y Y ∧ s.mem x y

variable {s} {X Y L T D E i j k l x y p q : M}

theorem layers (h : Models s) (X Y L T : M) :
    ∃ D E i j k l, Layer s X Y D E i j ∧ Layer s Y L D E j k ∧ Layer s L T D E k l := by
  let i := s.zero
  let j := s.pair i i
  let k := s.pair j i
  let l := s.pair j j
  have ji : j ≠ i := h.pair_ne_zero _ _
  have ki : k ≠ i := h.pair_ne_zero _ _
  have kj : k ≠ j := fun e => ji (h.pair_inj.mp e).1
  have lj : l ≠ j := fun e => ji (h.pair_inj.mp e).1
  have lk : l ≠ k := fun e => ji (h.pair_inj.mp e).2
  obtain ⟨A,a⟩ := h.pairing i j
  obtain ⟨B,b⟩ := h.pairing k l
  obtain ⟨C,c⟩ := h.binUnion A B
  obtain ⟨P,r⟩ := h.binUnion X Y
  obtain ⟨Q,t⟩ := h.binUnion L T
  obtain ⟨V,v⟩ := h.binUnion P Q
  obtain ⟨D,d⟩ := pairBox h C V
  obtain ⟨R,r'⟩ := pairBox h D D
  have dX : ∀ x, s.mem x X → s.mem (s.pair i x) D :=
    fun _ m => d _ _ ((c _).mpr (.inl ((a _).mpr (.inl rfl)))) ((v _).mpr (.inl ((r _).mpr (.inl m))))
  have dY : ∀ x, s.mem x Y → s.mem (s.pair j x) D :=
    fun _ m => d _ _ ((c _).mpr (.inl ((a _).mpr (.inr rfl)))) ((v _).mpr (.inl ((r _).mpr (.inr m))))
  have dL : ∀ x, s.mem x L → s.mem (s.pair k x) D :=
    fun _ m => d _ _ ((c _).mpr (.inr ((b _).mpr (.inl rfl)))) ((v _).mpr (.inr ((t _).mpr (.inl m))))
  have dT : ∀ x, s.mem x T → s.mem (s.pair l x) D :=
    fun _ m => d _ _ ((c _).mpr (.inr ((b _).mpr (.inr rfl)))) ((v _).mpr (.inr ((t _).mpr (.inr m))))
  obtain ⟨E,e⟩ : ∃ E, ∀ z, s.mem z E ↔ s.mem z R ∧
      ∃ p q, z = s.pair p q ∧
        (Step s X Y i j p q ∨ Step s Y L j k p q ∨ Step s L T k l p q) := by separate_fo h
  have read (p q : M) : Graph s E p q ↔
      Step s X Y i j p q ∨ Step s Y L j k p q ∨ Step s L T k l p q := by
    refine (e _).trans ⟨?_,fun m => ⟨?_,p,q,rfl,m⟩⟩
    · rintro ⟨_,_,_,eq,z⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact z
    · rcases m with ⟨x,y,rfl,rfl,m,n,_⟩|⟨x,y,rfl,rfl,m,n,_⟩|⟨x,y,rfl,rfl,m,n,_⟩
      · exact r' _ _ (dX _ m) (dY _ n)
      · exact r' _ _ (dY _ m) (dL _ n)
      · exact r' _ _ (dL _ m) (dT _ n)
  refine ⟨D,E,i,j,k,l,⟨dX,dY,?_,?_⟩,⟨dY,dL,?_,?_⟩,⟨dL,dT,?_,?_⟩⟩
  all_goals
    intro u w
    simp only [read,Step,h.pair_inj,ji,ki,kj,lj,lk,Ne.symm ji,Ne.symm ki,Ne.symm kj,
      Ne.symm lj,Ne.symm lk, false_and,true_and,exists_false,or_false,false_or]
    simp [and_assoc,and_left_comm,and_comm]

end ZF.Factor

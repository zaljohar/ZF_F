import NF.Omega
import ZF.CodeSep

/-! An alternative proof predicate. Imports stop before ZF.Conclusion.
A certificate is an internally finite set of labelled facts, with an internal
natural number bounding the line levels. Every fact must follow by one rule using facts with smaller
labels. Membership orders dependencies. -/
namespace ZF.Code.Finite.Ranked
open Compile SetAx
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
variable {M : Type} (s : Str M)

def SubsetOf (P U : M) := ∀ x, s.mem x P → s.mem x U
def Insert (A x B : M) := ∀ z, s.mem z B ↔ s.mem z A ∨ z = x
def Merge (A B C : M) := ∀ z, s.mem z C ↔ s.mem z A ∨ s.mem z B

/-- Kuratowski finiteness, allowing any ambient superset. -/
def KFin (P : M) : Prop :=
  ∀ U A, SubsetOf s P U → s.mem s.zero A →
    (∀ b x z, s.mem b A → s.mem x U → Insert s b x z → s.mem z A) → s.mem P A

def Entry (P i x : M) := s.mem (s.pair i x) P
def Before (P i x : M) := ∃ j, s.mem j i ∧ Entry s P j x
/-- Some enabled instance concludes x. -/
def Fires (P i x : M) :=
  ¬ Step s (facts s (Before s P i)) (facts s (fun z => z ≠ x))

def Good (P L : M) : Prop :=
  KFin s P ∧ Stage.Num s L ∧
  (∀ y, s.mem y P → ∃ i x, y = s.pair i x) ∧
  (∀ i x, Entry s P i x → s.mem i L ∧ Fires s P i x)

def HasProof (x : M) := ∃ P L i, Good s P L ∧ Entry s P i x
def NoProof := ¬ HasProof s (bad s)

variable {s} {P Q R L U V i j x y : M}

theorem fin_zero (_h : CodeModels s) : KFin s s.zero := fun _ _ _ e _ => e

theorem fin_insert (hp : KFin s P) (hi : Insert s P x Q) : KFin s Q := by
  intro W A sub e ins
  exact ins P x Q (hp W A (fun z a => sub z ((hi z).mpr (.inl a))) e ins)
    (sub x ((hi x).mpr (.inr rfl))) hi

theorem fin_merge (h : CodeModels s) (hp : KFin s P) (hq : KFin s Q)
    (hu : Merge s P Q R) : KFin s R := by
  intro W A sub e ins
  obtain ⟨pw,hpw⟩ := h.power W
  have sep : ∃ B, ∀ b, s.mem b B ↔ s.mem b pw ∧ ∃ z, Merge s P b z ∧ s.mem z A := by
    code_sep h
  obtain ⟨B,hB⟩ := sep
  have pA := hp W A (fun z a => sub z ((hu z).mpr (.inl a))) e ins
  have qB : s.mem Q B := by
    apply hq W B (fun z a => sub z ((hu z).mpr (.inr a)))
    · refine (hB _).mpr ⟨(hpw _).mpr (fun z hz => (h.empty z hz).elim),P,?_,pA⟩
      exact fun z => ⟨Or.inl,fun h1 => h1.resolve_right (h.empty z)⟩
    · intro b a c bB aW add
      obtain ⟨bw,z,uz,zA⟩ := (hB _).mp bB
      obtain ⟨t,ht⟩ := h.adjoin z a
      refine (hB _).mpr ⟨(hpw _).mpr ?_,t,?_,ins z a t zA aW ht⟩
      · intro u uc
        rcases (add _).mp uc with ub|rfl
        · exact (hpw _).mp bw u ub
        · exact aW
      · intro u
        rw [ht,uz,add,or_assoc]
  obtain ⟨_,z,hz,mz⟩ := (hB _).mp qB
  have ze : z = R := h.ext fun u => (hz u).trans (hu u).symm
  exact ze ▸ mz

theorem before_mono (le : SubsetOf s P Q) (b : Before s P i x) : Before s Q i x := by
  obtain ⟨k,hk,hx⟩ := b
  exact ⟨k,hk,le _ hx⟩

theorem fires_mono (le : SubsetOf s P Q) (b : Fires s P i x) : Fires s Q i x :=
  fun f => b (step_mono (fun _ p => before_mono le p) (fun _ a => a) f)

/-- Only the numerical laws needed for assigning levels. -/
structure Frame (s : Str M) : Prop extends CodeModels s where
  next : ∀ a b, Stage.Num s a → Insert s a a b → Stage.Num s b
  join : ∀ a b c, Stage.Num s a → Stage.Num s b → Merge s a b c → Stage.Num s c

theorem frame {t : Str M} {H G : M} (m : Models s) (a : Admissible s H G)
    (it : Interprets s H G t) : Frame t := by
  refine ⟨it.core m a,?_,?_⟩
  · unfold Stage.Num Stage.Ind Stage.Succ Insert
    rw [it.1,it.2.1]
    exact fun _ _ en add => Stage.succNum m en add
  · unfold Stage.Num Stage.Ind Stage.Succ Merge
    rw [it.1,it.2.1]
    intro u v w nu nv hu
    obtain ⟨N,onum⟩ := Stage.numbers m
    have sub {j k : M} (hk : Stage.Num s k) (l : Stage.Up s k j) :
        ∀ z, s.mem z j → s.mem z k := by
      rcases l with rfl|lj
      · exact fun _ z => z
      · exact fun z => (Stage.numGood m hk).1 _ z lj
    rcases compare m onum ((onum _).mpr nu) ((onum _).mpr nv) with l|l
    · have e : w = v := m.ext fun z =>
        (hu z).trans ⟨fun zz => zz.elim (sub nv l z) id, Or.inr⟩
      exact e.symm ▸ nv
    · have e : w = u := m.ext fun z =>
        (hu z).trans ⟨fun zz => zz.elim id (sub nu l z), Or.inl⟩
      exact e.symm ▸ nu

theorem empty_good (h : Frame s) : Good s s.zero s.zero :=
  ⟨fin_zero h.toCodeModels,Stage.numZero s,fun _ e => (h.empty _ e).elim,fun _ _ e => (h.empty _ e).elim⟩

theorem merge_good (h : Frame s) (a : Good s P L) (b : Good s Q U)
    (m : Merge s P Q R) (n : Merge s L U V) : Good s R V := by
  refine ⟨fin_merge h.toCodeModels a.1 b.1 m,h.join _ _ _ a.2.1 b.2.1 n,?_,?_⟩
  · intro z az
    exact ((m _).mp az).elim (a.2.2.1 z) (b.2.2.1 z)
  · intro k z e
    rcases (m _).mp e with e1|e2
    · obtain ⟨l,f⟩ := a.2.2.2 _ _ e1
      exact ⟨(n _).mpr (.inl l),fires_mono (fun _ d => (m _).mpr (.inl d)) f⟩
    · obtain ⟨l,f⟩ := b.2.2.2 _ _ e2
      exact ⟨(n _).mpr (.inr l),fires_mono (fun _ d => (m _).mpr (.inr d)) f⟩

theorem append (h : Frame s) (a : Good s P L) (f : Fires s P L x) : HasProof s x := by
  obtain ⟨A,m⟩ := h.adjoin P (s.pair L x)
  obtain ⟨B,n⟩ := h.adjoin L L
  have sub : SubsetOf s P A := fun _ d => (m _).mpr (.inl d)
  refine ⟨A,B,L,⟨fin_insert a.1 m,h.next _ _ a.2.1 n,?_,?_⟩,(m _).mpr (.inr rfl)⟩
  · intro z hz
    exact ((m _).mp hz).elim (a.2.2.1 z) (fun d => ⟨L,x,d⟩)
  · intro k z e
    rcases (m _).mp e with e1|e2
    · obtain ⟨l,t⟩ := a.2.2.2 _ _ e1
      exact ⟨(n _).mpr (.inl l),fires_mono sub t⟩
    · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e2
      exact ⟨(n _).mpr (.inr rfl),fires_mono sub f⟩

theorem prepare (h : Frame s) (xs : List M) (v : ∀ z ∈ xs, HasProof s z) :
    ∃ P L, Good s P L ∧ ∀ z ∈ xs, Before s P L z := by
  induction xs with
  | nil => exact ⟨_,_,empty_good h,by simp⟩
  | cons a xs ih =>
    obtain ⟨A,B,k,m,e⟩ := v a (.head _)
    obtain ⟨C,D,n,t⟩ := ih (fun _ hz => v _ (.tail _ hz))
    obtain ⟨R,r⟩ := h.binUnion A C
    obtain ⟨V,w⟩ := h.binUnion B D
    refine ⟨R,V,merge_good h m n r w,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|inxs
    · exact ⟨k,(w _).mpr (.inl (m.2.2.2 _ _ e).1),(r _).mpr (.inl e)⟩
    · obtain ⟨j,jD,jz⟩ := t z inxs
      exact ⟨j,(w _).mpr (.inr jD),(r _).mpr (.inr jz)⟩

def Regular (t : Str M) :=
  ∀ A, (∃ x, t.mem x A) → ∃ x, t.mem x A ∧ ∀ y, t.mem y x → ¬ t.mem y A

theorem sound_any (h : CodeModels s) (reg : Regular s) {b : M}
    (bc : Closed s (store s b))
    {A B k : M} (g : ∀ i z, Entry s A i z → s.mem i B ∧ Fires s A i z)
    (e : Entry s A k x) : s.mem x b := by
  have sep : ∃ K, ∀ i, s.mem i K ↔ s.mem i B ∧ ∃ z, Entry s A i z ∧ ¬ s.mem z b := by
    code_sep h
  obtain ⟨K,hK⟩ := sep
  apply Classical.byContradiction
  intro n
  obtain ⟨u,hu,mini⟩ := reg K ⟨k,(hK _).mpr ⟨(g _ _ e).1,x,e,n⟩⟩
  obtain ⟨_,z,hz,nz⟩ := (hK _).mp hu
  have prior : ∀ w, Before s A u w → s.mem w b := by
    rintro w ⟨j,ju,jw⟩
    exact Classical.byContradiction fun badw =>
      mini j ju ((hK _).mpr ⟨(g _ _ jw).1,w,jw,badw⟩)
  exact (g _ _ hz).2 (step_mono (R := fun w => s.mem w b) prior
    (fun w d eq => nz (eq ▸ d)) bc)


theorem sound_line (h : CodeModels s) (reg : Regular s) {b : M}
    (bc : Closed s (store s b)) (pr : HasProof s x) : s.mem x b := by
  obtain ⟨_,_,_,g,e⟩ := pr
  exact sound_any h reg bc g.2.2.2 e

variable {H b : M} (h : Frame s)
  (hzero : s.mem (o s) H)
  (hc : ∀ x y, s.mem (c s x y) H ↔ s.mem x H ∧ s.mem y H)
  (hb : ∀ t, s.mem t b ↔ s.mem t H ∧ HasProof s t)

include h hb in
theorem fire0 {t : M} 
    (ht : s.mem t H)
    (step : ∀ P L, Step s (facts s (Before s P L)) (facts s (fun z => z ≠ t)) →
      t ≠ t) : s.mem t b := by
  have all : ∀ z ∈ [], HasProof s z := by
    simp
  obtain ⟨A,B,g,f⟩ := prepare h _ all
  exact (hb _).mpr ⟨ht,append h g (fun st => step A B st  rfl)⟩

include h hb in
theorem fire1 {a0 t : M} (pa0 : s.mem a0 b)
    (ht : s.mem t H)
    (step : ∀ P L, Step s (facts s (Before s P L)) (facts s (fun z => z ≠ t)) →
      Before s P L a0 → t ≠ t) : s.mem t b := by
  have all : ∀ z ∈ [a0], HasProof s z := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl
    · exact ((hb _).mp pa0).2
  obtain ⟨A,B,g,f⟩ := prepare h _ all
  exact (hb _).mpr ⟨ht,append h g (fun st => step A B st (f a0 (by simp)) rfl)⟩

include h hb in
theorem fire2 {a0 a1 t : M} (pa0 : s.mem a0 b) (pa1 : s.mem a1 b)
    (ht : s.mem t H)
    (step : ∀ P L, Step s (facts s (Before s P L)) (facts s (fun z => z ≠ t)) →
      Before s P L a0 → Before s P L a1 → t ≠ t) : s.mem t b := by
  have all : ∀ z ∈ [a0,a1], HasProof s z := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ((hb _).mp pa0).2
    · exact ((hb _).mp pa1).2
  obtain ⟨A,B,g,f⟩ := prepare h _ all
  exact (hb _).mpr ⟨ht,append h g (fun st => step A B st (f a0 (by simp)) (f a1 (by simp)) rfl)⟩

include h hb in
theorem fire3 {a0 a1 a2 t : M} (pa0 : s.mem a0 b) (pa1 : s.mem a1 b) (pa2 : s.mem a2 b)
    (ht : s.mem t H)
    (step : ∀ P L, Step s (facts s (Before s P L)) (facts s (fun z => z ≠ t)) →
      Before s P L a0 → Before s P L a1 → Before s P L a2 → t ≠ t) : s.mem t b := by
  have all : ∀ z ∈ [a0,a1,a2], HasProof s z := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact ((hb _).mp pa0).2
    · exact ((hb _).mp pa1).2
    · exact ((hb _).mp pa2).2
  obtain ⟨A,B,g,f⟩ := prepare h _ all
  exact (hb _).mpr ⟨ht,append h g (fun st => step A B st (f a0 (by simp)) (f a1 (by simp)) (f a2 (by simp)) rfl)⟩

include h hb in
theorem fire4 {a0 a1 a2 a3 t : M} (pa0 : s.mem a0 b) (pa1 : s.mem a1 b) (pa2 : s.mem a2 b) (pa3 : s.mem a3 b)
    (ht : s.mem t H)
    (step : ∀ P L, Step s (facts s (Before s P L)) (facts s (fun z => z ≠ t)) →
      Before s P L a0 → Before s P L a1 → Before s P L a2 → Before s P L a3 → t ≠ t) : s.mem t b := by
  have all : ∀ z ∈ [a0,a1,a2,a3], HasProof s z := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ((hb _).mp pa0).2
    · exact ((hb _).mp pa1).2
    · exact ((hb _).mp pa2).2
    · exact ((hb _).mp pa3).2
  obtain ⟨A,B,g,f⟩ := prepare h _ all
  exact (hb _).mpr ⟨ht,append h g (fun st => step A B st (f a0 (by simp)) (f a1 (by simp)) (f a2 (by simp)) (f a3 (by simp)) rfl)⟩

include h hzero hb hc in
/-- The proof assembly below follows the projection order of NF.LeastCore.reach_closed.
Here each projection constructs a new line of an internally finite proof. -/
theorem proof_closed : Closed s (store s b) := by
  have core := h

  have hall := closed_all hzero hc
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · refine fire0 core hb (hall.1.1) ?_
    intro u zR hh
    exact hh.1.1
  · intro i h0
    refine fire1 core hb h0 (hall.1.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.1.2.1 i p0
  · refine fire0 core hb (hall.1.2.2.1) ?_
    intro u zR hh
    exact hh.1.2.2.1
  · intro i j h0 h1
    refine fire2 core hb h0 h1 (hall.1.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.1 i j p0 p1
  · intro i j h0 h1
    refine fire2 core hb h0 h1 (hall.1.2.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.1 i j p0 p1
  · intro p q h0 h1
    refine fire2 core hb h0 h1 (hall.1.2.2.2.2.2.1 p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.1 p q p0 p1
  · intro p h0
    refine fire1 core hb h0 (hall.1.2.2.2.2.2.2.1 p ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.1.2.2.2.2.2.2.1 p p0
  · refine fire0 core hb (hall.1.2.2.2.2.2.2.2.1) ?_
    intro u zR hh
    exact hh.1.2.2.2.2.2.2.2.1
  · intro p g h0 h1
    refine fire2 core hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.1 p g ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.1 p g p0 p1
  · intro p g h0 h1
    refine fire2 core hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.2.1 p g ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.2.1 p g p0 p1
  · intro p q g h0 h1
    refine fire2 core hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.2.2.1 p q g ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.2.2.1 p q g p0 p1
  · intro g h0
    refine fire1 core hb h0 (hall.1.2.2.2.2.2.2.2.2.2.2.2.1 g ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.1.2.2.2.2.2.2.2.2.2.2.2.1 g p0
  · intro p g h h0 h1
    refine fire2 core hb h0 h1 (hall.1.2.2.2.2.2.2.2.2.2.2.2.2 p g h ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.1.2.2.2.2.2.2.2.2.2.2.2.2 p g h p0 p1
  · refine fire0 core hb (hall.2.1.1) ?_
    intro u zR hh
    exact hh.2.1.1
  · intro k m h0 h1
    refine fire2 core hb h0 h1 (hall.2.1.2.1 k m ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.1.2.1 k m p0 p1
  · intro m h0
    refine fire1 core hb h0 (hall.2.1.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.1.2.2.1 m p0
  · intro i h0
    refine fire1 core hb h0 (hall.2.1.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.1.2.2.2.1 i p0
  · intro i h0
    refine fire1 core hb h0 (hall.2.1.2.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.1.2.2.2.2.1 i p0
  · refine fire0 core hb (hall.2.1.2.2.2.2.2) ?_
    intro u zR hh
    exact hh.2.1.2.2.2.2.2
  · intro i h0
    refine fire1 core hb h0 (hall.2.2.1.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.1 i p0
  · intro k m h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.1.2.1 k m ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.1 k m p0 p1
  · intro k m i j h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.1.2.2.1 k m i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.2.1 k m i j p0 p1
  · intro m h0
    refine fire1 core hb h0 (hall.2.2.1.2.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.1 m p0
  · intro m i j h0
    refine fire1 core hb h0 (hall.2.2.1.2.2.2.2.1 m i j ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.1 m i j p0
  · intro i h0
    refine fire1 core hb h0 (hall.2.2.1.2.2.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.2.1 i p0
  · intro i j h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.1.2.2.2.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.2.2.2.2.2.1 i j p0 p1
  · intro i h0
    refine fire1 core hb h0 (hall.2.2.1.2.2.2.2.2.2.2.1 i ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.2.2.2.1 i p0
  · intro i j h0 h1 h2
    refine fire2 core hb h0 h1 (hall.2.2.1.2.2.2.2.2.2.2.2.1 i j ((hb _).mp h0).1 ((hb _).mp h1).1 h2) ?_
    intro u zR hh p0 p1
    exact hh.2.2.1.2.2.2.2.2.2.2.2.1 i j p0 p1 h2
  · intro j h0
    refine fire1 core hb h0 (hall.2.2.1.2.2.2.2.2.2.2.2.2 j ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.1.2.2.2.2.2.2.2.2.2 j p0
  · intro m h0
    refine fire1 core hb h0 (hall.2.2.2.1.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.1 m p0
  · intro m i j a b h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.1 m i j a b ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.1 m i j a b p0 p1
  · intro m i j a b h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.2.1 m i j a b ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.1 m i j a b p0 p1
  · intro m p q a b h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.2.2.1 m p q a b ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.1 m p q a b p0 p1
  · intro m p q h0
    refine fire1 core hb h0 (hall.2.2.2.1.2.2.2.2.1 m p q ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.2.2.2.2.1 m p q p0
  · intro m h0
    refine fire1 core hb h0 (hall.2.2.2.1.2.2.2.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.2.2.2.2.2.1 m p0
  · intro m p q g h h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.1 m p q g h ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.1 m p q g h p0 p1
  · intro m h0
    refine fire1 core hb h0 (hall.2.2.2.1.2.2.2.2.2.2.2.1 m ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.1.2.2.2.2.2.2.2.1 m p0
  · intro m i j a h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.1 m i j a ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.1 m i j a p0 p1
  · intro m i j a h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.2.1 m i j a ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.2.1 m i j a p0 p1
  · intro m p q h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 m p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 m p q p0 p1
  · intro m p k h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2 m p k ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2 m p k p0 p1
  · intro p g h0
    refine fire1 core hb h0 (hall.2.2.2.2.1 p g ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.1 p g p0
  · intro g h p h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.2.2.1 g h p ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.1 g h p p0 p1
  · intro m g h p q h0 h1 h2
    refine fire3 core hb h0 h1 h2 (hall.2.2.2.2.2.2.1 m g h p q ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1) ?_
    intro u zR hh p0 p1 p2
    exact hh.2.2.2.2.2.2.1 m g h p q p0 p1 p2
  · intro g p q h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.2.2.2.2.1 g p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.1 g p q p0 p1
  · intro g p h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.2.2.2.2.2.1 g p ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.2.1 g p p0 p1
  · intro g p h0
    refine fire1 core hb h0 (hall.2.2.2.2.2.2.2.2.2.1 g p ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.2.2.2.2.2.1 g p p0
  · intro g p q h0
    refine fire1 core hb h0 (hall.2.2.2.2.2.2.2.2.2.2.1 g p q ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.2.2.2.2.2.2.1 g p q p0
  · intro g p q h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.2.2.2.2.2.2.2.2.1 g p q ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.2.2.2.2.1 g p q p0 p1
  · intro g p i a h0 h1 h2
    refine fire3 core hb h0 h1 h2 (hall.2.2.2.2.2.2.2.2.2.2.2.2.1 g p i a ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1) ?_
    intro u zR hh p0 p1 p2
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.1 g p i a p0 p1 p2
  · intro g h p q b h0 h1 h2 h3
    refine fire4 core hb h0 h1 h2 h3 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g h p q b ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1 ((hb _).mp h3).1) ?_
    intro u zR hh p0 p1 p2 p3
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g h p q b p0 p1 p2 p3
  · intro g i h0 h1
    refine fire2 core hb h0 h1 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i ((hb _).mp h0).1 ((hb _).mp h1).1) ?_
    intro u zR hh p0 p1
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i p0 p1
  · intro g i j p a b h0 h1 h2 h3
    refine fire4 core hb h0 h1 h2 h3 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i j p a b ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1 ((hb _).mp h3).1) ?_
    intro u zR hh p0 p1 p2 p3
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g i j p a b p0 p1 p2 p3
  · intro g h0
    refine fire1 core hb h0 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g ((hb _).mp h0).1) ?_
    intro u zR hh p0
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g p0
  · intro g m p i q h0 h1 h2 h3
    refine fire4 core hb h0 h1 h2 h3 (hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g m p i q ((hb _).mp h0).1 ((hb _).mp h1).1 ((hb _).mp h2).1 ((hb _).mp h3).1) ?_
    intro u zR hh p0 p1 p2 p3
    exact hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g m p i q p0 p1 p2 p3


theorem table_iff (core : Frame s) (reg : Regular s) :
    ConNF s ↔ NoProof s := by
  constructor
  · rintro ⟨B,hB,n⟩ proof
    exact n (sound_line core.toCodeModels reg hB proof)
  · intro n
    obtain ⟨D,d⟩ := domain_exists core.toCodeSpace
    have sep : ∃ B, ∀ z, s.mem z B ↔ s.mem z D ∧ HasProof s z := by
      code_sep core.toCodeModels
    obtain ⟨B,hB⟩ := sep
    exact ⟨B,proof_closed core d.1 d.2.1 hB,fun z => n ((hB _).mp z).2⟩

theorem each_coding {t : Str M} {G : M} (m : Models s) (a : Admissible s H G)
    (i : Interprets s H G t) : ConNF t ↔ NoProof t := by
  apply table_iff (frame m a i)
  unfold Regular
  rw [i.1]
  exact m.foundation

def noSentence : Sentence NoProof := by reify_fo
theorem no_closed : noSentence.form.Closed := by check_fo_closed
def NoRankedProof := purify (existsCoding noSentence.form)
theorem no_pure : PureForm NoRankedProof ∧ NoRankedProof.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed no_closed)⟩

theorem internal_iff (m : Models s) (v : Nat → M) :
    NFConsistency.eval s v ↔ NoRankedProof.eval s v := by
  rw [nf_consistency_iff m,NoRankedProof,eval_purify m.defined,existsCoding_iff noSentence]
  constructor
  · rintro ⟨K,g,r,a,i,d⟩
    exact ⟨K,g,r,a,i,(each_coding m a i).mp d⟩
  · rintro ⟨K,g,r,a,i,d⟩
    exact ⟨K,g,r,a,i,(each_coding m a i).mpr d⟩

theorem zc_ranked_iff : Proves PureZC (bic NFConsistency NoRankedProof) := by
  apply complete
  intro N _ r hr v
  apply (evBic _ _).mpr
  obtain ⟨u,e,m⟩ := PureModels.expand hr
  exact (Erase.pure_eval e consistency_pure).trans
    ((internal_iff m v).trans (Erase.pure_eval e no_pure.1).symm)

#print axioms table_iff
#print axioms zc_ranked_iff
end ZF.Code.Finite.Ranked

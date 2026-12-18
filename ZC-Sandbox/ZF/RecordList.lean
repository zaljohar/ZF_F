import ZF.RecordMove
import ZF.HomAction

namespace ZF.Record
open Stage Codes Hom Window Ray
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
variable {M : Type} (s : Str M)

def Enums (N W T E U X A Y B R : M) :=
  (∀ y, s.mem y Y → ∃ D, Names s N U D ∧ (∃ e, s.mem e D) ∧ ∀ e, Graph s R y e ↔ s.mem e D) ∧
  (∀ g y z, Auto s W T E g → s.mem y Y → Acts s B g y z → ∀ d, Graph s R z d ↔
    ∃ e, Graph s R y e ∧ WordMove s g e d ∧ Word s N U d) ∧
  ∀ y e, s.mem y Y → Graph s R y e → ∀ g, Auto s W T E g → WordMove s g e e → Unary s X A y g

def Listing (D L e : M) :=
  Word s D L e ∧
  (∀ i, s.mem i D → ∃ x, Graph s e i x) ∧
  (∀ x, s.mem x L → ∃ i, Graph s e i x) ∧
  ∀ i j x, Graph s e i x → Graph s e j x → i = j

variable {s} {N W T E U X A Y B R D L e d i x : M}

theorem listing (h : Models s) (fl : KFinite s L) :
    ∃ D e, Num s D ∧ KFinite s e ∧ Listing s D L e := by
  obtain ⟨P,hp⟩ := h.power L
  obtain ⟨Z,w⟩ : ∃ Z, ∀ t, s.mem t Z ↔ s.mem t P ∧
      ∃ D e, Num s D ∧ KFinite s e ∧ Listing s D t e := by separate_fo h
  have z : s.mem s.zero Z := (w _).mpr ⟨(hp _).mpr (fun _ p => (h.empty _ p).elim),
    s.zero,s.zero,numZero _,emptyFin _,⟨fun _ p => (h.empty _ p).elim,
      fun _ _ _ p => (h.empty _ p).elim⟩,fun _ p => (h.empty _ p).elim,
      fun _ p => (h.empty _ p).elim,fun _ _ _ p => (h.empty _ p).elim⟩
  have step : ClosedUnder s L Z := by
    intro u a v hu ha add
    by_cases au : s.mem a u
    · have eq := h.ext (a := v) (b := u) fun x =>
        (add x).trans ⟨fun q => q.elim id (fun e => e.symm ▸ au),Or.inl⟩
      exact eq.symm ▸ hu
    obtain ⟨up,D,e,nd,fe,we,tot,sur,inj⟩ := (w _).mp hu
    obtain ⟨D',succ⟩ := h.adjoin D D
    obtain ⟨d,sd⟩ := h.adjoin e (s.pair D a)
    have read (i x) : Graph s d i x ↔ Graph s e i x ∨ (i = D ∧ x = a) :=
      (sd _).trans (or_congr Iff.rfl h.pair_inj)
    refine (w _).mpr ⟨(hp _).mpr (sub_add ((hp _).mp up) ha add),D',d,
      succNum h nd succ,addFin fe sd,⟨?_,?_⟩,?_,?_,?_⟩
    · intro t ht
      rcases (sd _).mp ht with q|rfl
      · obtain ⟨i,x,hi,hx,rfl⟩ := we.1 _ q
        exact ⟨i,x,(succ _).mpr (.inl hi),(add _).mpr (.inl hx),rfl⟩
      exact ⟨D,a,succMem succ,(add _).mpr (.inr rfl),rfl⟩
    · intro i x y ix iy
      rcases (read _ _).mp ix with q|⟨rfl,rfl⟩ <;>
        rcases (read _ _).mp iy with r|⟨u,rfl⟩
      · exact we.2 _ _ _ q r
      · exact (h.mem_irrefl _ (u ▸ (we.ends h q).1)).elim
      · exact (h.mem_irrefl _ (we.ends h r).1).elim
      · rfl
    · intro i hi
      rcases (succ _).mp hi with q|rfl
      · obtain ⟨x,r⟩ := tot _ q
        exact ⟨x,(read _ _).mpr (.inl r)⟩
      exact ⟨_,(read _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    · intro x hx
      rcases (add _).mp hx with q|rfl
      · obtain ⟨i,r⟩ := sur _ q
        exact ⟨i,(read _ _).mpr (.inl r)⟩
      exact ⟨_,(read _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    · intro i j x ix jx
      rcases (read _ _).mp ix with q|⟨rfl,rfl⟩ <;>
        rcases (read _ _).mp jx with r|⟨rfl,u⟩
      · exact inj _ _ _ q r
      · exact (au (u ▸ (we.ends h q).2)).elim
      · exact (au (we.ends h r).2).elim
      · rfl
  exact ((w _).mp (fl _ z step)).2

theorem enumerate (h : Models s) (hn : Omega s N) (fl : KFinite s L) :
    ∃ e, Word s N L e ∧ KFinite s e ∧ (∀ x, s.mem x L → ∃ i, Graph s e i x) ∧
      ∀ i j x, Graph s e i x → Graph s e j x → i = j := by
  obtain ⟨D,e,nd,fe,we,_,sur,inj⟩ := listing h fl
  exact ⟨e,we.weaken (fun _ p => (hn _).mpr (numLt h nd p)) (fun _ => id),fe,sur,inj⟩

end ZF.Record

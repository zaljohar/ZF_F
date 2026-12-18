import ZF.GraphCodes

/-!
# Coding finite sets of vertex addresses

A list starts at ∅. Adding one address to a decoded set corresponds to
a binary code pairing that address with the old list. The least closed
decoding relation exists inside H × P(H). Inversion proves that adjoining
one address to an unambiguous code again gives an unambiguous code.
-/

namespace ZF.Ray
open Stage Window Code
set_option maxHeartbeats 2000000
variable {M : Type} (s : Str M)

def ListRules (H G L : M) :=
  Graph s L s.zero s.zero ∧
  ∀ l A a m B, Graph s L l A → Enc s H G a l m → AddOne s A a B → Graph s L m B

def Generated (H G l A : M) := ∀ L, ListRules s H G L → Graph s L l A

def Reads (H G l A : M) :=
  s.mem l H ∧ Generated s H G l A ∧ ∀ B, Generated s H G l B → B = A

def Inverted (H G l A : M) :=
  (l = s.zero ∧ A = s.zero) ∨
  ∃ a m B, Enc s H G a m l ∧ Generated s H G m B ∧ AddOne s B a A

def Catalogue (H G L : M) := ∀ l A, Graph s L l A ↔
    KFinite s A ∧ Sub s A H ∧ Reads s H G l A

variable {s} {H G L A B l a m : M}

theorem generatedZero (s : Str M) (H G : M) : Generated s H G s.zero s.zero :=
  fun _ hl => hl.1

theorem generatedAdd (gen : Generated s H G l A) (enc : Enc s H G a l m)
    (add : AddOne s A a B) : Generated s H G m B :=
  fun L hl => hl.2 _ _ _ _ _ (gen L hl) enc add

theorem generatedInv (h : Models s) (ad : Admissible s H G)
    (gen : Generated s H G l A) : Inverted s H G l A := by
  obtain ⟨P,hp⟩ := h.power H
  obtain ⟨T,ht⟩ := pairBox h H P
  obtain ⟨Y,hy⟩ : ∃ Y, ∀ z, s.mem z Y ↔ s.mem z T ∧
      ∃ k U, z = s.pair k U ∧ Sub s U H ∧ Generated s H G k U ∧ Inverted s H G k U :=
    by separate_fo h
  have read {k U} (hz : Graph s Y k U) : Sub s U H ∧ Generated s H G k U ∧
      Inverted s H G k U := by
    obtain ⟨_,v,B,e,b⟩ := (hy _).mp hz
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact b
  have rules : ListRules s H G Y := by
    constructor
    · have emp : Sub s s.zero H := fun i hi => (h.empty i hi).elim
      exact (hy _).mpr ⟨ht _ _ ad.1 ((hp _).mpr emp),_,_,rfl,emp,
        generatedZero _ _ _,.inl ⟨rfl,rfl⟩⟩
    · intro k U b v B hz enc add
      obtain ⟨sub,hu,_⟩ := read hz
      have sb := sub_add sub enc.1 add
      exact (hy _).mpr ⟨ht _ _ enc.2.2.1 ((hp _).mpr sb),_,_,rfl,sb,
        generatedAdd hu enc add,.inr ⟨b,k,U,enc,hu,add⟩⟩
  exact (read (gen Y rules)).2.2

theorem readZero (h : Models s) (ad : Admissible s H G) :
    Reads s H G s.zero s.zero := by
  refine ⟨ad.1,generatedZero _ _ _,?_⟩
  intro U hu
  rcases generatedInv h ad hu with e|⟨a,m,B,he,_⟩
  · exact e.2
  · exact (ad.2.2.1 _ _ _ he rfl).elim

theorem readAdd (h : Models s) (ad : Admissible s H G)
    (old : Reads s H G l A) (enc : Enc s H G a l m)
    (add : AddOne s A a B) : Reads s H G m B := by
  refine ⟨enc.2.2.1,generatedAdd old.2.1 enc add,?_⟩
  intro U hu
  rcases generatedInv h ad hu with e|⟨b,k,V,he,gen,hv⟩
  · exact (ad.2.2.1 _ _ _ enc e.1).elim
  obtain ⟨rfl,rfl⟩ := ad.2.2.2 _ _ _ _ _ enc he
  have eq := old.2.2 V gen
  subst V
  exact h.ext fun x => (hv x).trans (add x).symm

theorem catalogue (h : Models s) (H G : M) : ∃ L, Catalogue s H G L := by
  obtain ⟨P,hp⟩ := h.power H
  obtain ⟨T,ht⟩ := pairBox h H P
  obtain ⟨L,hl⟩ : ∃ L, ∀ z, s.mem z L ↔ s.mem z T ∧
      ∃ k U, z = s.pair k U ∧ KFinite s U ∧ Sub s U H ∧ Reads s H G k U :=
    by separate_fo h
  refine ⟨L,fun k U => (hl _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,v,B,e,b⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact b
  · rintro ⟨fin,sub,r⟩
    exact ⟨ht _ _ r.1 ((hp _).mpr sub),_,_,rfl,fin,sub,r⟩

theorem Catalogue.code (h : Models s) (ad : Admissible s H G)
    (cat : Catalogue s H G L) (fin : KFinite s A) (sub : Sub s A H) :
    ∃ l, s.mem l H ∧ Graph s L l A := by
  obtain ⟨P,hp⟩ := h.power H
  obtain ⟨W,hw⟩ : ∃ W, ∀ U, s.mem U W ↔ s.mem U P ∧ ∃ k, Reads s H G k U :=
    by separate_fo h
  have base := (hw s.zero).mpr ⟨(hp _).mpr (fun x hx => (h.empty _ hx).elim),
    s.zero,readZero h ad⟩
  have step : ClosedUnder s A W := by
    intro U x V hu hx hv
    obtain ⟨up,k,hk⟩ := (hw _).mp hu
    obtain ⟨m,he,_⟩ := ad.2.1 _ _ (sub _ hx) hk.1
    exact (hw _).mpr ⟨(hp _).mpr (sub_add ((hp _).mp up) (sub _ hx) hv),
      m,readAdd h ad hk he hv⟩
  obtain ⟨_,k,hk⟩ := (hw _).mp (fin W base step)
  exact ⟨k,hk.1,(cat _ _).mpr ⟨fin,sub,hk⟩⟩

theorem Catalogue.functional (cat : Catalogue s H G L)
    (ha : Graph s L l A) (hb : Graph s L l B) : A = B :=
  ((cat _ _).mp hb).2.2.2.2 _ ((cat _ _).mp ha).2.2.2.1

end ZF.Ray

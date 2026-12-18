import ZF.AlphabetSize

/-!
# Encoding internally finite subsets

An internal numbering of a finite subset uses labels in omega. Keep a
set of occupied labels as well as a matrix of bits. This distinguishes
an unused row from an element whose code is the empty set. No canonical
numbering of the vertices is needed.
-/
namespace ZF.Alphabet
open Stage Window Codes Skolem
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {M : Type} (s : Str M)

def Occupied (N A e T : M) :=
  ∀ i, s.mem i N → (s.mem i T ↔ ∃ x, s.mem x A ∧ Graph s e x i)

def Bit (A e f i z : M) :=
  ∃ x y, s.mem x A ∧ Graph s e x i ∧ Graph s f x y ∧ s.mem z y

def Store (N X J p q f A U : M) :=
  ∃ e T V, Emb s N A e ∧ s.mem T J ∧ s.mem V J ∧
    Occupied s N A e T ∧ Indexed s X p V (Bit s A e f) ∧ Graph s q (s.pair T V) U

variable {s} {N X J p q f A B e t V D U G : M}

theorem storeExists (h : Models s) (o : Omega s N) (x : Rich s N X) (pow : Power s X J)
    (pair : Pairing s X p) (high : Pairing s J q) (fa : FinIn s D A) (f : M) :
    ∃ U, s.mem U J ∧ Store s N X J p q f A U := by
  obtain ⟨e,m,_⟩ := extend h o (emptyMaps h N D) fa (emptySub h _)
  obtain ⟨T,occ⟩ : ∃ T, ∀ i, s.mem i T ↔ s.mem i N ∧
      ∃ a, s.mem a A ∧ Graph s e a i := by separate_fo h
  have t : s.mem T J := (pow _).mpr fun _ h' => x.2.1 _ ((occ _).mp h').1
  obtain ⟨V,v,store⟩ := indexed pow pair (Bit s A e f) (by separate_fo h)
  obtain ⟨U,u,k⟩ := high.1 _ _ t v
  exact ⟨U,u,e,T,V,m.2.1,t,v,fun i hi => (occ i).trans (and_iff_right hi),store,k⟩

theorem bitAt (code : Emb s J D f) (sub : Sub s A D) (label : Emb s N A e)
    {i a y} (ha : s.mem a A) (ai : Graph s e a i) (ay : Graph s f a y) (z : M) :
    Bit s A e f i z ↔ s.mem z y := by
  refine ⟨?_,fun m => ⟨a,y,ha,ai,ay,m⟩⟩
  rintro ⟨b,v,hb,bi,bv,m⟩
  obtain rfl := label.2 _ _ _ ha hb ai bi
  obtain ⟨_,_,r⟩ := code.1 _ (sub _ ha)
  exact (((r _).mp bv).trans ((r _).mp ay).symm) ▸ m

theorem storeSub (h : Models s) (x : Rich s N X) (pow : Power s X J)
    (pair : Pairing s X p) (high : Pairing s J q) (code : Emb s J D f)
    (sub : Sub s A D) (sub' : Sub s B D)
    (a : Store s N X J p q f A U) (b : Store s N X J p q f B U) : Sub s A B := by
  obtain ⟨e,T,V,le,t,v,oc,st,m⟩ := a
  obtain ⟨e',T',V',le',t',v',oc',st',m'⟩ := b
  obtain ⟨rfl,rfl⟩ := high.2 _ _ _ _ _ t v t' v' m m'
  intro a ha
  obtain ⟨i,hi,k⟩ := le.1 _ ha
  have ai := (k _).mpr rfl
  obtain ⟨b,hb,bi⟩ := (oc' _ hi).mp ((oc _ hi).mpr ⟨a,ha,ai⟩)
  obtain ⟨y,hy,cy⟩ := code.1 _ (sub _ ha)
  obtain ⟨u,hu,cu⟩ := code.1 _ (sub' _ hb)
  have ay := (cy _).mpr rfl
  have bu := (cu _).mpr rfl
  have eq : y = u := by
    apply h.ext
    intro z
    by_cases hz : s.mem z X
    · exact (bitAt code sub le ha ai ay z).symm.trans
        ((sameIndex pair st st' (x.2.1 _ hi) hz).trans (bitAt code sub' le' hb bi bu z))
    exact ⟨fun e => (hz ((pow _).mp hy _ e)).elim,fun e => (hz ((pow _).mp hu _ e)).elim⟩
  subst u
  exact (code.2 _ _ _ (sub' _ hb) (sub _ ha) bu ay) ▸ hb

theorem sizedFinsets (h : Models s) (o : Omega s N) (x : Rich s N X)
    (pow : Power s X J) (high : Pairing s J q) (fin : Finsets s D G)
    (d : Sized s J D) : Sized s J G := by
  obtain ⟨p,pair⟩ := x.2.2
  obtain ⟨f,code⟩ := d
  apply sized h (Store s N X J p q f) (by intro L; separate_fo h)
  · exact fun _ ha => storeExists h o x pow pair high ((fin _).mp ha) f
  · intro A B U ha hb a b
    have sa := ((fin _).mp ha).2
    have sb := ((fin _).mp hb).2
    exact h.ext fun z => ⟨storeSub h x pow pair high code sa sb a b z,
      storeSub h x pow pair high code sb sa b a z⟩

end ZF.Alphabet

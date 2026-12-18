import ZF.AlphabetOmega

/-!
# Uniform coding space at each level of a single finite power chain

The levels are transitive and increasing, starting at omega. A self
pairing on X yields a self pairing on its power set by storing two
subsets in disjoint rows. The proof constructs no infinite power tower.
-/
namespace ZF.Alphabet
open Stage Window Codes Skolem
set_option maxHeartbeats 3000000
variable {M : Type} (s : Str M)

def Indexed (X p U : M) (P : M → M → Prop) :=
  ∀ i x t, s.mem i X → s.mem x X → s.mem t X → Graph s p (s.pair i x) t →
    (s.mem t U ↔ P i x)

def Two (one A B i x : M) :=
  (i = s.zero ∧ s.mem x A) ∨ (i = one ∧ s.mem x B)

def Rows (X p one A B U : M) := Indexed s X p U (Two s one A B)

def Rich (N X : M) := Tr s X ∧ Sub s N X ∧ ∃ p, Pairing s X p

variable {s} {N X J p n f b : M}

theorem indexed (pow : Power s X J) (pair : Pairing s X p) (P : M → M → Prop)
    (sep : ∃ U, ∀ t, s.mem t U ↔ s.mem t X ∧ ∃ i x,
      s.mem i X ∧ s.mem x X ∧ Graph s p (s.pair i x) t ∧ P i x) :
    ∃ U, s.mem U J ∧ Indexed s X p U P := by
  obtain ⟨U,u⟩ := sep
  refine ⟨U,(pow _).mpr (fun _ e => ((u _).mp e).1),?_⟩
  intro i x t hi hx ht g
  refine (u _).trans ⟨?_,fun e => ⟨ht,i,x,hi,hx,g,e⟩⟩
  rintro ⟨_,j,y,hj,hy,gy,r⟩
  obtain ⟨rfl,rfl⟩ := pair.2 _ _ _ _ _ hi hx hj hy g gy
  exact r

theorem sameIndex {U} {P Q : M → M → Prop} (pair : Pairing s X p)
    (a : Indexed s X p U P) (b : Indexed s X p U Q) {i x} (hi : s.mem i X) (hx : s.mem x X) :
    P i x ↔ Q i x := by
  obtain ⟨t,ht,e⟩ := pair.1 _ _ hi hx
  exact (a _ _ _ hi hx ht e).symm.trans (b _ _ _ hi hx ht e)

theorem oneIn (h : Models s) (o : Omega s N) (nx : Sub s N X) :
    ∃ one, s.mem s.zero X ∧ s.mem one X ∧ s.zero ≠ one := by
  obtain ⟨one,su⟩ := h.adjoin s.zero s.zero
  exact ⟨one,nx _ ((o _).mpr (numZero _)),nx _ ((o _).mpr (succNum h (numZero _) su)),
    fun e => h.empty _ (e.symm ▸ succMem su)⟩

theorem liftPair (h : Models s) (o : Omega s N) (nx : Sub s N X)
    (pow : Power s X J) (pair : Pairing s X p) : ∃ q, Pairing s J q := by
  obtain ⟨one,hz,ho,ne⟩ := oneIn h o nx
  obtain ⟨B,hB⟩ := pairBox h J J
  obtain ⟨D,hD⟩ := pairBox h B J
  obtain ⟨q,r⟩ : ∃ q, ∀ z, s.mem z q ↔ s.mem z D ∧
      ∃ A B U, z = s.pair (s.pair A B) U ∧ Rows s X p one A B U := by separate_fo h
  have read {A B U} (e : Graph s q (s.pair A B) U) : Rows s X p one A B U := by
    obtain ⟨_,a,b,u,eq,k⟩ := (r _).mp e
    obtain ⟨e,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact k
  refine ⟨q,?_,?_⟩
  · intro A B ha hb
    obtain ⟨U,hu,v⟩ := indexed pow pair (Two s one A B) (by separate_fo h)
    exact ⟨U,hu,(r _).mpr ⟨hD _ _ (hB _ _ ha hb) hu,A,B,U,rfl,v⟩⟩
  · intro A B A' B' U ha hb ha' hb' g g'
    have test := @sameIndex M s X p U (Two s one A B) (Two s one A' B') pair (read g) (read g')
    constructor
    · apply h.ext
      intro x
      by_cases hx : s.mem x X
      · simpa [Two,ne] using test hz hx
      · exact ⟨fun e => (hx ((pow _).mp ha _ e)).elim,
          fun e => (hx ((pow _).mp ha' _ e)).elim⟩
    · apply h.ext
      intro x
      by_cases hx : s.mem x X
      · simpa [Two,Ne.symm ne] using test ho hx
      · exact ⟨fun e => (hx ((pow _).mp hb _ e)).elim,
          fun e => (hx ((pow _).mp hb' _ e)).elim⟩

theorem Rich.step (h : Models s) (o : Omega s N) (x : Rich s N X)
    (pow : Power s X J) : Rich s N J ∧ Sub s X J := by
  obtain ⟨tr,nx,p,pair⟩ := x
  have sub : Sub s X J := fun y hy => (pow y).mpr (fun _ hz => tr _ _ hy hz)
  exact ⟨⟨fun _ _ hy hz => sub _ ((pow _).mp hy _ hz),fun _ e => sub _ (nx _ e),
    liftPair h o nx pow pair⟩,sub⟩

def AtLevel (s : Str M) (N f i : M) :=
  ∀ A, Graph s f i A → Rich s N A ∧
    ∀ j B, s.mem j i → Graph s f j B → Sub s B A

theorem chainRich (h : Models s) (o : Omega s N) (nn : Num s n)
    (ch : PowerChain s N n f) (nb : Num s b) : AtLevel s N f b := by
  obtain ⟨Y,r⟩ : ∃ Y, ∀ i, s.mem i Y ↔ s.mem i N ∧ AtLevel s N f i := by separate_fo h
  have base : AtLevel s N f s.zero := by
    intro A ha
    obtain rfl := ch.single (numGood h nn).2.1 ha ch.2.2.1
    exact ⟨⟨fun _ _ ix yx => (o _).mpr (numLt h ((o _).mp ix) yx),
      fun _ => id,omegaPair h o⟩,fun j _ e => (h.empty j e).elim⟩
  have ind : Ind s Y := by
    refine ⟨(r _).mpr ⟨(o _).mpr (numZero s),base⟩,?_⟩
    intro i hi
    obtain ⟨ni,ih⟩ := (r _).mp hi
    obtain ⟨j,ij⟩ := h.adjoin i i
    refine ⟨j,(r _).mpr ⟨(o _).mpr (succNum h ((o _).mp ni) ij),?_⟩,ij⟩
    intro A ha
    have it := strip (numGood h nn).1 (ch.index h ha) (succMem ij)
    obtain ⟨B,hb⟩ := ch.value (.inr it)
    obtain ⟨rich,lower⟩ := ih _ hb
    obtain ⟨ra,ba⟩ := rich.step h o (ch.2.2.2 _ _ _ _ it ij hb ha)
    refine ⟨ra,?_⟩
    intro l C lj hc
    rcases (ij l).mp lj with li|rfl
    · exact fun _ e => ba _ (lower l C li hc _ e)
    · obtain rfl := ch.single (.inr it) hc hb
      exact ba
  exact ((r _).mp (nb Y ind)).2

theorem usefulLevel (h : Models s) (o : Omega s N) (nn : Num s n)
    (ch : PowerChain s N n f) {a I : M} (ab : s.mem a b)
    (bn : Up s n b) (ia : Graph s f a I) (jb : Graph s f b J) :
    ∃ X, Rich s N X ∧ Power s X J ∧ Sub s I X ∧ Rich s N J ∧
      ∀ i A, Up s b i → Graph s f i A → Sub s A J := by
  have nb : Num s b := bn.elim (fun e => e.symm ▸ nn) (numLt h nn)
  obtain ⟨rj,lj⟩ := chainRich h o nn ch nb J jb
  have low (i A) (bi : Up s b i) (ha : Graph s f i A) : Sub s A J := by
    rcases bi with rfl|bi
    · obtain rfl := ch.single bn ha jb
      exact fun _ => id
    exact lj i A bi ha
  rcases splitNum h nb with rfl|⟨i,ni,ib⟩
  · exact (h.empty _ ab).elim
  have it := strip (numGood h nn).1 bn (succMem ib)
  obtain ⟨X,hx⟩ := ch.value (.inr it)
  obtain ⟨rx,lx⟩ := chainRich h o nn ch ni X hx
  refine ⟨X,rx,ch.2.2.2 _ _ _ _ it ib hx jb,?_,rj,low⟩
  rcases (ib a).mp ab with e|rfl
  · exact lx _ _ e ia
  obtain rfl := ch.single (.inr it) ia hx
  exact fun _ => id

end ZF.Alphabet

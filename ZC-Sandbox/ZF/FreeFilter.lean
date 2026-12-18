import ZF.FinitePower
import ZF.TheoryPure

/-! This adaptation of TTT's UltraTower, UltraMax, UltraFilter and Ultra uses
only the ZC schemes. All towers are subsets of a fixed power set. -/


/-!
An internal maximality argument on a set K of sets, ordered by inclusion.
Choice selects a strict extension at each nonmaximal point. Assuming
there is no maximal point, take the least subfamily containing the
bottom and closed under these choices and unions of nonempty chains.
Separation is used only for object-language predicates.
-/
namespace ZF.Ultra
variable {M : Type} (s : Str M)

def Sub (A B : M) := ∀ x, s.mem x A → s.mem x B
def Inh (C : M) := ∃ x, s.mem x C
def Chain (C : M) :=
  ∀ x y, s.mem x C → s.mem y C → Sub s x y ∨ Sub s y x
def Join (C u : M) := ∀ z, s.mem z u ↔ ∃ a, s.mem a C ∧ s.mem z a

def ClosedUnderUnions (K : M) :=
  ∀ C u, Sub s C K → Inh s C → Chain s C → Join s C u → s.mem u K
def Bottom (K b : M) := s.mem b K ∧ ∀ x, s.mem x K → Sub s b x
def Strict (x y : M) := Sub s x y ∧ ¬ Sub s y x
def Maximal (K a : M) := s.mem a K ∧ ∀ x, s.mem x K → Sub s a x → Sub s x a

def Candidates (K a D : M) :=
  ∀ z, s.mem z D ↔ s.mem z K ∧ Strict s a z

def Step (K c x y : M) :=
  ∃ D, Candidates s K x D ∧ s.mem (s.pair D y) c

def Selector (K c : M) :=
  ∀ x, s.mem x K → ∃ y, s.mem y K ∧ Strict s x y ∧ ∀ z, Step s K c x z ↔ z = y

def Tower (K b c T : M) :=
  s.mem b T ∧
  (∀ x y, s.mem x T → Step s K c x y → s.mem y T) ∧ ClosedUnderUnions s T

def Least (K b c T : M) :=
  Sub s T K ∧ Tower s K b c T ∧ ∀ D, Tower s K b c D → Sub s T D

def Extreme (K c T x : M) :=
  ∀ y z, s.mem y T → Strict s y x → Step s K c y z → Sub s z x

variable {s} {K c T b x y z u C : M}

theorem sub_refl (s : Str M) (x : M) : Sub s x x := fun _ => id

theorem trans {x y z : M} (a : Sub s x y) (b : Sub s y z) : Sub s x z :=
  fun _ hx => b _ (a _ hx)

theorem le_union (hj : Join s C u) (hx : s.mem x C) : Sub s x u :=
  fun _ hz => (hj _).mpr ⟨x,hx,hz⟩

theorem union_le (hj : Join s C u) (h : ∀ x, s.mem x C → Sub s x y) :
    Sub s u y := by
  intro a ha
  obtain ⟨x,hx,he⟩ := (hj _).mp ha
  exact h x hx _ he

theorem selector (h : Models s) (hn : ¬ ∃ a, Maximal s K a) :
    ∃ c, Selector s K c := by
  obtain ⟨P,hP⟩ := h.power K
  obtain ⟨f,hf⟩ := h.choice P
  refine ⟨f,fun a ha => ?_⟩
  obtain ⟨D,hD⟩ : ∃ D, Candidates s K a D := by separate_fo h
  have hmem := (hP D).mpr (fun z hz => ((hD _).mp hz).1)
  have hi : Inh s D := by
    apply Classical.byContradiction
    intro he
    apply hn
    refine ⟨a,ha,fun z hz ha' => ?_⟩
    apply Classical.byContradiction
    intro hz'
    exact he ⟨z,(hD _).mpr ⟨hz,ha',hz'⟩⟩
  obtain ⟨y,hy,uniq⟩ := hf D hmem hi
  obtain ⟨hk,hs⟩ := (hD _).mp hy
  refine ⟨y,hk,hs,fun z => ⟨?_,fun hz => ⟨D,hD,(uniq _).mpr hz⟩⟩⟩
  rintro ⟨B,hB,hbz⟩
  have e : B = D := h.ext fun w => (hB w).trans (hD w).symm
  exact (uniq z).mp (e ▸ hbz)

theorem Selector.next (hc : Selector s K c) (hx : s.mem x K) :
    ∃ y, Step s K c x y := by
  obtain ⟨a,_,_,e⟩ := hc x hx
  exact ⟨a,(e a).mpr rfl⟩

theorem Selector.facts (hc : Selector s K c) (hx : s.mem x K) (he : Step s K c x y) :
    s.mem y K ∧ Strict s x y ∧ ∀ z, Step s K c x z → z = y := by
  obtain ⟨a,ha,hs,e⟩ := hc x hx
  have he' := (e y).mp he
  subst y
  exact ⟨ha,hs,fun z => (e z).mp⟩

theorem least (h : Models s) (hK : ClosedUnderUnions s K) (hb : Bottom s K b)
    (hc : Selector s K c) : ∃ T, Least s K b c T := by
  obtain ⟨L,hL⟩ : ∃ L, ∀ a, s.mem a L ↔ s.mem a K ∧
      (∀ D, Tower s K b c D → s.mem a D) := by separate_fo h
  have sub : Sub s L K := fun _ ha => ((hL _).mp ha).1
  have minL (D) (hd : Tower s K b c D) : Sub s L D :=
    fun _ ha => ((hL _).mp ha).2 D hd
  refine ⟨L,sub,⟨(hL b).mpr ⟨hb.1,fun _ h' => h'.1⟩,?_,?_⟩,minL⟩
  · intro x y hx he
    exact (hL y).mpr ⟨(hc.facts (sub _ hx) he).1,
      fun D hd => hd.2.1 _ _ (minL _ hd _ hx) he⟩
  · intro C u hl hi ch hj
    exact (hL u).mpr ⟨hK _ _ (trans hl sub) hi ch hj,
      fun D hd => hd.2.2 C u (trans hl (minL D hd)) hi ch hj⟩

/-- The tower cannot have a point strictly between an extreme point and
its chosen successor. Every tower element lies on one of the two sides. -/
theorem sides (h : Models s) (hb : Bottom s K b) (hc : Selector s K c)
    (hl : Least s K b c T) (hx : s.mem x T) (he : Extreme s K c T x)
    (hs : Step s K c x y) (z : M) (hz : s.mem z T) :
    Sub s z x ∨ Sub s y z := by
  obtain ⟨D,hd⟩ : ∃ D, ∀ w, s.mem w D ↔ s.mem w T ∧ (Sub s w x ∨ Sub s y w) := by
    separate_fo h
  have st : Sub s D T := fun _ ha => ((hd _).mp ha).1
  have ht : Tower s K b c D := by
    refine ⟨(hd b).mpr ⟨hl.2.1.1,.inl (hb.2 x (hl.1 _ hx))⟩,?_,?_⟩
    · intro u v hu hv
      have hut := st _ hu
      refine (hd _).mpr ⟨hl.2.1.2.1 u v hut hv,?_⟩
      rcases ((hd _).mp hu).2 with hux | hyu
      · by_cases hxu : Sub s x u
        · have eq : u = x := h.ext fun a => ⟨hux a,hxu a⟩
          subst u
          have e := (hc.facts (hl.1 x hx) hs).2.2 v hv
          exact .inr (e.symm ▸ sub_refl s y)
        · exact .inl (he u v hut ⟨hux,hxu⟩ hv)
      · exact .inr (trans hyu (hc.facts (hl.1 _ hut) hv).2.1.1)
    · intro C u sub hi ch j
      refine (hd u).mpr ⟨hl.2.1.2.2 _ _ (trans sub st) hi ch j,?_⟩
      by_cases hy : Sub s y u
      · exact .inr hy
      · apply Or.inl
        apply union_le j
        intro a ha
        exact ((hd a).mp (sub a ha)).2.resolve_right (fun hya => hy (trans hya (le_union j ha)))
  exact ((hd z).mp (hl.2.2 D ht z hz)).2

end ZF.Ultra

namespace ZF.Ultra
variable {M : Type} {s : Str M} {K c T b x y z u C : M}

theorem allExtreme (h : Models s) (hb : Bottom s K b)
    (hc : Selector s K c) (hl : Least s K b c T) :
    ∀ x, s.mem x T → Extreme s K c T x := by
  obtain ⟨D,hd⟩ : ∃ D, ∀ w, s.mem w D ↔ s.mem w T ∧ Extreme s K c T w := by
    separate_fo h
  have st : Sub s D T := fun _ ha => ((hd _).mp ha).1
  have ht : Tower s K b c D := by
    refine ⟨?_,?_,?_⟩
    · refine (hd b).mpr ⟨hl.2.1.1,fun y z hy hs _ => ?_⟩
      exact (hs.2 (hb.2 _ (hl.1 _ hy))).elim
    · intro x y hx hs
      obtain ⟨tx,ex⟩ := (hd x).mp hx
      refine (hd _).mpr ⟨hl.2.1.2.1 x y tx hs,fun z w hz hyz hzw => ?_⟩
      have hzx := (sides h hb hc hl tx ex hs _ hz).resolve_right hyz.2
      obtain ⟨_,hxy,uniq⟩ := hc.facts (hl.1 _ tx) hs
      by_cases hxz : Sub s x z
      · have e : x = z := h.ext fun a => ⟨hxz a,hzx a⟩
        subst z
        rw [uniq _ hzw]
        exact sub_refl s y
      · exact trans (ex z w hz ⟨hzx,hxz⟩ hzw) hxy.1
    · intro C u sub hi ch j
      refine (hd _).mpr ⟨hl.2.1.2.2 _ _ (trans sub st) hi ch j,?_⟩
      intro y z hy hlt hs
      have exists_x : ∃ x, s.mem x C ∧ ¬ Sub s x y := by
        apply Classical.byContradiction
        intro hn
        apply hlt.2
        exact union_le j fun x hx => Classical.byContradiction fun e => hn ⟨x,hx,e⟩
      obtain ⟨x,hx,hxy⟩ := exists_x
      obtain ⟨tx,ex⟩ := (hd x).mp (sub x hx)
      obtain ⟨w,hw⟩ := hc.next (hl.1 _ tx)
      have hxw := (hc.facts (hl.1 _ tx) hw).2.1.1
      have hyx := (sides h hb hc hl tx ex hw y hy).resolve_right
        (fun hwy => hxy (trans hxw hwy))
      exact trans (ex y z hy ⟨hyx,hxy⟩ hs) (le_union j hx)
  exact fun x hx => ((hd x).mp (hl.2.2 _ ht _ hx)).2

theorem chainTower (h : Models s) (hb : Bottom s K b)
    (hc : Selector s K c) (hl : Least s K b c T) : Chain s T := by
  intro x y hx hy
  obtain ⟨z,hz⟩ := hc.next (hl.1 _ hx)
  rcases sides h hb hc hl hx (allExtreme h hb hc hl _ hx) hz _ hy with h'|h'
  · exact .inr h'
  · exact .inl (trans (hc.facts (hl.1 _ hx) hz).2.1.1 h')

/-- Any family of sets with a least element and closed under unions of
nonempty chains has an inclusion-maximal member in the model. -/
theorem maximalMember (h : Models s) (hK : ClosedUnderUnions s K) (hb : Bottom s K b) :
    ∃ a, Maximal s K a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨f,hf⟩ := selector h hn
  obtain ⟨L,hl⟩ := least h hK hb hf
  obtain ⟨u,hu⟩ := h.union L
  have ht : s.mem u L := hl.2.1.2.2 L u (sub_refl s L) ⟨b,hl.2.1.1⟩ (chainTower h hb hf hl) hu
  obtain ⟨v,hv⟩ := hf.next (hl.1 _ ht)
  have hvL := hl.2.1.2.1 _ _ ht hv
  exact (hf.facts (hl.1 _ ht) hv).2.1.2 (le_union hu hvL)

end ZF.Ultra

/-! Internal proper filters and their maximal extensions. Directedness is
equivalent to closure under binary intersections by upward closure. -/
namespace ZF.Ultra
variable {M : Type} (s : Str M)

def Proper (I f : M) :=
  s.mem I f ∧
  (∀ A, s.mem A f → Sub s A I) ∧
  (∀ A, s.mem A f → Inh s A) ∧
  (∀ A B, s.mem A f → Sub s A B → Sub s B I → s.mem B f) ∧
  (∀ A B, s.mem A f → s.mem B f → ∃ C, s.mem C f ∧ Sub s C A ∧ Sub s C B)

def Complement (I A B : M) := ∀ x, s.mem x B ↔ s.mem x I ∧ ¬ s.mem x A

def IsUltra (I u : M) :=
  Proper s I u ∧
  ∀ A, Sub s A I → s.mem A u ∨ ∃ B, s.mem B u ∧ Complement s I A B

def Positive (f A : M) :=
  ∀ B, s.mem B f → ∃ x, s.mem x B ∧ s.mem x A

def With (I f A B : M) :=
  Sub s B I ∧ ∃ C, s.mem C f ∧ ∀ x, s.mem x C → s.mem x A → s.mem x B

def Extension : Prop :=
  ∀ I f, Proper s I f → ∃ u, IsUltra s I u ∧ Sub s f u

variable {s} {I f A B K C u : M}

theorem intersection (h : Models s) (A B : M) :
    ∃ D, ∀ x, s.mem x D ↔ s.mem x A ∧ s.mem x B := by separate_fo h

theorem Proper.meet (h : Models s) (pf : Proper s I f)
    (ha : s.mem A f) (hb : s.mem B f) :
    ∃ D, s.mem D f ∧ ∀ x, s.mem x D ↔ s.mem x A ∧ s.mem x B := by
  obtain ⟨D,hd⟩ := intersection h A B
  obtain ⟨E,he,ea,eb⟩ := pf.2.2.2.2 A B ha hb
  exact ⟨D,pf.2.2.2.1 _ _ he
    (fun x hx => (hd x).mpr ⟨ea _ hx,eb _ hx⟩)
    (fun x hx => pf.2.1 _ ha _ ((hd _).mp hx).1),hd⟩

/-- The decision between a subset and its complement is exclusive. -/
theorem IsUltra.complement (hu : IsUltra s I u) (ha : Sub s A I) (hb : Complement s I A B) :
    s.mem B u ↔ ¬ s.mem A u := by
  constructor
  · intro hB hA
    obtain ⟨D,hd,da,db⟩ := hu.1.2.2.2.2 _ _ hA hB
    obtain ⟨x,hx⟩ := hu.1.2.2.1 _ hd
    exact ((hb _).mp (db _ hx)).2 (da _ hx)
  · intro h
    obtain ⟨D,hD,hd⟩ := (hu.2 _ ha).resolve_left h
    have eq : ∀ x, s.mem x D ↔ s.mem x B := fun x => (hd _).trans (hb _).symm
    exact hu.1.2.2.2.1 _ _ hD (fun _ => (eq _).mp) (fun x hx => ((hb x).mp hx).1)

/-- The union of a nonempty chain of extensions of f is an extension.
The quantifier over the chain is an object quantifier. -/
theorem closed_extensions
    (hk : ∀ g, s.mem g K ↔ Proper s I g ∧ Sub s f g) : ClosedUnderUnions s K := by
  intro C u hc hi chain hj
  have one (g) (hg : s.mem g C) := (hk g).mp (hc _ hg)
  obtain ⟨g,hg⟩ := hi
  refine (hk u).mpr ⟨⟨le_union hj hg _ (one _ hg).1.1,?_,?_,?_,?_⟩,
    trans (one _ hg).2 (le_union hj hg)⟩
  · intro A ha
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    exact (one _ hr).1.2.1 A hra
  · intro A ha
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    exact (one _ hr).1.2.2.1 A hra
  · intro A B ha ab bi
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    exact le_union hj hr _ ((one _ hr).1.2.2.2.1 _ _ hra ab bi)
  · intro A B ha hb
    obtain ⟨r,hr,hra⟩ := (hj A).mp ha
    obtain ⟨t,ht,htb⟩ := (hj B).mp hb
    have ex : ∃ p, s.mem p C ∧ s.mem A p ∧ s.mem B p := by
      rcases chain _ _ hr ht with h|h
      · exact ⟨t,ht,h _ hra,htb⟩
      · exact ⟨r,hr,hra,h _ htb⟩
    obtain ⟨p,hp,hpa,hpb⟩ := ex
    obtain ⟨d,hd,da,db⟩ := (one _ hp).1.2.2.2.2 _ _ hpa hpb
    exact ⟨d,le_union hj hp _ hd,da,db⟩

/-- Adjoin any positive subset and close under filter operations. -/
theorem adjoin_positive (h : Models s) (pf : Proper s I f) (ha : Sub s A I)
    (pos : Positive s f A) :
    ∃ g, Proper s I g ∧ Sub s f g ∧ s.mem A g := by
  obtain ⟨P,hP⟩ := h.power I
  obtain ⟨g,hg⟩ : ∃ g, ∀ B, s.mem B g ↔ s.mem B P ∧
      ∃ C, s.mem C f ∧ ∀ x, s.mem x C → s.mem x A → s.mem x B := by separate_fo h
  have hw (B : M) : s.mem B g ↔ With s I f A B :=
    (hg B).trans (and_congr (hP B) Iff.rfl)
  have sub : Sub s f g :=
    fun B hb => (hw B).mpr ⟨pf.2.1 B hb,B,hb,fun _ hx _ => hx⟩
  refine ⟨g,⟨sub _ pf.1,fun B hb => ((hw B).mp hb).1,?_,?_,?_⟩,sub,?_⟩
  · intro B hb
    obtain ⟨_,C,hc,w⟩ := (hw _).mp hb
    obtain ⟨x,hx,hx'⟩ := pos C hc
    exact ⟨x,w x hx hx'⟩
  · intro B D hb bd di
    obtain ⟨_,C,hc,w⟩ := (hw _).mp hb
    exact (hw D).mpr ⟨di,C,hc,fun x hx hx' => bd x (w x hx hx')⟩
  · intro B D hb hd
    obtain ⟨bi,C,hc,w⟩ := (hw _).mp hb
    obtain ⟨_,E,he,t⟩ := (hw _).mp hd
    obtain ⟨J,hj,jc,je⟩ := pf.2.2.2.2 C E hc he
    obtain ⟨L,hl⟩ := intersection h B D
    have lb : Sub s L B := fun _ hx => ((hl _).mp hx).1
    exact ⟨L,(hw L).mpr ⟨trans lb bi,J,hj,fun x hx ha' =>
      (hl x).mpr ⟨w x (jc _ hx) ha',t x (je _ hx) ha'⟩⟩,lb,fun _ hx => ((hl _).mp hx).2⟩
  · exact (hw A).mpr ⟨ha,I,pf.1,fun _ _ hx => hx⟩

theorem extend (h : Models s) : Extension s := by
  intro I f pf
  obtain ⟨P,hP⟩ := h.power I
  obtain ⟨Q,hQ⟩ := h.power P
  obtain ⟨K,hK⟩ : ∃ K, ∀ g, s.mem g K ↔ s.mem g Q ∧
      (Proper s I g ∧ Sub s f g) := by separate_fo h
  have hk (g) : s.mem g K ↔ Proper s I g ∧ Sub s f g :=
    (hK g).trans ⟨And.right,fun r => ⟨(hQ _).mpr (fun _ hx => (hP _).mpr (r.1.2.1 _ hx)),r⟩⟩
  have bottom : Bottom s K f := ⟨(hk _).mpr ⟨pf,sub_refl _ _⟩,fun g hg => ((hk _).mp hg).2⟩
  obtain ⟨u,hu,hmax⟩ := maximalMember h (closed_extensions hk) bottom
  obtain ⟨pu,fu⟩ := (hk u).mp hu
  refine ⟨u,⟨pu,fun A ha => ?_⟩,fu⟩
  by_cases pos : Positive s u A
  · obtain ⟨g,pg,ug,ag⟩ := adjoin_positive h pu ha pos
    exact .inl (hmax g ((hk _).mpr ⟨pg,trans fu ug⟩) ug A ag)
  · obtain ⟨D,hd⟩ : ∃ D, ∀ x, s.mem x D ↔ s.mem x I ∧ ¬ s.mem x A := by separate_fo h
    have ex : ∃ B, s.mem B u ∧ ¬ ∃ x, s.mem x B ∧ s.mem x A := by
      apply Classical.byContradiction
      intro hn
      exact pos (fun B hb => Classical.byContradiction fun he => hn ⟨B,hb,he⟩)
    obtain ⟨B,hb,he⟩ := ex
    have bd : Sub s B D := fun x hx =>
      (hd x).mpr ⟨pu.2.1 B hb _ hx,fun hx' => he ⟨x,hx,hx'⟩⟩
    exact .inr ⟨D,pu.2.2.2.1 _ _ hb bd (fun _ hx => ((hd _).mp hx).1),hd⟩

end ZF.Ultra

/-!
Ordinary first-order ZC proves both the ultrafilter extension lemma and
the existence of a free ultrafilter on its natural numbers. The witness
is internal to the model. In particular, comparisons and tails use its
membership order rather than an externally enumerated initial segment.
-/
namespace ZF.Ultra
open Stage
variable {M : Type} (s : Str M)

def Tail (I i A : M) := ∀ x, s.mem x A ↔ s.mem x I ∧ s.mem i x

def Eventually (I A : M) :=
  ∃ i, s.mem i I ∧ ∀ x, s.mem x I → s.mem i x → s.mem x A

def Free (I u : M) :=
  IsUltra s I u ∧
  (∀ i, s.mem i I → ∃ A, s.mem A u ∧ Tail s I i A) ∧
  (∀ i, s.mem i I → ∃ A, s.mem A u ∧ ¬ s.mem i A)

def FreeOnOmega := ∃ I u, Omega s I ∧ Free s I u

variable {s} {I : M}

theorem compareNum (h : Models s) {m n : M} (hm : Num s m) (hn : Num s n) :
    Up s n m ∨ s.mem n m := by
  obtain ⟨_,hz,hs⟩ := numGood h hn
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ j, s.mem j A ↔ s.mem j N ∧ (Up s n j ∨ s.mem n j) := by
    separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hN _).mpr (numZero s), .inl hz⟩,?_⟩
    intro i hi
    obtain ⟨ni,ih⟩ := (hA _).mp hi
    obtain ⟨j,hj⟩ := h.adjoin i i
    refine ⟨j,(hA _).mpr ⟨(hN _).mpr (succNum h ((hN _).mp ni) hj),?_⟩,hj⟩
    rcases ih with (rfl|hi')|hi'
    · exact .inr (succMem hj)
    · exact .inl (hs i j hi' hj)
    · exact .inr ((hj n).mpr (.inl hi'))
  exact ((hA m).mp (hm A ind)).2

theorem tail_filter (h : Models s) (hI : Omega s I) :
    ∃ f, Proper s I f ∧ ∀ A, s.mem A f ↔ Sub s A I ∧ Eventually s I A := by
  obtain ⟨P,hP⟩ := h.power I
  obtain ⟨f,hf⟩ : ∃ f, ∀ A, s.mem A f ↔ s.mem A P ∧ Eventually s I A := by separate_fo h
  have eq (A) : s.mem A f ↔ Sub s A I ∧ Eventually s I A :=
    (hf A).trans (and_congr (hP A) Iff.rfl)
  refine ⟨f,⟨?_,fun _ ha => ((eq _).mp ha).1,?_,?_,?_⟩,eq⟩
  · exact (eq _).mpr ⟨sub_refl s I,s.zero,(hI _).mpr (numZero s),fun _ hx _ => hx⟩
  · intro A ha
    obtain ⟨_,i,hi,e⟩ := (eq _).mp ha
    obtain ⟨j,hj⟩ := h.adjoin i i
    exact ⟨j,e _ ((hI _).mpr (succNum h ((hI _).mp hi) hj)) (succMem hj)⟩
  · intro A B ha ab bi
    obtain ⟨_,i,hi,e⟩ := (eq _).mp ha
    exact (eq _).mpr ⟨bi,i,hi,fun x hx hi' => ab x (e x hx hi')⟩
  · intro A B ha hb
    obtain ⟨ai,i,hi,e⟩ := (eq _).mp ha
    obtain ⟨_,j,hj,r⟩ := (eq _).mp hb
    obtain ⟨C,hc⟩ := intersection h A B
    have ca : Sub s C A := fun _ hx => ((hc _).mp hx).1
    have cb : Sub s C B := fun _ hx => ((hc _).mp hx).2
    refine ⟨C,(eq _).mpr ⟨trans ca ai,?_⟩,ca,cb⟩
    have tr (x) (hx : s.mem x I) := (numGood h ((hI x).mp hx)).1
    rcases compareNum h ((hI _).mp hi) ((hI _).mp hj) with hij|hji
    · exact ⟨j,hj,fun x hx hjx => (hc _).mpr
        ⟨e x hx (hij.elim (fun eq => eq.symm ▸ hjx) (tr x hx j i hjx)),r x hx hjx⟩⟩
    · exact ⟨i,hi,fun x hx hix => (hc _).mpr
        ⟨e x hx hix,r x hx (tr x hx i j hix hji)⟩⟩

theorem free (h : Models s) : FreeOnOmega s := by
  obtain ⟨N,hn⟩ := numbers h
  obtain ⟨f,pf,hf⟩ := tail_filter h hn
  obtain ⟨u,hu,sub⟩ := extend h N f pf
  have tails (i) (hi : s.mem i N) : ∃ A, s.mem A u ∧ Tail s N i A := by
    obtain ⟨A,ha⟩ : ∃ A, ∀ x, s.mem x A ↔ s.mem x N ∧ s.mem i x := by separate_fo h
    exact ⟨A,sub A ((hf _).mpr ⟨fun _ hx => ((ha _).mp hx).1,
      i,hi,fun x hx hix => (ha x).mpr ⟨hx,hix⟩⟩),ha⟩
  refine ⟨N,u,hn,hu,tails,fun i hi => ?_⟩
  obtain ⟨A,ha,ht⟩ := tails i hi
  exact ⟨A,ha,fun he => h.mem_irrefl i ((ht _).mp he).2⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def extensionSentence : Sentence Extension := by reify_fo
def freeSentence : Sentence FreeOnOmega := by reify_fo

theorem extension_closed : extensionSentence.form.Closed := by check_fo_closed
theorem free_closed : freeSentence.form.Closed := by check_fo_closed

def UltrafilterLemma := purify extensionSentence.form
def FreeUltrafilter := purify freeSentence.form

theorem extension_pure_closed : PureForm UltrafilterLemma ∧ UltrafilterLemma.Closed :=
  ⟨purify_pure _,purify_closed extension_closed⟩
theorem free_pure_closed : PureForm FreeUltrafilter ∧ FreeUltrafilter.Closed :=
  ⟨purify_pure _,purify_closed free_closed⟩

theorem pure_ultrafilter : Proves PureZC UltrafilterLemma := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (extensionSentence.correct r v).mpr (extend h)

theorem pure_free : Proves PureZC FreeUltrafilter := by
  apply (pure_iff _).mpr
  apply complete
  intro X _ r h v
  exact (freeSentence.correct r v).mpr (free h)

end ZF.Ultra

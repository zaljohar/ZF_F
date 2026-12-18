import ZF.FinitePower
import ZF.TheoryPure

/-!
# The finite window lemma in first-order Zermelo set theory

Use the model's own notion of Kuratowski finiteness.  The proof works
also for internally finite, externally infinite colour sets.  It does
not assume that the model's natural numbers are standard.  The window
is chosen from the colour set alone, before a colouring is supplied.
-/

namespace ZF.Window
open Stage

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {M : Type} (s : Str M)

def AddOne (u x v : M) := ∀ y, s.mem y v ↔ s.mem y u ∨ y = x

def ClosedUnder (A W : M) :=
  ∀ u x v, s.mem u W → s.mem x A → AddOne s u x v → s.mem v W

/-- The least class of subsets generated from the empty set by adjoining
elements of A contains A.  It suffices to quantify over sets of subsets. -/
def KFinite (A : M) :=
  ∀ W, s.mem s.zero W → ClosedUnder s A W → s.mem A W

def Sub (A B : M) := ∀ x, s.mem x A → s.mem x B
def Join (A B C : M) := ∀ t, s.mem t C ↔ s.mem t A ∨ s.mem t B
def Adjoined (Q x R : M) :=
  ∀ t, s.mem t R ↔ ∃ u, s.mem u Q ∧ AddOne s u x t

variable {s} {A B C W U P Q x : M}

theorem sub_add {V} (hu : Sub s U A) (hx : s.mem x A) (hv : AddOne s U x V) :
    Sub s V A := by
  intro y hy
  rcases (hv _).mp hy with e|rfl
  · exact hu _ e
  · exact hx

theorem emptyFin (s : Str M) : KFinite s s.zero :=
  fun _ hz _ => hz

theorem addFin (fa : KFinite s A) (ha : AddOne s A x B) : KFinite s B := by
  intro W hz hc
  have hA := fa W hz (fun u i v hu hi => hc _ _ _ hu ((ha i).mpr (.inl hi)))
  exact hc _ _ _ hA ((ha x).mpr (.inr rfl)) ha

theorem numFin (h : Models s) (hn : Num s A) : KFinite s A := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨D,hD⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u N ∧ KFinite s u := by separate_fo h
  have ind : Ind s D := by
    refine ⟨(hD _).mpr ⟨(hN _).mpr (numZero s),emptyFin s⟩,?_⟩
    intro u hu
    obtain ⟨v,hv⟩ := h.adjoin u u
    obtain ⟨nu,fu⟩ := (hD _).mp hu
    exact ⟨v,(hD _).mpr ⟨(hN _).mpr (succNum h ((hN _).mp nu) hv),addFin fu hv⟩,hv⟩
  exact ((hD _).mp (hn D ind)).2

theorem joinFin (h : Models s) (fa : KFinite s A) (fb : KFinite s B)
    (hc : Join s A B C) : KFinite s C := by
  intro W hz cl
  have ha := fa W hz (fun u i v hu hi => cl _ _ _ hu ((hc i).mpr (.inl hi)))
  obtain ⟨P,hP⟩ := h.power B
  obtain ⟨D,hD⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u P ∧
      ∃ t, s.mem t W ∧ Join s A u t := by separate_fo h
  have base : s.mem s.zero D :=
    (hD _).mpr ⟨(hP _).mpr (fun y hy => (h.empty y hy).elim),
      A,ha,fun z => (or_iff_left (h.empty z)).symm⟩
  have step : ClosedUnder s B D := by
    intro u x v hu hx hv
    obtain ⟨up,t,tw,j⟩ := (hD _).mp hu
    obtain ⟨r,hr⟩ := h.adjoin t x
    refine (hD _).mpr ⟨(hP _).mpr (sub_add ((hP _).mp up) hx hv),
      r,cl _ _ _ tw ((hc x).mpr (.inr hx)) hr,?_⟩
    intro z
    rw [hr,j,hv,or_assoc]
  obtain ⟨_,t,tw,j⟩ := (hD _).mp (fb D base step)
  exact (h.ext fun z => (j z).trans (hc z).symm) ▸ tw

theorem imageFin (h : Models s) (fq : KFinite s Q) (hp : Adjoined s Q x P) :
    KFinite s P := by
  intro W hz cl
  obtain ⟨Z,hZ⟩ := h.power Q
  obtain ⟨D,hD⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u Z ∧
      ∃ t, s.mem t W ∧ Adjoined s u x t := by separate_fo h
  have base : s.mem s.zero D := by
    refine (hD _).mpr ⟨(hZ _).mpr (fun y hy => (h.empty y hy).elim),s.zero,hz,?_⟩
    exact fun y => ⟨fun hy => (h.empty y hy).elim,
      fun ⟨a,ha,_⟩ => (h.empty a ha).elim⟩
  have step : ClosedUnder s Q D := by
    intro u i v hu hi hv
    obtain ⟨up,t,tw,j⟩ := (hD _).mp hu
    obtain ⟨a,ha⟩ := h.adjoin i x
    obtain ⟨r,hr⟩ := h.adjoin t a
    refine (hD _).mpr ⟨(hZ _).mpr (sub_add ((hZ _).mp up) hi hv),
      r,cl _ _ _ tw ((hp a).mpr ⟨i,hi,ha⟩) hr,?_⟩
    intro z
    rw [hr,j]
    constructor
    · rintro (⟨k,hk,vk⟩|rfl)
      · exact ⟨k,(hv _).mpr (.inl hk),vk⟩
      · exact ⟨i,(hv i).mpr (.inr rfl),ha⟩
    · rintro ⟨k,hk,vk⟩
      rcases (hv k).mp hk with e|rfl
      · exact .inl ⟨k,e,vk⟩
      · exact .inr (h.ext fun y => (vk y).trans (ha y).symm)
  obtain ⟨_,t,tw,j⟩ := (hD _).mp (fq D base step)
  exact (h.ext fun z => (j z).trans (hp z).symm) ▸ tw

/-- A subset of a one-point extension is an old subset or comes from
adjoining the last element to an old subset. -/
theorem powerStep (h : Models s) (ha : AddOne s A x B)
    (hp : Power s A P) (hq : Power s B Q) (fp : KFinite s P) : KFinite s Q := by
  obtain ⟨R,hR⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t Q ∧
      ∃ u, s.mem u P ∧ AddOne s u x t := by separate_fo h
  have image : Adjoined s P x R := by
    intro t
    refine (hR t).trans ⟨And.right,fun ⟨u,hu,v⟩ => ⟨(hq t).mpr ?_,u,hu,v⟩⟩
    intro y hy
    exact (ha y).mpr (((v y).mp hy).imp_left ((hp u).mp hu y))
  apply joinFin h fp (imageFin h fp image)
  intro t
  constructor
  · intro ht
    by_cases hx : s.mem x t
    · obtain ⟨u,hu⟩ : ∃ u, ∀ z, s.mem z u ↔ s.mem z t ∧ ¬ z = x := by separate_fo h
      refine .inr ((image t).mpr ⟨u,(hp u).mpr ?_,?_⟩)
      · intro z hz
        obtain ⟨zt,zx⟩ := (hu z).mp hz
        exact ((ha z).mp ((hq t).mp ht z zt)).resolve_right zx
      · intro z
        by_cases e : z = x
        · subst z
          simp [hx]
        · simp [hu,e]
    · refine .inl ((hp t).mpr ?_)
      intro z hz
      exact ((ha z).mp ((hq t).mp ht z hz)).resolve_right (fun e => hx (e ▸ hz))
  · rintro (ht|ht)
    · exact (hq t).mpr fun z hz => (ha z).mpr (.inl ((hp t).mp ht z hz))
    · exact ((hR t).mp ht).1

theorem powerFin (h : Models s) (fa : KFinite s A) (hp : Power s A P) :
    KFinite s P := by
  obtain ⟨D,hD⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u P ∧
      ∀ Q, Power s u Q → KFinite s Q := by separate_fo h
  have base : s.mem s.zero D := by
    refine (hD _).mpr ⟨(hp _).mpr (fun y hy => (h.empty y hy).elim),?_⟩
    intro Q hQ
    apply addFin (emptyFin s) (x := s.zero)
    intro z
    rw [hQ,or_iff_right (h.empty z)]
    exact ⟨fun k => h.ext fun y => ⟨k y,fun hy => (h.empty y hy).elim⟩,fun e => e ▸ fun _ => id⟩
  have step : ClosedUnder s A D := by
    intro u x v hu hx hv
    obtain ⟨up,ih⟩ := (hD _).mp hu
    obtain ⟨Q,hQ⟩ := h.power u
    refine (hD _).mpr ⟨(hp _).mpr (sub_add ((hp _).mp up) hx hv),?_⟩
    exact fun R hR => powerStep h hv hQ hR (ih Q hQ)
  exact ((hD _).mp (fa D base step)).2 P hp

/-- An internal relation with nonempty, disjoint rows witnesses a failure
of the pigeonhole conclusion. Single-valuedness is unnecessary. -/
def DisjointRows (s : Str M) (N A f : M) :=
  (∀ i, s.mem i N → ∃ z, s.mem z A ∧ Graph s f i z) ∧
  ∀ i j z, s.mem i N → s.mem j N → s.mem z A →
    Graph s f i z → Graph s f j z → i = j

def Limit (s : Str M) (N A : M) := ∀ f, ¬ DisjointRows s N A f

variable {n k : M}

/-- Remove the new value. A previous row using it can take the value of
the last row, which is then deleted. -/
theorem limitStep (h : Models s) (hk : Succ s n k)
    (ha : AddOne s A x B) (lim : Limit s n A) : Limit s k B := by
  intro f rows
  obtain ⟨U,box⟩ := pairBox h n A
  obtain ⟨g,gg⟩ : ∃ g, ∀ u, s.mem u g ↔ s.mem u U ∧
      ∃ i z, u = s.pair i z ∧
        (Graph s f i z ∨ (Graph s f i x ∧ Graph s f n z)) := by separate_fo h
  have test (i z) (hi : s.mem i n) (hz : s.mem z A) : Graph s g i z ↔
      Graph s f i z ∨ (Graph s f i x ∧ Graph s f n z) := by
    refine (gg _).trans ⟨?_,fun h' => ⟨box i z hi hz,i,z,rfl,h'⟩⟩
    rintro ⟨_,j,y,e,p⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact p
  have incl (i) (hi : s.mem i n) := (hk i).mpr (.inl hi)
  have inclA (z) (hz : s.mem z A) := (ha z).mpr (.inl hz)
  have top := succMem hk
  have noTop (i z) (hi : s.mem i n) (hz : s.mem z B)
      (fi : Graph s f i z) (fn : Graph s f n z) : False := by
    have e : i = n := rows.2 i n z (incl i hi) top hz fi fn
    exact h.mem_irrefl n (e ▸ hi)
  apply lim g
  constructor
  · intro i hi
    obtain ⟨z,hz,fi⟩ := rows.1 _ (incl i hi)
    rcases (ha z).mp hz with az|rfl
    · exact ⟨z,az,(test i z hi az).mpr (.inl fi)⟩
    · obtain ⟨y,hy,fy⟩ := rows.1 _ top
      rcases (ha y).mp hy with ay|rfl
      · exact ⟨y,ay,(test i y hi ay).mpr (.inr ⟨fi,fy⟩)⟩
      · exact False.elim (noTop _ _ hi hz fi fy)
  · intro i j z hi hj hz e d
    rcases (test _ _ hi hz).mp e with fi|⟨fxi,fn⟩ <;>
      rcases (test _ _ hj hz).mp d with fj|⟨fxj,fn'⟩
    · exact rows.2 _ _ _ (incl i hi) (incl j hj) (inclA _ hz) fi fj
    · exact False.elim (noTop _ _ hi (inclA _ hz) fi fn')
    · exact False.elim (noTop _ _ hj (inclA _ hz) fj fn)
    · exact rows.2 _ _ _ (incl i hi) (incl j hj) ((ha x).mpr (.inr rfl)) fxi fxj

theorem hasLimit (h : Models s) (fa : KFinite s A) :
    ∃ n, Num s n ∧ Limit s n A := by
  obtain ⟨P,hp⟩ := h.power A
  obtain ⟨D,hD⟩ : ∃ D, ∀ u, s.mem u D ↔ s.mem u P ∧
      ∃ n, Num s n ∧ Limit s n u := by separate_fo h
  have base : s.mem s.zero D := by
    obtain ⟨one,h1⟩ := h.adjoin s.zero s.zero
    refine (hD _).mpr ⟨(hp _).mpr (fun y hy => (h.empty y hy).elim),
      one,succNum h (numZero s) h1,?_⟩
    intro f rows
    obtain ⟨z,hz,_⟩ := rows.1 _ (succMem h1)
    exact h.empty _ hz
  have step : ClosedUnder s A D := by
    intro u x v hu hx hv
    obtain ⟨up,n,hn,lim⟩ := (hD _).mp hu
    obtain ⟨k,hk⟩ := h.adjoin n n
    exact (hD _).mpr ⟨(hp _).mpr (sub_add ((hp _).mp up) hx hv),
      k,succNum h hn hk,limitStep h hk hv lim⟩
  exact ((hD _).mp (fa D base step)).2

theorem compareNum (h : Models s) {i j : M} (ni : Num s i) (nj : Num s j) :
    Up s i j ∨ s.mem i j := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨A,hA⟩ : ∃ A, ∀ z, s.mem z A ↔ s.mem z N ∧
      (Up s i z ∨ s.mem i z) := by separate_fo h
  have ind : Ind s A := by
    refine ⟨(hA _).mpr ⟨(hN _).mpr (numZero s),.inl (numGood h ni).2.1⟩,?_⟩
    intro z hz
    obtain ⟨k,hk⟩ := h.adjoin z z
    obtain ⟨nz,ih⟩ := (hA _).mp hz
    refine ⟨k,(hA _).mpr ⟨(hN _).mpr (succNum h ((hN _).mp nz) hk),?_⟩,hk⟩
    rcases ih with (e|m)|m
    · exact .inr ((hk i).mpr (.inr e.symm))
    · exact .inl ((numGood h ni).2.2 _ _ m hk)
    · exact .inr ((hk i).mpr (.inl m))
  exact ((hA _).mp (nj A ind)).2

theorem collide (h : Models s) (hn : Num s n) (lim : Limit s n A)
    {f} (total : ∀ i, s.mem i n → ∃ z, s.mem z A ∧ Graph s f i z) :
    ∃ i j z, s.mem i n ∧ s.mem j n ∧ s.mem i j ∧ s.mem z A ∧
      Graph s f i z ∧ Graph s f j z := by
  apply Classical.byContradiction
  intro none
  refine lim f ⟨total,?_⟩
  intro i j z hi hj hz fi fj
  rcases compareNum h (numLt h hn hi) (numLt h hn hj) with (e|m)|m
  · exact e.symm
  · exact False.elim (none ⟨j,i,z,hj,hi,m,hz,fj,fi⟩)
  · exact False.elim (none ⟨i,j,z,hi,hj,m,hz,fi,fj⟩)

variable (s)

def At (f a b c x : M) := Graph s f (s.pair (s.pair a b) c) x

def Covers (n C f : M) :=
  ∀ a b c, s.mem a b → s.mem b c → s.mem c n → ∃ x, s.mem x C ∧ At s f a b c x

def Overlap (n C f : M) :=
  ∃ a b c d x, s.mem a b ∧ s.mem b c ∧ s.mem c d ∧ s.mem d n ∧
    s.mem x C ∧ At s f a b c x ∧ At s f b c d x

def Row (n C f i j R : M) :=
  ∀ z, s.mem z R ↔ s.mem z C ∧ ∃ k, s.mem k n ∧ s.mem j k ∧ At s f i j k z

def Outer (n C P f i Y : M) :=
  ∀ R, s.mem R Y ↔ s.mem R P ∧ ∃ j, s.mem j n ∧ s.mem i j ∧ Row s n C f i j R

/-- The initial segment is uniform for every colouring, even when a
triple has several permitted colours. A single shared colour suffices. -/
def Adjacent :=
  ∀ C, KFinite s C → ∃ n, Num s n ∧ ∀ f, Covers s n C f → Overlap s n C f

variable {s}

theorem adjacent (h : Models s) : Adjacent s := by
  intro C fc
  obtain ⟨P,hp⟩ := h.power C
  obtain ⟨Q,hq⟩ := h.power P
  obtain ⟨n,hn,lim⟩ := hasLimit h (powerFin h (powerFin h fc hp) hq)
  refine ⟨n,hn,?_⟩
  intro f total
  obtain ⟨U,box⟩ := pairBox h n Q
  obtain ⟨g,hg⟩ : ∃ g, ∀ u, s.mem u g ↔ s.mem u U ∧
      ∃ i Y, u = s.pair i Y ∧ Outer s n C P f i Y := by separate_fo h
  have chooseOuter (i) (hi : s.mem i n) : ∃ Y, s.mem Y Q ∧ Graph s g i Y := by
    obtain ⟨Y,hY⟩ : ∃ Y, ∀ R, s.mem R Y ↔ s.mem R P ∧
        ∃ j, s.mem j n ∧ s.mem i j ∧ Row s n C f i j R := by separate_fo h
    have yq := (hq Y).mpr fun R hy => ((hY R).mp hy).1
    exact ⟨Y,yq,(hg _).mpr ⟨box _ _ hi yq,i,Y,rfl,hY⟩⟩
  have readOuter (i Y) (hi : Graph s g i Y) : Outer s n C P f i Y := by
    obtain ⟨_,j,Z,e,t⟩ := (hg _).mp hi
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact t
  obtain ⟨a,b,Y,_,hb,ab,_,ay,by'⟩ := collide h hn lim chooseOuter
  obtain ⟨R,hr⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z C ∧
      ∃ k, s.mem k n ∧ s.mem b k ∧ At s f a b k z := by separate_fo h
  have rp := (hp _).mpr fun z hz => ((hr z).mp hz).1
  have ry := (readOuter a Y ay R).mpr ⟨rp,b,hb,ab,hr⟩
  obtain ⟨_,c,hc,bc,row⟩ := (readOuter b Y by' R).mp ry
  obtain ⟨z,hz,t⟩ := total a b c ab bc hc
  have zr := (hr z).mpr ⟨hz,c,hc,bc,t⟩
  obtain ⟨_,d,hd,cd,u⟩ := (row z).mp zr
  exact ⟨a,b,c,d,z,ab,bc,cd,hd,hz,t,u⟩

def adjacentSentence : Sentence Adjacent := by reify_fo
theorem adjacent_closed : adjacentSentence.form.Closed := by check_fo_closed

open Erase
def FiniteWindow := purify adjacentSentence.form

theorem finiteWindow_pure : PureForm FiniteWindow ∧ FiniteWindow.Closed :=
  ⟨purify_pure _,purify_closed adjacent_closed⟩

/-- This is an actual first-order derivability statement. -/
theorem pure_finite_window : Proves PureZC FiniteWindow := by
  apply (pure_iff adjacentSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (adjacentSentence.correct s v).mpr (adjacent h)

end ZF.Window

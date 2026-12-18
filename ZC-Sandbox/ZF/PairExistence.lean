import ZF.FinitePower
import ZF.PairCode

/-!
# Bounded binary coding in ZC

Use H = P(P(ω)). To code x,y ∈ H, put ∅ in their code and include a tagged
copy of each member of x or y. A tag shifts the underlying natural numbers
by two and adjoins 0 or 1. The range stays inside H even after repeated
pairing. All images are built by Separation from an explicit power set.
-/

namespace ZF.Code
open Stage
namespace Coding
variable {M : Type} (s : Str M)

def Tag (t x u : M) :=
  ∀ j, s.mem j u ↔ j = t ∨ ∃ i k, s.mem i x ∧ Succ s i k ∧ Succ s k j

def Payload (one x y u : M) :=
  u = s.zero ∨ (∃ t, s.mem t x ∧ Tag s s.zero t u) ∨
    ∃ t, s.mem t y ∧ Tag s one t u

def Pair (one x y z : M) := ∀ u, s.mem u z ↔ Payload s one x y u

variable {s} {N P H a b x y z t u v one : M}

theorem succInj (h : Models s) {n m j : M} (hn : Succ s n j) (hm : Succ s m j) : n = m := by
  rcases (hm n).mp (succMem hn) with ha|ha
  · rcases (hn m).mp (succMem hm) with hb|hb
    · obtain ⟨U,hu⟩ := h.pairing n m
      have nu := (hu _).mpr (.inl rfl)
      have mu := (hu _).mpr (.inr rfl)
      obtain ⟨x,hx,hf⟩ := h.foundation U ⟨n,nu⟩
      rcases (hu x).mp hx with rfl|rfl
      · exact (hf _ hb mu).elim
      · exact (hf _ ha nu).elim
    · exact hb.symm
  · exact ha

theorem succNz (h : Models s) (ha : Succ s a b) : b ≠ s.zero := by
  intro he
  subst b
  exact h.empty _ (succMem ha)

theorem notLow (h : Models s) {j k : M} (hj : Succ s a j) (hk : Succ s j k)
    (ht : t = s.zero ∨ Succ s s.zero t) : k ≠ t := by
  rintro rfl
  rcases ht with rfl|ht
  · exact succNz h hk rfl
  · exact succNz h hj (succInj h hk ht)

theorem tagNz (h : Models s) (ht : Tag s t x u) : u ≠ s.zero := by
  have htu := (ht t).mpr (.inl rfl)
  rintro rfl
  exact h.empty t htu

theorem tagHead (h : Models s) (ht : a = s.zero ∨ Succ s s.zero a)
    (hx : Tag s a x u) (hy : Tag s b y u) : a = b := by
  rcases (hy a).mp ((hx a).mpr (.inl rfl)) with e | ⟨i,k,_,hi,hk⟩
  · exact e
  · exact (notLow h hi hk ht rfl).elim

theorem tagSub (h : Models s) (ht : t = s.zero ∨ Succ s s.zero t)
    (hx : Tag s t x u) (hy : Tag s t y u) (i : M) (hi : s.mem i x) : s.mem i y := by
  obtain ⟨j,hj⟩ := h.adjoin i i
  obtain ⟨k,hk⟩ := h.adjoin j j
  have hm := (hx k).mpr (.inr ⟨i,j,hi,hj,hk⟩)
  obtain ⟨l,m,hl,hs,hs'⟩ := ((hy k).mp hm).resolve_left (notLow h hj hk ht)
  obtain rfl := succInj h hk hs'
  obtain rfl := succInj h hj hs
  exact hl

theorem tagInj (h : Models s) (ht : t = s.zero ∨ Succ s s.zero t)
    (hx : Tag s t x u) (hy : Tag s t y u) : x = y :=
  h.ext fun i => ⟨tagSub h ht hx hy i,tagSub h ht hy hx i⟩

theorem lowNum (h : Models s) (ht : t = s.zero ∨ Succ s s.zero t) : Num s t := by
  rcases ht with rfl|ht
  · exact numZero s
  · exact succNum h (numZero s) ht

theorem shifted (h : Models s) (hn : Omega s N) (hp : Power s N P)
    (ht : t = s.zero ∨ Succ s s.zero t) (hx : s.mem x P) {j}
    (hj : j = t ∨ ∃ i k, s.mem i x ∧ Succ s i k ∧ Succ s k j) : s.mem j N := by
  apply (hn j).mpr
  rcases hj with rfl|⟨i,k,hi,hk,hj⟩
  · exact lowNum h ht
  · exact succNum h (succNum h ((hn i).mp ((hp x).mp hx _ hi)) hk) hj

theorem tagExists (h : Models s) (hn : Omega s N) (hp : Power s N P)
    (ht : t = s.zero ∨ Succ s s.zero t) (hx : s.mem x P) : ∃ u, Tag s t x u := by
  obtain ⟨u,hu⟩ : ∃ u, ∀ j, s.mem j u ↔ s.mem j N ∧
      (j = t ∨ ∃ i k, s.mem i x ∧ Succ s i k ∧ Succ s k j) := by separate_fo h
  exact ⟨u,fun j => (hu j).trans ⟨And.right,fun hj => ⟨shifted h hn hp ht hx hj,hj⟩⟩⟩

theorem payloadMem (h : Models s) (hn : Omega s N) (hp : Power s N P) (hH : Power s P H)
    (ho : Succ s s.zero one) (hx : s.mem x H) (hy : s.mem y H)
    (hu : Payload s one x y u) : s.mem u P := by
  apply (hp u).mpr
  intro j hj
  rcases hu with rfl | ⟨t,ht,hu⟩ | ⟨t,ht,hu⟩
  · exact (h.empty j hj).elim
  · exact shifted h hn hp (.inl rfl) ((hH x).mp hx _ ht) ((hu _).mp hj)
  · exact shifted h hn hp (.inr ho) ((hH y).mp hy _ ht) ((hu _).mp hj)

theorem pairExists (h : Models s) (hn : Omega s N) (hp : Power s N P) (hH : Power s P H)
    (ho : Succ s s.zero one) (hx : s.mem x H) (hy : s.mem y H) :
    ∃ z, s.mem z H ∧ Pair s one x y z := by
  obtain ⟨z,hz⟩ : ∃ z, ∀ u, s.mem u z ↔ s.mem u P ∧ Payload s one x y u :=
    by separate_fo h
  exact ⟨z,(hH z).mpr (fun u hu => ((hz _).mp hu).1),
    fun u => (hz u).trans ⟨And.right,fun hu => ⟨payloadMem h hn hp hH ho hx hy hu,hu⟩⟩⟩

theorem leftSub (h : Models s) (hn : Omega s N) (hp : Power s N P) (hH : Power s P H)
    (ho : Succ s s.zero one) (hx : s.mem x H)
    (hz : Pair s one x y z) (hz' : Pair s one a b z)
    (i : M) (hi : s.mem i x) : s.mem i a := by
  obtain ⟨u,hu⟩ := tagExists h hn hp (.inl rfl) ((hH x).mp hx i hi)
  have hu' := (hz u).mpr (.inr (.inl ⟨i,hi,hu⟩))
  rcases (hz' _).mp hu' with e | ⟨j,hj,ge⟩ | ⟨j,_,ge⟩
  · exact (tagNz h hu e).elim
  · obtain rfl := tagInj h (.inl rfl) hu ge
    exact hj
  · exact (succNz h ho (tagHead h (.inr ho) ge hu)).elim

theorem rightSub (h : Models s) (hn : Omega s N) (hp : Power s N P) (hH : Power s P H)
    (ho : Succ s s.zero one) (hy : s.mem y H)
    (hz : Pair s one x y z) (hz' : Pair s one a b z)
    (i : M) (hi : s.mem i y) : s.mem i b := by
  obtain ⟨u,hu⟩ := tagExists h hn hp (.inr ho) ((hH y).mp hy i hi)
  have hu' := (hz u).mpr (.inr (.inr ⟨i,hi,hu⟩))
  rcases (hz' _).mp hu' with e | ⟨j,_,ge⟩ | ⟨j,hj,ge⟩
  · exact (tagNz h hu e).elim
  · exact (succNz h ho (tagHead h (.inr ho) hu ge)).elim
  · obtain rfl := tagInj h (.inr ho) hu ge
    exact hj

theorem graph (h : Models s) (one H : M) :
    ∃ G, ∀ x y z, Enc s H G x y z ↔
      s.mem x H ∧ s.mem y H ∧ s.mem z H ∧ Pair s one x y z := by
  obtain ⟨A,hA⟩ := pairBox h H H
  obtain ⟨B,hB⟩ := pairBox h H A
  obtain ⟨G,hG⟩ : ∃ G, ∀ t, s.mem t G ↔ s.mem t B ∧
      ∃ x y z, t = s.pair x (s.pair y z) ∧ s.mem x H ∧ s.mem y H ∧ s.mem z H ∧ Pair s one x y z := by separate_fo h
  refine ⟨G,fun x y z => ⟨?_,?_⟩⟩
  · rintro ⟨hx,hy,hz,hg⟩
    obtain ⟨_,u,v,w,e,_,_,_,pr⟩ := (hG _).mp hg
    obtain ⟨rfl,eq⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨hx,hy,hz,pr⟩
  · rintro ⟨hx,hy,hz,pr⟩
    exact ⟨hx,hy,hz,(hG _).mpr ⟨hB _ _ hx (hA _ _ hy hz),x,y,z,rfl,hx,hy,hz,pr⟩⟩

end Coding

open Coding

theorem exists_admissible {M : Type} {s : Str M} (h : Models s) :
    ∃ H G, Admissible s H G := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨P,hP⟩ := h.power N
  obtain ⟨H,hH⟩ := h.power P
  obtain ⟨o,ho⟩ := h.adjoin s.zero s.zero
  obtain ⟨G,hG⟩ := graph h o H
  refine ⟨H,G,(hH _).mpr (fun t ht => (h.empty t ht).elim),?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨z,hz,pr⟩ := pairExists h hN hP hH ho hx hy
    refine ⟨z,(hG _ _ _).mpr ⟨hx,hy,hz,pr⟩,?_⟩
    intro u hu
    have pu := ((hG _ _ _).mp hu).2.2.2
    exact h.ext fun t => (pu t).trans (pr t).symm
  · rintro x y z he rfl
    have pr := ((hG _ _ _).mp he).2.2.2
    exact h.empty _ ((pr s.zero).mpr (.inl rfl))
  · intro x y a b z he ef
    obtain ⟨hx,hy,_,pr⟩ := (hG _ _ _).mp he
    obtain ⟨ha,hb,_,qr⟩ := (hG _ _ _).mp ef
    exact ⟨h.ext fun i => ⟨leftSub h hN hP hH ho hx pr qr i,leftSub h hN hP hH ho ha qr pr i⟩,
      h.ext fun i => ⟨rightSub h hN hP hH ho hy pr qr i,rightSub h hN hP hH ho hb qr pr i⟩⟩

end ZF.Code

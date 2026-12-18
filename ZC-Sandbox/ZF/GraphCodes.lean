import ZF.PairExistence
import ZF.Selectors
import ZF.Window

/-!
# A bounded address space for vertices

For the alphabet D and any available coding domain B, use H=P(D×B).
An atom d is represented by {(d,∅)}. A pair of addresses is stored by
tagging the second coordinates of the two sets. We also place (∅,∅) in
the output. All sets used as intermediate codes have fixed bounds.
-/
namespace ZF.Ray
open Stage Window Code
set_option maxHeartbeats 1800000
variable {M : Type} (s : Str M)

def Atom (d x : M) := ∀ t, s.mem t x ↔ t = s.pair d s.zero

def Big (D H G : M) := Admissible s H G ∧
    ∀ d, s.mem d D → ∃ x, s.mem x H ∧ Atom s d x

namespace Addr

def Tagged (B F i x u : M) :=
  ∃ a b c, s.mem (s.pair a b) x ∧ Enc s B F i b c ∧ u = s.pair a c

def Entry (B F j x y u : M) :=
  u = s.pair s.zero s.zero ∨ Tagged s B F s.zero x u ∨ Tagged s B F j y u

def Pack (B F j x y z : M) := ∀ u, s.mem u z ↔ Entry s B F j x y u

variable {s} {D A B F H G i j x y z u v : M}

theorem member (h : Models s) (prod : Codes.ProductSpace s D B A)
    (hp : Power s A H) (hx : s.mem x H) (tag : Tagged s B F i x u) :
    s.mem u A := by
  obtain ⟨a,b,c,hab,hc,rfl⟩ := tag
  obtain ⟨e,f,he,_,eq⟩ := (prod _).mp ((hp _).mp hx _ hab)
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact (prod _).mpr ⟨a,c,he,hc.2.2.1,rfl⟩

theorem pack (h : Models s) (prod : Codes.ProductSpace s D B A)
    (hp : Power s A H) (hb : Admissible s B F) (hd : s.mem s.zero D)
    (j : M) (hx : s.mem x H) (hy : s.mem y H) :
    ∃ z, s.mem z H ∧ Pack s B F j x y z := by
  obtain ⟨z,hz⟩ : ∃ z, ∀ u, s.mem u z ↔ s.mem u A ∧ Entry s B F j x y u :=
    by separate_fo h
  refine ⟨z,(hp z).mpr (fun u hu => ((hz _).mp hu).1),
    fun u => (hz _).trans ⟨And.right,fun hu => ⟨?_,hu⟩⟩⟩
  rcases hu with rfl|hu|hu
  · exact (prod _).mpr ⟨_,_,hd,hb.1,rfl⟩
  · exact member h prod hp hx hu
  · exact member h prod hp hy hu

theorem read (h : Models s) (hb : Admissible s B F) {a b c}
    (hc : Enc s B F i b c) :
    Tagged s B F j x (s.pair a c) → i = j ∧ s.mem (s.pair a b) x := by
  rintro ⟨a',b',c',hx,he,eq⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  obtain ⟨rfl,rfl⟩ := hb.2.2.2 _ _ _ _ _ hc he
  exact ⟨rfl,hx⟩

theorem recover (h : Models s) (hb : Admissible s B F) (hj : j ≠ s.zero)
    (pr : Pack s B F j x y z) {a b c} (hc : Enc s B F i b c)
    (hm : s.mem (s.pair a c) z) :
    (i = s.zero → s.mem (s.pair a b) x) ∧ (i = j → s.mem (s.pair a b) y) := by
  rcases (pr _).mp hm with eq|hx|hy
  · exact (hb.2.2.1 _ _ _ hc (h.pair_inj.mp eq).2).elim
  · obtain ⟨e,t⟩ := read h hb hc hx
    exact ⟨fun _ => t,fun k => (hj (k.symm.trans e)).elim⟩
  · obtain ⟨e,t⟩ := read h hb hc hy
    exact ⟨fun k => (hj (e.symm.trans k)).elim,fun _ => t⟩

theorem recoverBoth (h : Models s) (prod : Codes.ProductSpace s D B A)
    (hp : Power s A H) (hb : Admissible s B F) (hj : j ≠ s.zero) (bj : s.mem j B)
    (hx : s.mem x H) (hy : s.mem y H) (pr : Pack s B F j x y z)
    (qr : Pack s B F j u v z) : Sub s x u ∧ Sub s y v := by
  constructor
  · intro t ht
    obtain ⟨a,b,_,bb,rfl⟩ := (prod _).mp ((hp _).mp hx _ ht)
    obtain ⟨c,hc,_⟩ := hb.2.1 _ _ hb.1 bb
    exact (recover h hb hj qr hc
      ((pr _).mpr (.inr (.inl ⟨a,b,c,ht,hc,rfl⟩)))).1 rfl
  · intro t ht
    obtain ⟨a,b,_,bb,rfl⟩ := (prod _).mp ((hp _).mp hy _ ht)
    obtain ⟨c,hc,_⟩ := hb.2.1 _ _ bj bb
    exact (recover h hb hj qr hc
      ((pr _).mpr (.inr (.inr ⟨a,b,c,ht,hc,rfl⟩)))).2 rfl

theorem graph (h : Models s) (B F j H : M) :
    ∃ G, ∀ x y z, Enc s H G x y z ↔
      s.mem x H ∧ s.mem y H ∧ s.mem z H ∧ Pack s B F j x y z := by
  obtain ⟨U,hU⟩ := pairBox h H H
  obtain ⟨V,hV⟩ := pairBox h H U
  obtain ⟨G,hG⟩ : ∃ G, ∀ t, s.mem t G ↔ s.mem t V ∧
      ∃ x y z, t = s.pair x (s.pair y z) ∧ s.mem x H ∧ s.mem y H ∧
        s.mem z H ∧ Pack s B F j x y z := by separate_fo h
  refine ⟨G,fun x y z => ⟨?_,?_⟩⟩
  · rintro ⟨hx,hy,hz,hg⟩
    obtain ⟨_,u,v,w,e,_,_,_,pr⟩ := (hG _).mp hg
    obtain ⟨rfl,eq⟩ := h.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨hx,hy,hz,pr⟩
  · rintro ⟨hx,hy,hz,pr⟩
    exact ⟨hx,hy,hz,(hG _).mpr ⟨hV _ _ hx (hU _ _ hy hz),x,y,z,rfl,hx,hy,hz,pr⟩⟩

theorem big (h : Models s) (hd : s.mem s.zero D) : ∃ H G, Big s D H G := by
  obtain ⟨B,F,hb⟩ := exists_admissible h
  obtain ⟨j,ej,_⟩ := hb.2.1 _ _ hb.1 hb.1
  have hj := hb.2.2.1 _ _ _ ej
  have bj := ej.2.2.1
  obtain ⟨A,prod⟩ := Codes.product h D B
  obtain ⟨H,hp⟩ := h.power A
  obtain ⟨G,hg⟩ := graph h B F j H
  refine ⟨H,G,⟨(hp _).mpr (fun t ht => (h.empty t ht).elim),?_,?_,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨z,hz,pr⟩ := pack h prod hp hb hd j hx hy
    refine ⟨z,(hg _ _ _).mpr ⟨hx,hy,hz,pr⟩,?_⟩
    intro u hu
    have pu := ((hg _ _ _).mp hu).2.2.2
    exact h.ext fun t => (pu t).trans (pr t).symm
  · rintro x y z he rfl
    have pr := ((hg _ _ _).mp he).2.2.2
    exact h.empty _ ((pr (s.pair s.zero s.zero)).mpr (.inl rfl))
  · intro x y a b z he ef
    obtain ⟨hx,hy,_,pr⟩ := (hg _ _ _).mp he
    obtain ⟨ha,hb',_,qr⟩ := (hg _ _ _).mp ef
    obtain ⟨xa,yb⟩ := recoverBoth h prod hp hb hj bj hx hy pr qr
    obtain ⟨ax,by'⟩ := recoverBoth h prod hp hb hj bj ha hb' qr pr
    exact ⟨h.ext fun t => ⟨xa t,ax t⟩,h.ext fun t => ⟨yb t,by' t⟩⟩
  · intro d hd'
    obtain ⟨x,hx⟩ := h.pairing (s.pair d s.zero) (s.pair d s.zero)
    have ax : Atom s d x := fun u => by simp [hx]
    refine ⟨x,(hp _).mpr ?_,ax⟩
    intro t ht
    obtain rfl := (ax _).mp ht
    exact (prod _).mpr ⟨_,_,hd',hb.1,rfl⟩

end Addr
end ZF.Ray

import ZF.RecordCode
import ZF.RecordChartExist
import ZF.AlphabetCarry
import ZF.RecordOrbit

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)

def Candidate (N V T E I P F e x j : M) :=
  ∃ t c g l r q a, Alphabet.Diagram s N I P t c g l r q a ∧
    Chart s N V T E e x t c g l r q a ∧ Graph s F (Alphabet.key s t c g l r q a) j

variable {s} {N W T E V U D L B A I J X Y H R F f g k p e d c t x y z a b i
    C K O Z Q w u v j r l q m n S : M}

variable {P : M}

theorem options (h : Models s) (hn : Omega s N) (law : Ray.LocalLaws s N C K H W T E)
    (iv : Invariant s W T E V) (uw : Sub s U W) (sp : Space s N V I X)
    (ax : Act s W T E X A) (colors : Colors s T V P) (pack : Alphabet.Pack s N I P J F) :
    ∃ O, Options s N W T E U X A J O := by
  obtain ⟨L,l⟩ := product h N U
  obtain ⟨D,d⟩ := h.power L
  obtain ⟨H',p'⟩ := product h D X
  obtain ⟨Q,q'⟩ := product h H' J
  obtain ⟨O,m⟩ : ∃ O, ∀ z, s.mem z O ↔ s.mem z Q ∧
      ∃ e x j, z = s.pair (s.pair e x) j ∧ Candidate s N V T E I P F e x j := by separate_fo h
  have get (e x j) (p : Graph s O (s.pair e x) j) :
      s.mem j J ∧ Candidate s N V T E I P F e x j := by
    obtain ⟨hz,_,_,_,eq,a⟩ := (m _).mp p
    obtain ⟨u,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp u
    obtain ⟨_,_,_,hj,q⟩ := (q' _).mp hz
    obtain ⟨_,rfl⟩ := h.pair_inj.mp q
    exact ⟨hj,a⟩
  have put (e x j) (w : Word s N U e) (hx : s.mem x X) (hj : s.mem j J)
      (p : Candidate s N V T E I P F e x j) : Graph s O (s.pair e x) j := by
    have b := (d _).mpr (fun _ u => (l _).mpr (w.1 _ u))
    exact (m _).mpr ⟨(q' _).mpr ⟨_,_,(p' _).mpr ⟨_,_,b,hx,rfl⟩,hj,rfl⟩,_,_,_,rfl,p⟩

  refine ⟨O,?_,?_,?_⟩
  · intro e x he hx
    obtain ⟨t,c,g,l,r,q,a,di,b⟩ := chart h hn law.2.1 iv.1 colors he ((sp _).mp hx) E
    obtain ⟨i,hi,f⟩ := pack.1 _ ⟨_,_,_,_,_,_,_,rfl,di⟩
    obtain ⟨_,_,sd,sl,we⟩ := he
    exact ⟨i,hi,put _ _ _ (we.weaken sd.2 sl.2) hx hi
      ⟨_,_,_,_,_,_,_,di,b,(f _).mpr rfl⟩⟩
  · intro k e d x y ak _ wd ew hx xy j a'
    obtain ⟨hj,t,c,g,l,r,q,a,di,b,f⟩ := get _ _ _ a'
    obtain ⟨hy,mv⟩ := (ax.2 _ _ _ ak hx).mp xy
    exact put _ _ _ wd hy hj ⟨_,_,_,_,_,_,_,di,b.change h law.2.1 iv ak ew mv,f⟩
  · intro e x y j he hx hy p q
    obtain ⟨_,t,c,g,l,r,q₁,a,di,b,f⟩ := get _ _ _ p
    obtain ⟨_,_,_,_,_,_,_,_,di',b',f'⟩ := get _ _ _ q
    have eq := pack.2 _ _ _ ⟨_,_,_,_,_,_,_,rfl,di⟩ ⟨_,_,_,_,_,_,_,rfl,di'⟩ f f'
    unfold Alphabet.key at eq
    obtain ⟨rfl,eq1⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,eq2⟩ := h.pair_inj.mp eq1
    obtain ⟨rfl,eq3⟩ := h.pair_inj.mp eq2
    obtain ⟨rfl,eq4⟩ := h.pair_inj.mp eq3
    obtain ⟨rfl,eq5⟩ := h.pair_inj.mp eq4
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq5
    obtain ⟨k,ak,ew,mv⟩ := b.orbit b' h hn law iv.1 uw he
    exact ⟨k,ak,ew,(ax.2 _ _ _ ak hx).mpr ⟨hy,mv⟩⟩

end ZF.Record

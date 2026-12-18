import ZF.ProbeLower
import ZF.Alphabet
import ZF.RecordChart
import ZF.RecordEnum

/-!
# The two cuts and the alphabet used for their comparison

Probes give the reverse inclusion as well as the lower injection. This
identifies the support neighbourhood exactly, for any internal indices.
-/
namespace ZF.Record.Probe
open Stage Window Codes Hom Ray
set_option maxHeartbeats 8000000
set_option maxRecDepth 42000
variable {M : Type} {s : Str M} {N C K H W T E U V I J n f a b c d : M}

theorem neighbourhood (h : Models s) (hn : Omega s N) (pal : Palette s N n f C)
    (law : LocalLaws s N C K H W T E) (cg : ColourGraph s N n f K)
    (bc : s.mem b c) (cd : s.mem c d)
    (v : Tail.Upper s N n f T b c d V) (u : Tail.Lower s N n f T c d U) :
    Expansion s W E V U := by
  have sub := (Tail.Zone.invariant u law.2.1 E).1
  have pb := probes h law sub (V:=V)
    (fun _ _ _ _ _ hx nx => Tail.isolate h hn law.2.1 pal cg v u hx nx)
  intro x
  refine ⟨fun hx => ⟨sub _ hx,?_⟩,
    fun m => Tail.expanded_upper h hn law cg bc cd v u m.2⟩
  obtain ⟨L,l,e⟩ := one h x
  have xl := (e x).mpr rfl
  obtain ⟨y,hy,g⟩ := pb L ⟨l,fun _ z => (e _).mp z ▸ hx⟩ x xl
  exact .inr ⟨y,hy,law.2.2.2.1 _ _ ((g x xl).mpr rfl)⟩

theorem colors (h : Models s) (hn : Omega s N) (nn : s.mem n N)
    (pc : PowerChain s N n f) (pal : Palette s N n f C) (tab : Table s N C H W T)
    (ab : s.mem a b) (bn : s.mem b n)
    (fa : Graph s f a I) (fb : Graph s f b J) (v : Tail.Upper s N n f T b c d V) :
    ∃ P F, Colors s T V P ∧ Alphabet.Pack s N I P J F := by
  obtain ⟨P,hp⟩ : ∃ P, ∀ x, s.mem x P ↔ s.mem x C ∧
      ∃ i j, Located s N n f x i j ∧ (j = s.zero → Up s b i) := by separate_fo h
  have num := (hn _).mp nn
  obtain ⟨F,pack⟩ := Alphabet.pack h hn num pc ab (.inr bn) fa fb
    (C:=P) (fun _ m => ((hp _).mp m).2)
  refine ⟨P,F,?_,pack⟩
  rintro x z hx ⟨l,p,Q,nx⟩
  obtain ⟨_,_,_,_,i,j,nx',loc,cut⟩ := (v _).mp hx
  obtain rfl := (tab.unique nx nx').2.1
  refine (hp _).mpr ⟨(pal _).mpr ⟨i,j,loc⟩,i,j,loc,?_⟩
  intro hz
  exact (Window.compareNum h (numLt h num bn) ((hn _).mp loc.1)).resolve_right (cut.1.1 hz)

end ZF.Record.Probe

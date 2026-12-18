import ZF.ProbeEncode
import ZF.RecordAction
import ZF.HomPower
import ZF.HomInj
import ZF.LiftZone

/-! Equivariant injection from expanded records into the supported power.
The tag and probe tests are evaluated by a single separated relation. -/
namespace ZF.Record.Probe
open Stage Window Codes Hom Ray
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000
variable {M : Type} (s : Str M)

def Represents (T E b X r y : M) := ∀ x, s.mem x X → (s.mem x y ↔ Eval s T E b r x)

variable {s} {N C K H W T E U V I J X A Y B Z R b g k : M}
variable {i x y z a m e d D L F L' D' t p q r u v w : M}

theorem represent (h : Models s) (tab : Table s N C H W T) (sub : Sub s U W)
    (act : Act s W T E X A) (sy : SupportedPower s W T E X A Y)
    (vr : Valid s N U J r) (b : M) : ∃ y, s.mem y Y ∧ Represents s T E b X r y := by
  obtain ⟨y,f⟩ : ∃ y, ∀ x, s.mem x y ↔ s.mem x X ∧ Eval s T E b r x := by separate_fo h
  obtain ⟨L,l,fix⟩ := fixed h vr
  have rep : Represents s T E b X r y :=
    fun _ hx => (f _).trans ⟨And.right,fun e => ⟨hx,e⟩⟩
  refine ⟨y,(sy y).mpr ⟨fun _ m => ((f _).mp m).1,L,⟨l.1,fun _ m => sub _ (l.2 _ m)⟩,?_⟩,rep⟩
  intro g ag fg x x' hx a
  obtain ⟨hx',m⟩ := (act.2 _ _ _ ag hx).mp a
  exact (rep _ hx).trans ((moved h tab ag (fix g fg) m).trans (rep _ hx').symm)

theorem lower (h : Models s) (hn : Omega s N) (tab : Table s N C H W T)
    (sub : Sub s U W) (sp : Space s N V I X) (act : Act s W T E X A)
    (pow : PowerStep s W T E X A Y B) (sz : Space s N U J Z) (ar : Act s W T E Z R)
    (pb : Probes s U V E) (mark : Markers s T V b J) (ne : I ≠ s.zero) :
    ∃ F, EquiInj s W T E Z R Y B F := by
  obtain ⟨P,hp⟩ := product h Z Y
  obtain ⟨F,hf⟩ : ∃ F, ∀ z, s.mem z F ↔ s.mem z P ∧
      ∃ r y, z = s.pair r y ∧ Represents s T E b X r y := by separate_fo h
  have rule {r y} (zr : s.mem r Z) :
      Graph s F r y ↔ s.mem y Y ∧ Represents s T E b X r y := by
    refine (hf _).trans ⟨?_,fun g => ⟨(hp _).mpr ⟨_,_,zr,g.1,rfl⟩,_,_,rfl,g.2⟩⟩
    rintro ⟨m,u,v,eq,a⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain ⟨_,_,_,j,eq'⟩ := (hp _).mp m
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
    exact ⟨j,a⟩

  refine ⟨F,?_,?_,?_⟩
  · intro r hr
    obtain ⟨y,hy,ry⟩ := represent h tab sub act pow.1 ((sz _).mp hr) b
    refine ⟨y,hy,fun z => (rule hr).trans ⟨?_,?_⟩⟩
    · rintro ⟨hz,rz⟩
      apply h.ext
      intro x
      by_cases hx : s.mem x X
      · exact (rz _ hx).trans (ry _ hx).symm
      · exact ⟨fun m => (hx (((pow.1 _).mp hz).1 _ m)).elim,
          fun m => (hx (((pow.1 _).mp hy).1 _ m)).elim⟩
    · rintro rfl
      exact ⟨hy,ry⟩
  · intro r u y hr hu ry uy
    exact injective h hn tab sp mark ne pb ((sz _).mp hr) ((sz _).mp hu)
      (fun _ hx => (((rule hr).mp ry).2 _ hx).symm.trans (((rule hu).mp uy).2 _ hx))
  · intro g r u y v ag hr ry ru yv
    obtain ⟨hu,mr⟩ := (ar.2 _ _ _ ag hr).mp ru
    obtain ⟨hy,j⟩ := (rule hr).mp ry
    obtain ⟨hv,_,k'⟩ := (pow.2.2.1 _ _ _ ag hy).mp yv
    refine (rule hu).mpr ⟨hv,?_⟩
    intro z hz
    obtain ⟨x,hx,xz⟩ := act.1.onto h tab ag hz
    have mx := ((act.2 _ _ _ ag hx).mp xz).2
    exact (k' _ _ hx xz).symm.trans ((j _ hx).trans (moved h tab ag mr mx))

variable {n f c : M}

theorem inhabitedIndex (h : Models s) (hn : Omega s N) (nn : s.mem n N)
    (pc : PowerChain s N n f) (an : s.mem a n) (fa : Graph s f a I) : I ≠ s.zero := by
  have num := (hn _).mp nn
  have iz : s.mem s.zero I := by
    rcases splitNum h (numLt h num an) with rfl|⟨j,_,sj⟩
    · have eq := pc.single (.inr an) fa pc.2.2.1
      exact eq.symm ▸ (hn _).mpr (numZero s)
    · have jn := (numGood h num).1 _ _ an (succMem sj)
      obtain ⟨K,fj⟩ := pc.value (.inr jn)
      exact ((pc.2.2.2 _ _ _ _ jn sj fj fa) _).mpr (fun _ m => (h.empty _ m).elim)
  exact fun eq => h.empty _ (eq ▸ iz)

theorem markers (h : Models s) (hn : Omega s N) (pal : Palette s N n f C)
    (law : LocalLaws s N C K H W T E) (nb : s.mem b N) (bn : s.mem b n)
    (fb : Graph s f b J) (v : Tail.Upper s N n f T b c d V) : Markers s T V b J := by
  intro i ij
  have hc := (pal (tip s b i)).mpr
    ⟨b,s.zero,nb,(hn _).mpr (numZero s),.inl ⟨rfl,bn,J,i,fb,ij,rfl⟩⟩
  obtain ⟨x,l,p,F,_,_,nx,_⟩ := law.2.2.2.2.2.2.2 _ s.zero s.zero hc (emptyFin _)
    (fun _ m => (h.empty _ m).elim) (fun _ => id)
  exact ⟨x,l,p,F,Tail.atTip h hn v nb bn fb ij nx,nx⟩

theorem injection (h : Models s) (hn : Omega s N) (nn : s.mem n N)
    (pc : PowerChain s N n f) (pal : Palette s N n f C) (cg : ColourGraph s N n f K)
    (law : LocalLaws s N C K H W T E)
    (ab : s.mem a b) (bc : s.mem b c) (cd : s.mem c d) (dn : s.mem d n)
    (fa : Graph s f a I) (fb : Graph s f b J)
    (v : Tail.Upper s N n f T b c d V) (u : Tail.Lower s N n f T c d U)
    (sp : Space s N V I X) (act : Act s W T E X A)
    (pow : PowerStep s W T E X A Y B) (sz : Space s N U J Z) (ar : Act s W T E Z R) :
    ∃ F, EquiInj s W T E Z R Y B F := by
  have num := (hn _).mp nn
  have tr := (numGood h num).1
  have bn := tr _ _ (tr _ _ dn cd) bc
  have ne := inhabitedIndex h hn nn pc (tr _ _ bn ab) fa
  have mark := markers h hn pal law ((hn _).mpr (numLt h num bn)) bn fb v
  have sub := (Tail.Zone.invariant u law.2.1 E).1
  have pb := probes h law sub (V:=V)
    (fun _ _ _ _ _ hx nx => Tail.isolate h hn law.2.1 pal cg v u hx nx)
  exact lower h hn law.2.1 sub sp act pow sz ar pb mark ne

end ZF.Record.Probe

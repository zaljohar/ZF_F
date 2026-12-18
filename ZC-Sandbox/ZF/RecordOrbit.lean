import ZF.RecordChart

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)
variable {s} {N W T E V U D L B A I J X Y H R F f g k p e d c t x y z a b i
    C K O Z Q w u v j r l q m n S : M}

/-- A common printed name is preserved by any graph map that matches
vertices with the same label. -/
theorem Printed.toMove (m : Printed s w a j x) (n : Printed s v a j y)
    (moved : ∀ i x y, Graph s w i x → Graph s v i y → Graph s f x y) :
    WordMove s f x y := by
  constructor
  · intro i u ix
    obtain ⟨k,ku,p⟩ := m.1 _ _ ix
    obtain ⟨z,kz,iz⟩ := n.2 _ _ p
    exact ⟨z,moved _ _ _ ku kz,iz⟩
  · intro i z iz
    obtain ⟨k,kz,p⟩ := n.1 _ _ iz
    obtain ⟨u,ku,iu⟩ := m.2 _ _ p
    exact ⟨u,moved _ _ _ ku kz,iu⟩

theorem Word.locations (w' : Word s D V w) (h : Models s) (fd : KFinite s D) :
    ∃ L, KFinite s L ∧ ∀ i x, Graph s w i x → s.mem x L := by
  obtain ⟨F,ff,k⟩ := finiteRange h fd (f:=w) w'.2
  exact ⟨F,ff,fun i _ m => k i _ (w'.ends h m).1 m⟩

def Required (s : Str M) (w v e x y : M) :=
  (∃ i, Graph s w i x ∧ Graph s v i y) ∨ (x = y ∧ ∃ j, Graph s e j x)

theorem required (h : Models s) (f : KFinite s L) (u : KFinite s U) (b : KFinite s B)
    (bw : ∀ i x, Graph s w i x → s.mem x L) (bv : ∀ i x, Graph s v i x → s.mem x U)
    (be : ∀ i x, Graph s e i x → s.mem x B) :
    ∃ k, KFinite s k ∧ (∀ x y, Graph s k x y ↔ Required s w v e x y) ∧
      ∀ z, s.mem z k → ∃ x y, z = s.pair x y ∧ Required s w v e x y := by
  obtain ⟨M,m'⟩ := h.binUnion L B
  obtain ⟨H,h'⟩ := h.binUnion U B
  obtain ⟨F,q'⟩ := product h M H
  obtain ⟨k,t'⟩ : ∃ k, ∀ z, s.mem z k ↔ s.mem z F ∧ ∃ x y,
      z = s.pair x y ∧ Required s w v e x y := by separate_fo h
  refine ⟨k,subsetFin h (productFin h (joinFin h f b m') (joinFin h u b h') q')
    (fun _ m => ((t' _).mp m).1),?_,fun _ m => ((t' _).mp m).2⟩
  intro x y
  apply (t' _).trans
  constructor
  · rintro ⟨_,_,_,q,a⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp q
    exact a
  · intro a
    refine ⟨(q' _).mpr ⟨x,y,(m' _).mpr ?_,(h' _).mpr ?_,rfl⟩,x,y,rfl,a⟩
    · rcases a with ⟨i,iw,_⟩|⟨rfl,j,je⟩
      · exact .inl (bw _ _ iw)
      · exact .inr (be _ _ je)
    · rcases a with ⟨i,_,iv⟩|⟨rfl,j,je⟩
      · exact .inl (bv _ _ iv)
      · exact .inr (be _ _ je)

theorem Chart.orbit (a₁ : Chart s N V T E e x t c g l r q a)
    (a₂ : Chart s N V T E e y t c g l r q a)
    (h : Models s) (hn : Omega s N) (law : Ray.LocalLaws s N C K H W T E)
    (vw : Sub s V W) (uw : Sub s U W)
    (he : ∃ D L, Small s N D ∧ Small s U L ∧ Word s D L e) :
    ∃ f, Auto s W T E f ∧ WordMove s f e e ∧ Move s f x y := by
  obtain ⟨A,w,D,rfl,sd,ww,wi,wc,wg,wr,wa,wb⟩ := a₁
  obtain ⟨B,v,F,rfl,sf,vw',vi,vc,vg,vr,va,vb⟩ := a₂
  obtain ⟨_,L,_,sl,we⟩ := he
  obtain ⟨L₁,f₁,b₁⟩ := ww.locations h sd.1
  obtain ⟨L₂,f₂,b₂⟩ := vw'.locations h sf.1
  obtain ⟨k,fin,m,b⟩ := required (e:=e) h f₁ f₂ sl.1 b₁ b₂ (fun _ _ u => (we.ends h u).2)
  have col (x y) (p : Required s w v e x y) : SameColour s T x y := by
    rcases p with ⟨i,ix,iy⟩|⟨rfl,i,ix⟩
    · obtain ⟨_,c',_,_,n⟩ := (law.2.1.2.1 x).mp (vw _ (ww.ends h ix).2)
      obtain ⟨y',u',_,_,_,a'⟩ := (vc i c').mp ((wc i c').mpr ⟨x,ix,_,_,_,n⟩)
      obtain rfl := vw'.2 _ _ _ iy u'
      exact ⟨_,_,_,_,_,_,_,n,a'⟩
    · obtain ⟨_,_,_,_,n⟩ := (law.2.1.2.1 _).mp (uw _ (sl.2 _ (we.ends h ix).2))
      exact ⟨_,_,_,_,_,_,_,n,n⟩
  have cross (i j x y z) (ix : Graph s w i x) (iy : Graph s v i y) (jz : Graph s e j z) :
      (x = z ↔ y = z) ∧ (Graph s E x z ↔ Graph s E y z) := by
    obtain ⟨eq,ed⟩ := wr _ _ _ _ ix jz
    obtain ⟨eq',ed'⟩ := vr _ _ _ _ iy jz
    exact ⟨eq.symm.trans eq',ed.symm.trans ed'⟩

  have iso : Isometry s W T E k := by
    refine ⟨?_,fun x y xy => col x y ((m _ _).mp xy),?_⟩
    · intro z hz
      obtain ⟨x,y,rfl,p⟩ := b _ hz
      obtain ⟨xw,yw⟩ := (col _ _ p).ends law.2.1
      exact ⟨x,y,xw,yw,rfl⟩
    · intro x y u v' xy uv
      rcases (m _ _).mp xy with ⟨i,ix,iy⟩|⟨rfl,i,ix⟩ <;>
        rcases (m _ _).mp uv with ⟨j,ju,jv⟩|⟨rfl,j,ju⟩
      · refine ⟨?_,(wg _ _ _ _ ix ju).symm.trans (vg _ _ _ _ iy jv)⟩
        constructor
        · rintro rfl; obtain rfl := wi _ _ _ ix ju; exact vw'.2 _ _ _ iy jv
        · rintro rfl; obtain rfl := vi _ _ _ iy jv; exact ww.2 _ _ _ ix ju
      · exact cross _ _ _ _ _ ix iy ju
      · obtain ⟨eq,adj⟩ := cross _ _ _ _ _ ju jv ix
        have sym := law.2.2.2.1
        exact ⟨eq_comm.trans (eq.trans eq_comm),
          ⟨fun a => sym _ _ (adj.mp (sym _ _ a)),fun a => sym _ _ (adj.mpr (sym _ _ a))⟩⟩
      · exact ⟨Iff.rfl,Iff.rfl⟩

  obtain ⟨f,sf',af⟩ := extend_auto h hn law fin iso
  have rel (i x y) (ix : Graph s w i x) (iy : Graph s v i y) : Graph s f x y :=
    sf' _ ((m _ _).mpr (.inl ⟨i,ix,iy⟩))
  have fix (i x) (ix : Graph s e i x) : Graph s f x x :=
    sf' _ ((m _ _).mpr (.inr ⟨rfl,i,ix⟩))
  refine ⟨f,af,⟨fun i x a => ⟨x,fix _ _ a,a⟩,fun i x a => ⟨x,fix _ _ a,a⟩⟩,
    t,A,B,rfl,rfl,?_,?_⟩
  · intro d hd
    obtain ⟨j,hj,print⟩ := wa _ hd
    obtain ⟨u,hu,print'⟩ := vb _ hj
    exact ⟨u,hu,print.toMove print' rel⟩
  · intro d hd
    obtain ⟨j,hj,print⟩ := va _ hd
    obtain ⟨u,hu,print'⟩ := wb _ hj
    exact ⟨u,hu,print'.toMove print rel⟩

end ZF.Record

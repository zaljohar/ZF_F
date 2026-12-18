import ZF.LiftConjugate

/-!
# Enlarging a stabilizer test

A prescribed finite set of fixed vertices can include vertices outside
the expanded region. Such vertices are disjoint and have no edge to the
inner region. They may be fixed while imitating any finite piece of an
automorphism that fixes the part inside the expansion.
-/
namespace ZF.Hom.Tail
open Stage Ray Codes Window
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {M : Type} {s : Str M} {N C K R H W T E U V F L D g p x y z w : M}

theorem augment (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (inv : Invariant s W T E U) (ag : Auto s W T E g) (sl : Small s W L) (sd : Small s U D)
    (fix : ∀ x, s.mem x L → Expanded s E U x → Graph s g x x) :
    ∃ k, Auto s W T E k ∧ Fixes s k L ∧ Agree s g k D := by
  have mixed (x y z) (hx : s.mem x L) (hy : s.mem y D) (yz : Graph s g y z) :
      (x = y ↔ x = z) ∧ (Graph s E x y ↔ Graph s E x z) := by
    by_cases r : Expanded s E U x
    · exact ag.1.2.2 _ _ _ _ (fix _ hx r) yz
    · have uy := sd.2 _ hy
      have uz := inv.2 _ _ _ ag uy yz
      exact ⟨iff_of_false (fun e => r (.inl (e.symm ▸ uy))) (fun e => r (.inl (e.symm ▸ uz))),
        iff_of_false (fun e => r (.inr ⟨y,uy,e⟩)) (fun e => r (.inr ⟨z,uz,e⟩))⟩
  obtain ⟨A,fa,ra⟩ := finiteRange (f:=g) h sd.1 (fun _ _ _ => ag.one)
  obtain ⟨B,hB⟩ := product h D A
  obtain ⟨p,e⟩ : ∃ p, ∀ z, s.mem z p ↔ s.mem z B ∧ s.mem z g := by separate_fo h
  obtain ⟨l,pl,el⟩ := diagonal h L
  obtain ⟨J,hJ⟩ := product h L L
  have fl := subsetFin h (productFin h sl.1 sl.1 hJ) (B:=l) (fun _ m => (hJ _).mpr (pl _ m))
  have fp := subsetFin h (productFin h sd.1 fa hB) (B:=p) (fun _ m => ((e _).mp m).1)
  obtain ⟨q,t⟩ := h.binUnion l p
  have split (x y) (m : Graph s q x y) : (s.mem x L ∧ x = y) ∨ (s.mem x D ∧ Graph s g x y) := by
    rcases (t _).mp m with a|a
    · exact .inl ((el _ _).mp a)
    · obtain ⟨i,j,hi,_,eq⟩ := (hB _).mp ((e _).mp a).1
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
      exact .inr ⟨hi,((e _).mp a).2⟩
  have iso : Isometry s W T E q := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rcases (t _).mp hz with a|a
      · obtain ⟨i,j,hi,hj,rfl⟩ := pl _ a
        exact ⟨_,_,sl.2 _ hi,sl.2 _ hj,rfl⟩
      · exact ag.1.1 _ ((e _).mp a).2
    · intro x y m
      rcases split _ _ m with ⟨hx,rfl⟩|⟨_,gxy⟩
      · obtain ⟨_,_,_,_,nx⟩ := (law.2.1.2.1 _).mp (sl.2 _ hx)
        exact ⟨_,_,_,_,_,_,_,nx,nx⟩
      · exact ag.1.2.1 _ _ gxy
    · intro x y a b m n
      rcases split _ _ m with ⟨hx,rfl⟩|⟨hx,gxy⟩ <;> rcases split _ _ n with ⟨ha,rfl⟩|⟨ha,gab⟩
      · exact ⟨Iff.rfl,Iff.rfl⟩
      · exact mixed _ _ _ hx ha gab
      · obtain ⟨eq,adj⟩ := mixed _ _ _ ha hx gxy
        have sym := law.2.2.2.1
        exact ⟨eq_comm.trans (eq.trans eq_comm),fun m => sym _ _ (adj.mp (sym _ _ m)),
          fun m => sym _ _ (adj.mpr (sym _ _ m))⟩
      · exact ag.1.2.2 _ _ _ _ gxy gab
  obtain ⟨k,qk,ak⟩ := extend_auto h hn law (joinFin h fl fp t) iso
  exact ⟨k,ak,fun _ hx => qk _ ((t _).mpr (.inl ((el _ _).mpr ⟨hx,rfl⟩))),
    fun _ _ hx xy => qk _ ((t _).mpr (.inr ((e _).mpr
      ⟨(hB _).mpr ⟨_,_,hx,ra _ _ hx xy,rfl⟩,xy⟩)))⟩

theorem Corr.controls (v : Corr s W T E U V F) (h : Models s) (hn : Omega s N)
    (law : LocalLaws s N C K H W T E)
    (iu : Invariant s W T E U) (iv : Invariant s W T E V) (sl : Small s W L) :
    ∃ D, Small s W D ∧ ∀ k, Auto s W T E k → Fixes s k D →
      ∀ J, Small s U J → ∃ g, Auto s W T E g ∧ Fixes s g L ∧ Back s F k g J := by
  obtain ⟨B,e⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x L ∧ Expanded s E U x := by separate_fo h
  obtain ⟨D,sd,p⟩ := v.pull h hn law iv
    (subsetFin h sl.1 (B:=B) (fun _ m => ((e _).mp m).1)) (fun _ m => ((e _).mp m).2)
  refine ⟨D,sd,?_⟩
  intro k ak fk J sj
  obtain ⟨g,ag,fg,b⟩ := p k ak fk J sj
  obtain ⟨m,am,fm,j⟩ := augment h hn law iu ag sl sj (fun _ hl ex => fg _ ((e _).mpr ⟨hl,ex⟩))
  refine ⟨m,am,fm,?_⟩
  intro x y hx xy
  obtain ⟨z,xz⟩ := ag.2.1 _ (iu.1 _ (sj.2 _ hx))
  obtain rfl := am.one xy (j _ _ hx xz)
  exact b _ _ hx xz

end ZF.Hom.Tail

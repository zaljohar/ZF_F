import ZF.HomMove

/-!
# Least finite supports for classes of motions

P is an internal set of automorphisms closed under composition. A finite
support of P is a finite set of vertices whose pointwise stabilizer lies
in P. The proof works uniformly over all such P, including stabilizers of
relations on other sets acted on by the graph automorphisms.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 8500000
set_option maxRecDepth 42000
variable {M : Type} (s : Str M)

def MultClosed (W T E P : M) :=
  ∀ g k p, Auto s W T E g → Auto s W T E k → Auto s W T E p →
    Comp s g k p → s.mem g P → s.mem k P → s.mem p P

def Supports (W T E P L : M) :=
  Small s W L ∧ ∀ g, Auto s W T E g → Fixes s g L → s.mem g P

def Least (W T E P L : M) :=
  Supports s W T E P L ∧ ∀ D, Supports s W T E P D → Sub s L D

def Expanded (E V x : M) := s.mem x V ∨ ∃ w, s.mem w V ∧ Graph s E x w

def Invariant (W T E V : M) :=
  Sub s V W ∧ ∀ g x y, Auto s W T E g → s.mem x V → Graph s g x y → s.mem y V

def Confined (W T E P V : M) :=
  ∀ g, Auto s W T E g →
    (∀ L, Small s V L → ∃ k, Auto s W T E k ∧ s.mem k P ∧ Agree s g k L) → s.mem g P

variable {s} {N C K H W T E L F D x y z u v g p k f P V : M}

theorem Supports.transfer (sup : Supports s W T E P L)
    (h : Models s) (t : Table s N C H W T) (mc : MultClosed s W T E P)
    (a : Auto s W T E g) (b : Auto s W T E k) (pk : s.mem k P)
    (agree : Agree s g k L) : s.mem g P := by
  obtain ⟨p,ap,fp,c⟩ := factor h t a b sup.1.2 agree
  exact mc p k g ap b a c (sup.2 p ap fp) pk

theorem moved_profile (h : Models s) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c)
    (e : Erase s L v F) (a : Auto s W T E g) (fix : Fixes s g F)
    (vy : Graph s g v y) (ne : ¬ y = v) :
    (¬s.mem y L) ∧ ∀ w, s.mem w L → (Graph s E v w ↔ Graph s E y w) := by
  refine ⟨fun ly => ne (a.inj (fix _ ((e _).mpr ⟨ly,ne⟩)) vy),?_⟩
  intro w lw
  by_cases eq : w = v
  · subst w
    exact iff_of_false (law.2.2.2.2.1 _) ((a.1.2.1 _ _ vy).symm.independent h law irr)
  · exact (a.1.2.2 _ _ _ _ vy (fix _ ((e _).mpr ⟨lw,eq⟩))).2

/-- Omission by a second support allows one vertex to be deleted. -/
theorem delete_second (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c) (mc : MultClosed s W T E P)
    (sl : Supports s W T E P L) (sd : Supports s W T E P D) (lv : s.mem v L)
    (dv : ¬s.mem v D) (e : Erase s L v F) : Supports s W T E P F := by
  have sf := sl.1.erase h e
  refine ⟨sf,?_⟩
  intro g ag fg
  obtain ⟨y,vy⟩ := ag.2.1 _ (sl.1.2 _ lv)
  by_cases eq : y = v
  · subst y
    apply sl.2 g ag
    intro w lw
    by_cases wv : w = v
    · subst w
      exact vy
    · exact fg w ((e _).mpr ⟨lw,wv⟩)
  obtain ⟨B,j⟩ := h.binUnion F D
  have bv : ¬s.mem v B := fun z => ((j _).mp z).elim
    (fun fv => ((e _).mp fv).2 rfl) dv
  obtain ⟨k,u,ak,fk,vu,neq⟩ := fresh_move h hn law (sf.join h sd.1 j) (sl.1.2 _ lv) bv
  have fix : Fixes s k F := fun w fw => fk _ ((j _).mpr (.inl fw))
  have pk := sd.2 k ak (fun w dw => fk _ ((j _).mpr (.inr dw)))
  obtain ⟨ly,py⟩ := moved_profile h law irr e ag fg vy eq
  obtain ⟨lu,pu⟩ := moved_profile h law irr e ak fix vu neq
  obtain ⟨m,am,fm,uy⟩ := move h hn law sl.1 lu ly
    ((ak.1.2.1 _ _ vu).symm.trans (ag.1.2.1 _ _ vy) law.2.1)
    (fun w lw => (pu w lw).symm.trans (py w lw))
  obtain ⟨p,ap,c⟩ := compose h law.2.1 ak am
  apply sl.transfer h law.2.1 mc ag ap (mc k m p ak am ap c pk (sl.2 m am fm))
  intro w z lw wz
  by_cases wv : w = v
  · subst w
    obtain rfl := ag.one wz vy
    exact c _ _ _ vu uy
  · have fw := (e _).mpr ⟨lw,wv⟩
    obtain rfl := ag.one (fg _ fw) wz
    exact c _ _ _ (fix _ fw) (fm _ lw)

/-- Internally finite induction on the vertices inspected so far. We only
retain the inspected vertices belonging to every support. -/
theorem least (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c) (mc : MultClosed s W T E P)
    (sl : Supports s W T E P L) : ∃ F, Least s W T E P F := by
  obtain ⟨B,hB⟩ := h.power L
  obtain ⟨A,hA⟩ : ∃ A, ∀ u, s.mem u A ↔ s.mem u B ∧ ∃ F, Supports s W T E P F ∧
      Sub s F L ∧ ∀ w, s.mem w F → s.mem w u →
        ∀ D, Supports s W T E P D → s.mem w D := by separate_fo h
  have base : s.mem s.zero A := (hA _).mpr
    ⟨(hB _).mpr (fun _ z => (h.empty _ z).elim),L,sl,fun _ => id,
      fun _ _ z => (h.empty _ z).elim⟩
  have step : ClosedUnder s L A := by
    intro u v b au lv add
    obtain ⟨bu,F,sf,fl,ih⟩ := (hA _).mp au
    refine (hA _).mpr ⟨(hB _).mpr (sub_add ((hB _).mp bu) lv add),?_⟩
    by_cases del : s.mem v F ∧ ∃ D, Supports s W T E P D ∧ ¬s.mem v D
    · obtain ⟨fv,D,sd,dv⟩ := del
      obtain ⟨G,eg⟩ : ∃ G, Erase s F v G := by unfold Erase; separate_fo h
      refine ⟨G,delete_second h hn law irr mc sf sd fv dv eg,
        fun w gw => fl _ ((eg _).mp gw).1,?_⟩
      intro w gw bw
      obtain ⟨fw,ne⟩ := (eg _).mp gw
      exact ih w fw (((add _).mp bw).resolve_right ne)
    · refine ⟨F,sf,fl,?_⟩
      intro w fw bw D sd
      rcases (add _).mp bw with uw|rfl
      · exact ih w fw uw D sd
      · exact Classical.byContradiction (fun n => del ⟨fw,D,sd,n⟩)
  obtain ⟨_,F,sf,fl,all⟩ := (hA _).mp (sl.1.1 A base step)
  exact ⟨F,sf,fun D sd w fw => all w fw (fl _ fw) D sd⟩

theorem intersection (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (irr : ∀ c, s.mem c C → ¬ Graph s K c c) (mc : MultClosed s W T E P)
    (sl : Supports s W T E P L) (sd : Supports s W T E P D) :
    ∃ F, (∀ w, s.mem w F ↔ s.mem w L ∧ s.mem w D) ∧ Supports s W T E P F := by
  obtain ⟨F,e⟩ : ∃ F, ∀ w, s.mem w F ↔ s.mem w L ∧ s.mem w D := by separate_fo h
  obtain ⟨S,ss,m⟩ := least h hn law irr mc sl
  have fl : Sub s F L := fun _ fw => ((e _).mp fw).1
  exact ⟨F,e,⟨subsetFin h sl.1.1 fl,fun _ fw => sl.1.2 _ (fl _ fw)⟩,
    fun g ag fg => ss.2 g ag (fun w sw => fg _ ((e _).mpr ⟨m _ sl _ sw,m _ sd _ sw⟩))⟩

/-- Correct the motion at v by precomposing with a motion taking v to
its preimage. This fixes the chosen finite test set in V. -/
theorem delete_outside (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (sl : Supports s W T E P L) (inv : Invariant s W T E V)
    (conf : Confined s W T E P V) (lv : s.mem v L)
    (far : ¬Expanded s E V v) (e : Erase s L v F) : Supports s W T E P F := by
  have sf := sl.1.erase h e
  have out : ¬s.mem v V := fun z => far (.inl z)
  have remote (w) (hw : s.mem w V) : ¬Graph s E v w := fun q => far (.inr ⟨w,hw,q⟩)
  refine ⟨sf,?_⟩
  intro g ag fg
  obtain ⟨u,uv⟩ := ag.2.2 v (sl.1.2 _ lv)
  apply conf g ag
  intro D sd
  have small : Small s W D := ⟨sd.1,fun _ dw => inv.1 _ (sd.2 _ dw)⟩
  obtain ⟨B,j⟩ := h.binUnion F D
  have bv : ¬s.mem v B := fun z => ((j _).mp z).elim
    (fun fv => ((e _).mp fv).2 rfl) (fun dv => out (sd.2 _ dv))
  have bu : ¬s.mem u B := fun z => ((j _).mp z).elim
    (fun fu => ((e _).mp fu).2 (ag.one (fg _ fu) uv))
    (fun du => out (inv.2 g u v ag (sd.2 _ du) uv))
  have pat (w) (bw : s.mem w B) : Graph s E v w ↔ Graph s E u w := by
    rcases (j _).mp bw with fw|dw
    · exact (ag.1.2.2 _ _ _ _ uv (fg _ fw)).2.symm
    · obtain ⟨z,wz⟩ := ag.2.1 _ (small.2 _ dw)
      have vz := inv.2 g w z ag (sd.2 _ dw) wz
      exact iff_of_false (remote _ (sd.2 _ dw))
        (fun q => remote _ vz ((ag.1.2.2 _ _ _ _ uv wz).2.mp q))
  obtain ⟨k,ak,fk,vu⟩ := move h hn law (sf.join h small j) bv bu (ag.1.2.1 _ _ uv).symm pat
  obtain ⟨p,ap,c⟩ := compose h law.2.1 ak ag
  refine ⟨p,ap,sl.2 _ ap ?_,fun w z dw wz => c _ _ _ (fk _ ((j _).mpr (.inr dw))) wz⟩
  intro w lw
  by_cases eq : w = v
  · subst w
    exact c _ _ _ vu uv
  · have fw := (e _).mpr ⟨lw,eq⟩
    exact c _ _ _ (fk _ ((j _).mpr (.inl fw))) (fg _ fw)

theorem least_local (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (sl : Least s W T E P L) (inv : Invariant s W T E V)
    (conf : Confined s W T E P V) : ∀ v, s.mem v L → Expanded s E V v := by
  intro v lv
  apply Classical.byContradiction
  intro far
  obtain ⟨F,e⟩ : ∃ F, Erase s L v F := by unfold Erase; separate_fo h
  have fv := sl.2 _ (delete_outside h hn law sl.1 inv conf lv far e) v lv
  exact ((e _).mp fv).2 rfl

end ZF.Hom

import ZF.CodeSep
import ZF.ShiftPowers
import ZF.TheoryClosure

/-!
# The set of all assignments in an arbitrary model of first-order ZC

An assignment is represented by its graph on the internal number codes.
The bound on graphs is obtained from a bound on the interpreted pairing operation. Each
specific graph below is separated by a formula checked by the Lean kernel.
No external function space or assumption of standard natural numbers is used.
-/
namespace ZF.Code
variable {M : Type} {s : Str M} {b u a r t l v H E F L T : M}

def IsAssignment (s : Str M) (b u v : M) : Prop :=
  (∀ p, s.mem p v → ∃ i x, (store s b).num i ∧ s.mem x u ∧ p = c s i x) ∧
  (∀ i, (store s b).num i → ∃ x, s.mem (c s i x) v) ∧
  (∀ i x y, (store s b).num i → s.mem (c s i x) v → s.mem (c s i y) v → x = y)

def FullAssignments (s : Str M) (b u a : M) : Prop :=
  ∀ v, s.mem v a ↔ IsAssignment s b u v

theorem IsAssignment.typed (h : CodeModels s) (hv : IsAssignment s b u v) {i x : M}
    (hx : s.mem (c s i x) v) : (store s b).num i ∧ s.mem x u := by
  obtain ⟨j,y,hj,hy,eq⟩ := hv.1 _ hx
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨hj,hy⟩

theorem assignmentBound (h : CodeModels s) (sy : Syntax s (store s b) H) (u : M) :
    ∃ C, ∀ i x, (store s b).num i → s.mem x u → s.mem (c s i x) C := by
  obtain ⟨C,hC⟩ := h.pairBox H u
  exact ⟨C,fun i x hi hx => hC i x (sy.2.2.2.2.1 _ hi) hx⟩

theorem fullAssignments (h : CodeModels s) (sy : Syntax s (store s b) H) (u : M) :
    ∃ a, FullAssignments s b u a := by
  obtain ⟨C,hC⟩ := assignmentBound h sy u
  obtain ⟨P,hP⟩ := h.power C
  obtain ⟨a,ha⟩ : ∃ a, ∀ v, s.mem v a ↔ s.mem v P ∧ IsAssignment s b u v := by
    code_sep h
  refine ⟨a,fun v => (ha _).trans ⟨And.right,fun hv => ⟨(hP _).mpr ?_,hv⟩⟩⟩
  intro p hp
  obtain ⟨i,x,hi,hx,rfl⟩ := hv.1 p hp
  exact hC i x hi hx

/-- Realize a particular total functional relation by its graph.
The definability premise is essential and discharged separately at each call. -/
theorem FullAssignments.graph (full : FullAssignments s b u a) (h : CodeModels s)
    (sy : Syntax s (store s b) H) (P : M → M → Prop)
    (definable : ∀ C, ∃ w, ∀ p, s.mem p w ↔ s.mem p C ∧
      ∃ i x, (store s b).num i ∧ s.mem x u ∧ p = c s i x ∧ P i x)
    (total : ∀ i, (store s b).num i → ∃ x, s.mem x u ∧ P i x)
    (unique : ∀ i x y, (store s b).num i → s.mem x u → s.mem y u → P i x → P i y → x = y) :
    ∃ w, s.mem w a ∧ ∀ i x, s.mem (c s i x) w ↔ (store s b).num i ∧ s.mem x u ∧ P i x := by
  obtain ⟨C,hC⟩ := assignmentBound h sy u
  obtain ⟨w,hw⟩ := definable C
  have pair (i x) : s.mem (c s i x) w ↔ (store s b).num i ∧ s.mem x u ∧ P i x := by
    refine (hw _).trans ⟨?_,?_⟩
    · rintro ⟨_,j,y,hj,hy,e,hp⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact ⟨hj,hy,hp⟩
    · rintro ⟨hi,hx,hp⟩
      exact ⟨hC i x hi hx,i,x,hi,hx,rfl,hp⟩
  refine ⟨w,(full _).mpr ⟨?_,?_,?_⟩,pair⟩
  · intro p hp
    obtain ⟨_,i,x,hi,hx,e,_⟩ := (hw _).mp hp
    exact ⟨i,x,hi,hx,e⟩
  · intro i hi
    obtain ⟨x,hx,hp⟩ := total i hi
    exact ⟨x,(pair i x).mpr ⟨hi,hx,hp⟩⟩
  · intro i x y hi hx hy
    obtain ⟨_,hx',px⟩ := (pair _ _).mp hx
    obtain ⟨_,hy',py⟩ := (pair _ _).mp hy
    exact unique i x y hi hx' hy' px py

theorem FullAssignments.constVal (full : FullAssignments s b u a) (h : CodeModels s)
    (sy : Syntax s (store s b) H) {x : M} (hx : s.mem x u) :
    ∃ w, s.mem w a ∧ ∀ i, (store s b).num i → s.mem (c s i x) w := by
  obtain ⟨w,hw,vals⟩ := full.graph h sy (fun _ y => y = x)
    (by intro C; code_sep h) (fun _ _ => ⟨x,hx,rfl⟩)
    (fun _ _ _ _ _ _ ex ey => ex.trans ey.symm)
  exact ⟨w,hw,fun i hi => (vals _ _).mpr ⟨hi,hx,rfl⟩⟩

/-- A new binder receives the specified value. All old values move up one index. -/
theorem FullAssignments.pushVal (full : FullAssignments s b u a) (h : CodeModels s)
    (sy : Syntax s (store s b) H) {x : M} (hv : s.mem v a) (hx : s.mem x u) :
    ∃ w, Push s (store s b) (tables s u r a t l) v x w := by
  have val := (full v).mp hv
  let P := fun i y => (i = o s ∧ y = x) ∨
    ∃ j, (store s b).num j ∧ i = su s j ∧ s.mem (c s j y) v
  have total : ∀ i, (store s b).num i → ∃ y, s.mem y u ∧ P i y := by
    obtain ⟨_,_,_,_,_,_,_,_,casesN,_⟩ := sy
    intro i hi
    rcases casesN _ hi with rfl|⟨j,hj,rfl⟩
    · exact ⟨x,hx,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨y,hy⟩ := val.2.1 j hj
      exact ⟨y,(val.typed h hy).2,.inr ⟨j,hj,rfl,hy⟩⟩
  have uniq : ∀ i y z, (store s b).num i → s.mem y u → s.mem z u → P i y → P i z → y = z := by
    rintro i y z _ _ _ (⟨ei,ey⟩|⟨j,hj,ei,ey⟩) (⟨ei',ez⟩|⟨k,_,ei',ez⟩)
    · exact ey.trans ez.symm
    · exact (h.pair_ne_zero _ _ (ei'.symm.trans ei)).elim
    · exact (h.pair_ne_zero _ _ (ei.symm.trans ei')).elim
    · have eq := (h.pair_inj.mp (ei.symm.trans ei')).1
      subst k
      exact val.2.2 _ _ _ hj ey ez
  obtain ⟨w,hw,vals⟩ := full.graph h sy P (by intro C; code_sep h) total uniq
  refine ⟨w,hw,(vals _ _).mpr ⟨Shift.nz sy,hx,.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro i y hi
  constructor
  · intro hy
    rcases ((vals _ _).mp hy).2.2 with ⟨eq,_⟩|⟨j,_,eq,e⟩
    · exact (h.pair_ne_zero _ _ eq).elim
    · have eij := (h.pair_inj.mp eq).1
      subst j
      exact e
  · intro hy
    exact (vals _ _).mpr ⟨Shift.ns sy hi,(val.typed h hy).2,.inr ⟨i,hi,rfl,hy⟩⟩

theorem FullAssignments.pullVal (full : FullAssignments s b u a) (h : CodeModels s)
    (sy : Syntax s (store s b) H) {m : M} (hm : (store s b).env m) (hv : s.mem v a) :
    ∃ w, Pull (store s b) (tables s u r a t l) m v w := by
  have val := (full v).mp hv
  let P := fun i y => ∃ j, (store s b).ap m i j ∧ s.mem (c s j y) v
  have total : ∀ i, (store s b).num i → ∃ y, s.mem y u ∧ P i y := by
    intro i hi
    obtain ⟨j,hj⟩ := Shift.ap_total sy hm hi
    obtain ⟨y,hy⟩ := val.2.1 j (Shift.app sy hj).2.2
    exact ⟨y,(val.typed h hy).2,j,hj,hy⟩
  have uniq : ∀ i y z, (store s b).num i → s.mem y u → s.mem z u → P i y → P i z → y = z := by
    rintro i y z _ _ _ ⟨j,hj,hy⟩ ⟨k,hk,hz⟩
    obtain rfl := Shift.ap_unique sy hj hk
    exact val.2.2 _ _ _ (Shift.app sy hj).2.2 hy hz
  obtain ⟨w,hw,vals⟩ := full.graph h sy P (by intro C; code_sep h) total uniq
  refine ⟨w,hw,?_⟩
  intro i j x hij
  constructor
  · intro hx
    obtain ⟨k,hk,hy⟩ := ((vals _ _).mp hx).2.2
    obtain rfl := Shift.ap_unique sy hij hk
    exact hy
  · intro hx
    exact (vals _ _).mpr ⟨(Shift.app sy hij).2.1,(val.typed h hx).2,j,hij,hx⟩

theorem FullAssignments.updateVal (full : FullAssignments s b u a) (h : CodeModels s)
    (sy : Syntax s (store s b) H) {i x : M} (hi : (store s b).num i)
    (hv : s.mem v a) (hx : s.mem x u) :
    ∃ w, Upd (store s b) (tables s u r a t l) v i x w := by
  have val := (full v).mp hv
  let P := fun j y => (j = i ∧ y = x) ∨ (j ≠ i ∧ s.mem (c s j y) v)
  have total : ∀ j, (store s b).num j → ∃ y, s.mem y u ∧ P j y := by
    intro j hj
    by_cases e : j = i
    · exact ⟨x,hx,.inl ⟨e,rfl⟩⟩
    · obtain ⟨y,hy⟩ := val.2.1 j hj
      exact ⟨y,(val.typed h hy).2,.inr ⟨e,hy⟩⟩
  have uniq : ∀ j y z, (store s b).num j → s.mem y u → s.mem z u → P j y → P j z → y = z := by
    rintro j y z hj _ _ (⟨ei,ey⟩|⟨ei,ey⟩) (⟨ei',ez⟩|⟨ei',ez⟩)
    · exact ey.trans ez.symm
    · exact (ei' ei).elim
    · exact (ei ei').elim
    · exact val.2.2 _ _ _ hj ey ez
  obtain ⟨w,hw,vals⟩ := full.graph h sy P (by intro C; code_sep h) total uniq
  refine ⟨w,hw,(vals _ _).mpr ⟨hi,hx,.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro j y hj hne
  refine ⟨fun hy => ?_,fun hy => (vals _ _).mpr ⟨hj,(val.typed h hy).2,.inr ⟨hne,hy⟩⟩⟩
  exact (((vals _ _).mp hy).2.2.resolve_left (fun e => hne e.1)).2

theorem full_assign (h : CodeModels s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (nonempty : ∃ x, s.mem x u) :
    Assignments s (store s b) (tables s u r a t l) := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨v,hv,_⟩ := full.constVal h sy hx
  refine ⟨⟨v,hv⟩,fun v i hv hi => ((full v).mp hv).2.1 _ hi,
    fun v i x hv _ hx => (((full v).mp hv).typed h hx).2,
    fun v i x y hv hi => ((full v).mp hv).2.2 i x y hi,?_,
    fun _ _ hv hx => full.pushVal h sy hv hx,
    fun _ _ hm hv => full.pullVal h sy hm hv⟩
  intro w u' hw hu eq
  apply h.ext
  intro p
  constructor
  · intro hp
    obtain ⟨i,y,hi,_,rfl⟩ := ((full w).mp hw).1 _ hp
    exact (eq i y hi).mp hp
  · intro hp
    obtain ⟨i,y,hi,_,rfl⟩ := ((full u').mp hu).1 _ hp
    exact (eq i y hi).mpr hp

/-- Lifting a valuation to the interpretation of a type assignment is an
ordinary Separation instance, once the indexed powers act bijectively. -/
theorem full_lift_bij (h : CodeModels s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a)
    (bij : ∀ k, (store s b).num k → Shift.Bij (tables s u r a t l) (Shift.read s E F L T) k) :
    Shift.Liftable (store s b) (tables s u r a t l) (Shift.read s E F L T) := by
  intro m v hm hv
  have val := (full v).mp hv
  let P := fun i y => ∃ k x, (store s b).ap m i k ∧ s.mem (c s i x) v ∧
    (Shift.read s E F L T).pow k x y
  have total : ∀ i, (store s b).num i → ∃ y, s.mem y u ∧ P i y := by
    intro i hi
    obtain ⟨k,hk⟩ := Shift.ap_total sy hm hi
    obtain ⟨x,hx⟩ := val.2.1 i hi
    obtain ⟨y,hy,hp⟩ := (bij k (Shift.app sy hk).2.2).1 x (val.typed h hx).2
    exact ⟨y,hy,k,x,hk,hx,hp⟩
  have uniq : ∀ i y z, (store s b).num i → s.mem y u → s.mem z u → P i y → P i z → y = z := by
    rintro i y z hi hy hz ⟨k,x,hk,hx,hp⟩ ⟨k',x',hk',hx',hp'⟩
    obtain rfl := Shift.ap_unique sy hk hk'
    obtain rfl := val.2.2 i x x' hi hx hx'
    exact (bij k (Shift.app sy hk).2.2).2.2.1 x y z (val.typed h hx).2 hy hz hp hp'
  obtain ⟨w,hw,vals⟩ := full.graph h sy P (by intro C; code_sep h) total uniq
  exact ⟨w,hw,fun i k x y hk hx hy hp =>
    (vals _ _).mpr ⟨(Shift.app sy hk).2.1,hy,k,x,hk,hx,hp⟩⟩

theorem full_liftable (h : CodeModels s) (sy : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (ni : Shift.NumInd s (store s b))
    (pow : Shift.Powers s (store s b) (tables s u r a t l) (Shift.read s E F L T))
    (links : Shift.Links s (store s b) (tables s u r a t l) (Shift.read s E F L T)) :
    Shift.Liftable (store s b) (tables s u r a t l) (Shift.read s E F L T) :=
  full_lift_bij h sy full (fun k hk => (Shift.powers_all h sy ni pow links k hk).1)

end ZF.Code

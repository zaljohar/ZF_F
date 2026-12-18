import ZF.NormAvailable
import ZF.LiftWorldGrow

/-!
# A single extension of a world

For a pair p={t,d} the head of the extended assignment is read by overlap
with {d}. The old projections are read from t using overlap with {t}
followed by a lifted projection. Removing edges between two singletons
before lifting rules out d as the wrong intermediate value.
-/
namespace ZF.Code.Norm
open Stage Inc Shift Lift
variable {M : Type} (s : Str M) (b u r a : M)
local notation "D" => (store s b)
local notation "J" => (tables s u r a (o s) (o s))

def Pushed (E L p m : M) :=
  ∃ t v x d, Label s u a L t v ∧ Maps s u E x d ∧
    Pair s u r t d p ∧ Push s D J v x m

variable {s b u r a} {H E L F N P Q : M}

theorem World.extend (hs : Syntax s D H) (full : FullAssignments s b u a)
    (w : Basis s u r) (world : World s b u r a E L)
    (en : Encoding s u r F) (sf : Sorted s u r F)
    (lifted : ∀ x q, s.mem q u → (Maps s u F x q ↔ ∃ d, Maps s u E x d ∧ Single s u r d q))
    (lab : ∀ p m, s.mem p u → s.mem m a → (Graph s N p m ↔ Pushed s b u r a E L p m)) :
    World s b u r a F N := by
  have ns {t v x d p} (old : Label s u a L t v) (xd : Maps s u E x d)
      (pairing : Pair s u r t d p) : ¬ IsSingle s u r p :=
    not_single_pair old.1 xd.2.1 (different (world.2.2.1 _ _ old) (world.2.1 _ _ xd)) pairing
  refine ⟨en,sf,?_,?_⟩
  · intro p m lm
    obtain ⟨t,v,x,d,old,xd,pm,_⟩ := (lab _ _ lm.1 lm.2.1).mp lm.2.2
    exact ns old xd pm
  intro i ni
  obtain ⟨_,_,_,_,_,_,_,_,casesN,_⟩ := (show Syntax s D H from hs)
  rcases casesN _ ni with rfl|⟨j,nj,rfl⟩
  · obtain ⟨R,hR,test⟩ := overlap w
    refine ⟨R,hR,?_⟩
    intro p m y q lm yq
    obtain ⟨t,v,x,d,old,xd,pm,push⟩ := (lab _ _ lm.1 lm.2.1).mp lm.2.2
    obtain ⟨e,ye,eq⟩ := (lifted _ _ yq.2.1).mp yq
    apply (test _ _ lm.1 yq.2.1).trans
    constructor
    · intro ov
      rcases (pm _ ye.2.1).mp ((overlap_left ye.2.1 eq).mp (overlap_flip ov)) with et|ed
      · exact (different (world.2.2.1 _ _ old) (world.2.1 _ _ ye) et.symm).elim
      · have xy := (world.1.2.1 _ _ _ _ xd ye).mpr ed.symm
        exact xy ▸ push.2.1
    · intro y0
      have xy := ((full _).mp lm.2.1).2.2 _ _ _ ni push.2.1 y0
      have ed := (world.1.2.1 _ _ _ _ ye xd).mp xy.symm
      exact overlap_flip ((overlap_left ye.2.1 eq).mpr ((pm _ ye.2.1).mpr (.inr ed)))
  · obtain ⟨I,hI,pi⟩ := world.2.2.2 j nj
    have guard := incident w (compl w (singles w))
    have guardI := bmeet w (edge_binary hI) guard
    obtain ⟨R,hR,test⟩ := prod w (overlap w) (liftBinary w guardI)
    refine ⟨R,hR,?_⟩
    intro p m y q lm yq
    obtain ⟨t,v,x,d,old,xd,pm,push⟩ := (lab _ _ lm.1 lm.2.1).mp lm.2.2
    obtain ⟨e,ye,eq⟩ := (lifted _ _ yq.2.1).mp yq
    apply (test _ _ lm.1 yq.2.1).trans
    apply Iff.trans _ (push.2.2 _ _ nj).symm
    apply Iff.trans _ (pi _ _ _ _ old ye)
    constructor
    · rintro ⟨k,hk,⟨ov,g,h,hg,hh,gk,hq,gh,n⟩|⟨_,g,h,_,hh,_,hp,_⟩⟩
      · obtain rfl := singleInj hh hq eq
        rcases (pm _ hg).mp ((overlap_left hg gk).mp (overlap_flip ov)) with gt|gd
        · exact gt ▸ gh
        · have nd := n.resolve_right (fun no => no (world.2.1 _ _ ye))
          exact (nd (gd.symm ▸ world.2.1 _ _ xd)).elim
      · exact (ns old xd pm ⟨h,hh,hp⟩).elim
    · intro te
      obtain ⟨k,hk,tk⟩ := single w old.1
      have ov := overlap_flip ((overlap_left old.1 tk).mpr ((pm _ old.1).mpr (.inl rfl)))
      exact ⟨k,hk,.inl ⟨ov,t,e,old.1,ye.2.1,tk,eq,te,.inl (world.2.2.1 _ _ old)⟩⟩

theorem Available.project (z : CodeModels s) (hs : Syntax s D H) (w : Basis s u r)
    (full : FullAssignments s b u a) (h : Available s b u r a P)
    (project : ∀ v, s.mem v a → (s.mem v Q ↔
      ∃ x m, s.mem x u ∧ Push s D J v x m ∧ s.mem m P)) : Available s b u r a Q := by
  intro E L world
  obtain ⟨F,en,sf,lifted⟩ := world.1.grow z w
  obtain ⟨N,lab⟩ := codeTwo z u a (Pushed s b u r a E L) (by intro B; code_sep z)
  have wn := World.extend hs full w world en sf lifted lab
  obtain ⟨A,hA,test⟩ := h F N wn
  obtain ⟨B,hB,read⟩ := domain w (bmeet w (edge_binary hA) (incident w world.1.2.2.1))
  refine ⟨B,hB,?_⟩
  intro t v tv
  apply (read _ tv.1).trans
  apply Iff.trans _ (project _ tv.2.1).symm
  constructor
  · rintro ⟨d,hd,⟨p,hp,pa,td⟩,im⟩
    have nt : ¬ Image s u E t := by
      rintro ⟨x,hx⟩
      exact world.2.2.1 _ _ tv (world.2.1 _ _ hx)
    obtain ⟨x,xd⟩ := im.resolve_left nt
    obtain ⟨m,push⟩ := full.pushVal (r:=r) (t:=o s) (l:=o s) z hs tv.2.1 xd.1
    have nl : Label s u a N p m :=
      ⟨hp,push.1,(lab _ _ hp push.1).mpr ⟨t,v,x,d,tv,xd,td,push⟩⟩
    exact ⟨x,m,xd.1,push,(test _ _ nl).mp pa⟩
  · rintro ⟨x,m,hx,push,pm⟩
    obtain ⟨d,xd⟩ := world.1.1 _ hx
    obtain ⟨p,hp,td⟩ := pair w tv.1 xd.2.1
    have nl : Label s u a N p m :=
      ⟨hp,push.1,(lab _ _ hp push.1).mpr ⟨t,v,x,d,tv,xd,td,push⟩⟩
    exact ⟨d,xd.2.1,⟨p,hp,(test _ _ nl).mpr pm,td⟩,.inr ⟨x,xd⟩⟩

end ZF.Code.Norm

import ZF.MatchRelations
import ZF.HomAction
namespace ZF.Factor
open Stage Hom Window Ray
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000
variable {M : Type} (s : Str M)

def Invariant2 (X A g : M) (f : M → M → Prop) :=
  ∀ x y u v, s.mem x X → s.mem u X → Acts s A g x y → Acts s A g u v →
    (f x u ↔ f y v)

variable {s} {W C E X Y A B L T H D F R Q g x y z u v w m n p q N J K : M}

theorem moveRead (a : Perm s X A g) (b : Perm s Y B g)
    (r : Respects s X A Y B g) (sQ : Invariant2 s Y B g (Test s Y L Q)) :
    Invariant2 s X A g (Read s X Y L Q) := by
  intro x y u v hx hu m n
  apply b.ex
  exact fun _ _ hp t => and_congr (sQ _ _ _ _ hp hp t t) (a.cut r hx hu hp m n t)

theorem moveComp (a : Perm s X A g) (b : Perm s Y B g) (r : Respects s X A Y B g)
    (sQ : Invariant2 s Y B g (Test s Y L Q)) (sR : Invariant2 s Y B g (Test s Y L R))
    (hp : s.mem p Y) (t : Acts s B g p q) :
    Composition s X Y L Q R p ↔ Composition s X Y L Q R q := by
  unfold Composition
  simp only [exists_and_left]
  apply a.ex
  intro x y hx m
  apply a.ex
  intro i j hi n
  apply a.ex
  intro u v hu l
  exact and_congr (a.cut r hx hu hp m l t) (and_congr
    (moveRead a b r sQ _ _ _ _ hx hi m n) (moveRead a b r sR _ _ _ _ hi hu n l))

theorem moveRel (a : Perm s X A g) (r : Respects s X A Y B g)
    (sR : Invariant2 s X A g (Test s X Y R)) (hp : s.mem p Y) (t : Acts s B g p q) :
    Relation s X Y R p ↔ Relation s X Y R q := by
  unfold Relation
  simp only [exists_and_left]
  apply a.ex
  intro x y hx m
  apply a.ex
  intro u v hu l
  exact and_congr (a.cut r hx hu hp m l t) (sR _ _ _ _ hx hu m l)

theorem supported (h : Models s) (table : Table s N J K W C)
    (nonempty : ∃ x, s.mem x X) (a : Action s W C E X A) (b : Action s W C E Y B)
    (ca : Covered s W C E X A W) (cb : Covered s W C E Y B W)
    (nat : ∀ g, Auto s W C E g → Respects s X A Y B g)
    (ys : Sets s W C E X A Y) (ls : Graphs s W C E X A Y L) (ts : Graphs s W C E Y B L T) :
    Closed s X Y L T := by
  have pa := fun g (ag : Auto s W C E g) => perm h table a ag
  have pb := fun g (ag : Auto s W C E g) => perm h table b ag
  have pi := ys.pairs h pa ca
  have pj := ls.pairs h pa cb nat
  refine ⟨ys.full h pa,ls.full h pi pa,ls.empty h,ts.empty h,nonempty,
    fun _ m => ((ys _).mp m).1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v hu hv
    obtain ⟨D,sd,du⟩ := ((ys _).mp hu).2
    obtain ⟨F,sf,fv⟩ := ((ys _).mp hv).2
    obtain ⟨H,sh,j⟩ := join h sd sf
    refine ys.trace (by separate_fo h) sh ?_ pa
    intro g ag fg x y hx xy
    exact or_congr (not_congr (du _ ag (j _ fg).1 _ _ hx xy))
      (not_congr (fv _ ag (j _ fg).2 _ _ hx xy))
  · intro u hu
    obtain ⟨D,sd,du⟩ := ca _ hu
    refine ys.trace (by separate_fo h) sd ?_ pa
    exact fun _ ag fg _ _ hx xy => (pa _ ag).2.2.2 _ _ _ _ hx hu xy (du _ ag fg)
  · intro R hr
    obtain ⟨D,sd,dr⟩ := ((ls _).mp hr).2
    refine ys.trace (by separate_fo h) sd ?_ pa
    exact fun _ ag fg _ _ hx xy => dr _ ag fg _ _ _ _ hx hx xy xy
  · intro Q hq
    obtain ⟨D,sd,dq⟩ := ((ts _).mp hq).2
    refine ys.trace (by separate_fo h) sd ?_ pa
    intro g ag fg x y hx xy
    apply (pb _ ag).ex
    exact fun _ _ hu uv => and_congr (dq _ ag fg _ _ _ _ hu hu uv uv) (nat _ ag _ _ _ _ hx hu xy uv)
  · intro u hu
    obtain ⟨D,sd,du⟩ := ((ys _).mp hu).2
    exact ls.loop pi (by separate_fo h) sd du pa
  · intro Q R hq hr
    obtain ⟨D,sd,dq⟩ := ((ts _).mp hq).2
    obtain ⟨F,sf,fr⟩ := ((ts _).mp hr).2
    obtain ⟨H,sh,j⟩ := join h sd sf
    refine ts.loop pj (by separate_fo h) sh ?_ pb
    exact fun _ ag fg _ _ hp t => moveComp (pa _ ag) (pb _ ag) (nat _ ag)
      (dq _ ag (j _ fg).1) (fr _ ag (j _ fg).2) hp t
  · intro R hr
    obtain ⟨D,sd,dr⟩ := ((ls _).mp hr).2
    refine ts.loop pj (by separate_fo h) sd ?_ pb
    exact fun _ ag fg _ _ hp t => moveRel (pa _ ag) (nat _ ag) (dr _ ag fg) hp t
  · change Realizes s Y L T (fun u v => ∃ x, s.mem x X ∧ s.mem x u ∧ s.mem x v)
    refine ts.realize pj ?_ (by separate_fo h) (smallZero h W) ?_ pb
    · intro u v _ _
      exact exists_congr fun _ => and_congr_right fun _ => and_comm
    · intro g ag _ u v p q hu hp uv pq
      apply (pa _ ag).ex
      exact fun _ _ hx xy => and_congr (nat _ ag _ _ _ _ hx hu xy uv) (nat _ ag _ _ _ _ hx hp xy pq)

end ZF.Factor

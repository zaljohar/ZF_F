import ZF.ProdLos

namespace ZF.Prod
open Stage Codes Ultra Inc
variable {M : Type} {s : Str M} {N U A B D E S P V X Y Z R : M}
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000

/-- A sequence of positions whose remaining lengths eventually exceed
every internal natural number, in the sense of the internal ultrafilter. -/
def Run (s : Str M) (N U V F : M) :=
  (∀ i, s.mem i N → ∃ k b, rd s F i = s.pair k b ∧ Graph s (rd s V i) k b) ∧
  ∀ j, s.mem j N → Large s U (fun i => s.mem j (fst s (rd s F i)))

def RunFO (s : Str M) (N U V F : M) :=
  (∀ i, s.mem i N → ∃ z v k b, Value s 0 F i z ∧ Value s 0 V i v ∧
    z = s.pair k b ∧ Graph s v k b) ∧
  ∀ j, s.mem j N → Large s U (fun i => ∃ z k, Value s 0 F i z ∧
    Value s 1 z s.zero k ∧ s.mem j k)

variable {F G : M}

theorem run_iff (u : IsUltra s N U) : RunFO s N U V F ↔ Run s N U V F := by
  unfold RunFO Run
  simp only [value_iff]
  apply and_congr
  · apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    exact ⟨fun ⟨z,v,k,b,a,c,d,e⟩ => ⟨k,b,a.symm.trans d,by subst v; exact e⟩,
      fun ⟨k,b,d,e⟩ => ⟨_,_,k,b,rfl,rfl,d,e⟩⟩
  · apply forall_congr'
    intro j
    apply imp_congr_right
    intro _
    apply large_iff u
    intro i _
    exact ⟨fun ⟨z,k,a,b,c⟩ => by subst k; subst z; exact c, fun c => ⟨_,_,rfl,rfl,c⟩⟩

namespace Env
variable (r : Env s N U D E S P V X Z)
include r

theorem position (a : Run s N U V F) (i) (hi : s.mem i N) :
    Graph s (rd s V i) (fst s (rd s F i)) (snd s (rd s F i)) := by
  obtain ⟨k,b,e,v⟩ := a.1 i hi
  rw [e,fst_pair r.h,snd_pair r.h]
  exact v

theorem valid (a : Run s N U V F) (i) (hi : s.mem i N) :
    Play.Valid s (rd s D i) (rd s E i) (rd s S i) (rd s P i) (snd s (rd s F i)) :=
  ((r.rows i hi).2.2.2.2.1 _ _ (r.position a i hi)).2

theorem length (a : Run s N U V F) (i) (hi : s.mem i N) :
    Num s (fst s (rd s F i)) := by
  have ni := (r.num _).mp hi
  rcases ((r.rows i hi).2.2.2.2.1 _ _ (r.position a i hi)).1 with e|l
  · rw [e]; exact ni
  · exact numLt r.h ni l

variable (boxV : ∀ i, s.mem i N → Sub s (rd s V i) Y)
include boxV

theorem start : ∃ F, Run s N U V F := by
  obtain ⟨f,_,v⟩ := choose (N:=N) (C:=Y)
    (p:=fun i z => ∃ b, z = s.pair i b ∧ Graph s (rd s V i) i b) r.h
    (by product_def) (by
      intro i hi
      obtain ⟨b,hb⟩ := (r.rows _ hi).2.2.2.1
      exact ⟨_,boxV i hi _ hb,b,rfl,hb⟩)
  refine ⟨f,fun i hi => ⟨i,v i hi⟩,?_⟩
  intro j hj
  obtain ⟨A,a,t⟩ := r.free.2.1 j hj
  refine ⟨A,a,fun i hi => ?_⟩
  obtain ⟨m,l⟩ := (t _).mp hi
  obtain ⟨b,e,_⟩ := v i m
  rw [e,fst_pair r.h]
  exact l

theorem next {x} (a : Run s N U V F) (hx : s.mem x Z) :
    ∃ G, Run s N U V G ∧ Large s U (fun i =>
      Play.Sub s (snd s (rd s F i)) (snd s (rd s G i)) ∧
      Play.Answers s (rd s D i) (rd s E i) (rd s S i) (rd s P i)
        (snd s (rd s G i)) (rd s x i)) := by
  obtain ⟨G,_,t,l⟩ := choose_large (C:=Y)
    (a:=fun i z => ∃ k b, z = s.pair k b ∧ Graph s (rd s V i) k b)
    (q:=fun i z => Succ s (fst s z) (fst s (rd s F i)) ∧
      Play.Sub s (snd s (rd s F i)) (snd s z) ∧
      Play.Answers s (rd s D i) (rd s E i) (rd s S i) (rd s P i) (snd s z) (rd s x i))
    r.h r.free.1 (by product_def) (by product_def) (by
      intro i hi
      obtain ⟨k,b,_,e⟩ := a.1 i hi
      exact ⟨_,boxV i hi _ e,k,b,rfl,e⟩)
    ((a.2 _ ((r.num _).mpr (numZero s))).map r.free.1 (by
      intro i hi hz
      rcases splitNum r.h (r.length a i hi) with z|⟨k,_,sk⟩
      · rw [z] at hz
        exact (r.h.mem_irrefl _ hz).elim
      obtain ⟨c,m,sub,ans⟩ := (r.rows i hi).2.2.2.2.2 _ _ _ _ sk
        (r.position a _ hi) (r.mem hx _ hi)
      refine ⟨_,boxV i hi _ m,⟨k,c,rfl,m⟩,?_⟩
      rw [fst_pair r.h,snd_pair r.h]
      exact ⟨sk,sub,ans⟩))
  refine ⟨G,⟨t,?_⟩,l.mp (fun _ p => p.2)⟩
  intro j hj
  obtain ⟨k,sk⟩ := r.h.adjoin j j
  have nk := succNum r.h ((r.num _).mp hj) sk
  refine (l.and r.free.1 (a.2 k ((r.num _).mpr nk))).map r.free.1 ?_
  rintro i hi ⟨⟨q,_⟩,lt⟩
  rcases (q k).mp lt with lt'|e
  · exact (numGood r.h (numLt r.h (r.length a _ hi) (succMem q))).1 _ _ lt' (succMem sk)
  · rw [←e]; exact succMem sk

end Env
end ZF.Prod

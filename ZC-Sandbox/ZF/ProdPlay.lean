import ZF.ProdBoard

namespace ZF.Prod
open Stage Codes Ultra Inc
variable {M : Type} {s : Str M} {N U A B D E S P V X Y Z R : M}
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000

variable {F b x : M}

namespace Env
variable (r : Env s N U D E S P V X Z) (m : Mem s U E Z R)
include r m

theorem on_iff {T} (hx : s.mem x Z) (ha : s.mem A Z)
    (l : Large s U (fun i => rd s A i = rd s T i)) :
    On s Z R A x ↔ Large s U (fun i => On s (rd s D i) (rd s E i) (rd s T i) (rd s x i)) := by
  unfold On
  rw [m _ _ hx ha]
  simp only [hx,true_and]
  apply l.iff r.free.1
  intro i hi e
  rw [e]
  exact ⟨fun a => ⟨r.mem hx _ hi,a⟩,And.right⟩

variable (ha : s.mem A Z) (hb : s.mem B Z)
    (la : Large s U (fun i => rd s A i = rd s S i))
    (lb : Large s U (fun i => rd s B i = rd s P i))
include ha hb la lb

theorem projected_valid (a : Run s N U V F) (p : Projection s U Z F b) :
    Play.Valid s Z R A B b := by
  have u := r.free.1
  refine ⟨?_,?_,?_⟩
  · intro x y e
    obtain ⟨hx,hy,l⟩ := p.read u r.h e
    have z := l.map u (fun i hi v => (r.valid a i hi).1 _ _ v)
    exact ⟨(r.on_iff m hx ha la).mpr (z.mp fun _ k => k.1),
      (r.on_iff m hy hb lb).mpr (z.mp fun _ k => k.2)⟩
  · intro x y w z e f
    obtain ⟨hx,hy,l⟩ := p.read u r.h e
    obtain ⟨hw,hz,k⟩ := p.read u r.h f
    rw [r.equal hx hw,r.equal hy hz]
    exact (l.and u k).iff u fun i hi v => (r.valid a i hi).2.1 _ _ _ _ v.1 v.2
  · intro Q T x y w z e f g
    obtain ⟨hq,ht,o⟩ := p.read u r.h e
    obtain ⟨hx,hy,l⟩ := p.read u r.h f
    obtain ⟨hw,hz,k⟩ := p.read u r.h g
    rw [(r.edge m hq hx hw).iff u,(r.edge m ht hy hz).iff u]
    exact (o.and u (l.and u k)).iff u fun i hi v =>
      (r.valid a i hi).2.2 _ _ _ _ _ _ v.1 v.2.1 v.2.2

theorem projected_answers (a : Run s N U V F) (p : Projection s U Z F b)
    (hx : s.mem x Z) (ans : Large s U (fun i =>
      Play.Answers s (rd s D i) (rd s E i) (rd s S i) (rd s P i)
        (snd s (rd s F i)) (rd s x i))) :
    Play.Answers s Z R A B b x := by
  have u := r.free.1
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨y,hy,k⟩ := r.witness (q:=fun i y => Play.Pt s (snd s (rd s F i)) (rd s x i) y)
      (by product_def) ((ans.and u ((r.on_iff m hx ha la).mp h)).map u (by
        intro i hi v
        obtain ⟨y,e⟩ := v.1.1 v.2
        exact ⟨y,((r.valid a _ hi).1 _ _ e).2.1,e⟩))
    exact ⟨y,p.write u (.inl rfl) hx hy k⟩
  · intro h
    obtain ⟨y,hy,k⟩ := r.witness (q:=fun i y => Play.Pt s (snd s (rd s F i)) y (rd s x i))
      (by product_def) ((ans.and u ((r.on_iff m hx hb lb).mp h)).map u (by
        intro i hi v
        obtain ⟨y,e⟩ := v.1.2.1 v.2
        exact ⟨y,((r.valid a _ hi).1 _ _ e).1.1,e⟩))
    exact ⟨y,p.write u (.inl rfl) hy hx k⟩
  · obtain ⟨y,hy,k⟩ := r.witness (q:=fun i y => Play.Rel s (snd s (rd s F i)) (rd s x i) y)
      (by product_def) (ans.mp fun _ e => e.2.2.1)
    exact ⟨y,hy,p.write u (.inr rfl) hx hy k⟩
  · obtain ⟨y,hy,k⟩ := r.witness (q:=fun i y => Play.Rel s (snd s (rd s F i)) y (rd s x i))
      (by product_def) (ans.mp fun _ e => e.2.2.2)
    exact ⟨y,hy,p.write u (.inr rfl) hy hx k⟩

theorem strategy (boxV : ∀ i, s.mem i N → Sub s (rd s V i) Y) :
    ∃ W, Play.Strategy s Z R A B W := by
  obtain ⟨project,W,w⟩ := projection r.h r.free.1 V Z
  refine ⟨W,?_,?_,?_⟩
  · obtain ⟨F,a⟩ := r.start boxV
    obtain ⟨b,p⟩ := project F
    exact ⟨b,(w _).mpr ⟨F,a,p⟩⟩
  · intro b mb
    obtain ⟨F,a,p⟩ := (w b).mp mb
    exact r.projected_valid m ha hb la lb a p
  · intro b x mb hx
    obtain ⟨F,a,p⟩ := (w b).mp mb
    obtain ⟨G,t,l⟩ := r.next boxV a hx
    obtain ⟨c,q⟩ := project G
    exact ⟨c,(w _).mpr ⟨G,t,q⟩,p.mono r.free.1 q (l.mp fun _ x => x.1),
      r.projected_answers m ha hb la lb t q hx (l.mp fun _ x => x.2)⟩

end Env
end ZF.Prod

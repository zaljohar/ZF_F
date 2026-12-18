import ZF.ProdGame

namespace ZF.Prod
open Stage Codes Ultra Inc
variable {M : Type} {s : Str M} {N U A B D E S P V X Y Z R : M}
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000

/-! A position on the product is obtained by reading the two tags
coordinatewise. Extraneous entries are dropped. -/
def Tag (s : Str M) (t : M) := t = s.zero ∨ t = s.pair s.zero s.zero

def Entry (s : Str M) (U F t x y : M) :=
  Large s U (fun i => ∃ z b a c, Value s 0 F i z ∧ Value s 2 z s.zero b ∧
    Value s 0 x i a ∧ Value s 0 y i c ∧ s.mem (s.pair t (s.pair a c)) b)

def Line (s : Str M) (U Z F z : M) :=
  ∃ t x y, Tag s t ∧ s.mem x Z ∧ s.mem y Z ∧ z = s.pair t (s.pair x y) ∧ Entry s U F t x y

def Projection (s : Str M) (U Z F b : M) :=
  ∀ z, s.mem z b ↔ Line s U Z F z

def Plays (s : Str M) (N U V Z W : M) :=
  ∀ b, s.mem b W ↔ ∃ F, Run s N U V F ∧ Projection s U Z F b

variable {F G b c W : M}

theorem entry_iff (u : IsUltra s N U) {t x y} : Entry s U F t x y ↔
    Large s U (fun i => s.mem (s.pair t (s.pair (rd s x i) (rd s y i))) (snd s (rd s F i))) := by
  apply large_iff u
  intro i _
  simp only [value_iff]
  constructor
  · rintro ⟨z,b,a,c,rfl,rfl,rfl,rfl,g⟩; exact g
  · exact fun g => ⟨_,_,_,_,rfl,rfl,rfl,rfl,g⟩

theorem projection (h : Models s) (u : IsUltra s N U) (V Z : M) :
    (∀ F, ∃ b, Projection s U Z F b) ∧ ∃ W, Plays s N U V Z W := by
  obtain ⟨T,t⟩ := h.pairing s.zero (s.pair s.zero s.zero)
  obtain ⟨L,l⟩ := product h Z Z
  obtain ⟨H,e⟩ := product h T L
  have bound (F z) (a : Line s U Z F z) : s.mem z H := by
    obtain ⟨w,x,y,m,hx,hy,rfl,_⟩ := a
    exact (e _).mpr ⟨_,_,(t _).mpr m,(l _).mpr ⟨x,y,hx,hy,rfl⟩,rfl⟩
  constructor
  · intro F
    obtain ⟨b,r⟩ : ∃ b, ∀ z, s.mem z b ↔ s.mem z H ∧ Line s U Z F z := by separate_fo h
    exact ⟨b,fun z => (r z).trans ⟨And.right,fun a => ⟨bound _ _ a,a⟩⟩⟩
  · obtain ⟨Q,q⟩ := h.power H
    obtain ⟨W,w⟩ : ∃ W, ∀ b, s.mem b W ↔ s.mem b Q ∧
        ∃ F, RunFO s N U V F ∧ Projection s U Z F b := by separate_fo h
    refine ⟨W,fun b => (w b).trans ?_⟩
    simp only [run_iff u]
    exact ⟨And.right,fun a => ⟨(q _).mpr (by
      obtain ⟨F,_,p⟩ := a
      exact fun z m => bound _ _ ((p z).mp m)),a⟩⟩

namespace Projection
variable (p : Projection s U Z F b) (u : IsUltra s N U)
include p u

theorem read (h : Models s) {t x y} (m : s.mem (s.pair t (s.pair x y)) b) :
    s.mem x Z ∧ s.mem y Z ∧ Large s U
      (fun i => s.mem (s.pair t (s.pair (rd s x i) (rd s y i))) (snd s (rd s F i))) := by
  obtain ⟨w,a,c,_,ha,hc,e,v⟩ := (p _).mp m
  obtain ⟨rfl,e'⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e'
  exact ⟨ha,hc,(entry_iff u).mp v⟩

theorem write {t x y} (ht : Tag s t) (hx : s.mem x Z) (hy : s.mem y Z)
    (l : Large s U (fun i => s.mem (s.pair t (s.pair (rd s x i) (rd s y i))) (snd s (rd s F i)))) :
    s.mem (s.pair t (s.pair x y)) b :=
  (p _).mpr ⟨t,x,y,ht,hx,hy,rfl,(entry_iff u).mpr l⟩

theorem mono (q : Projection s U Z G c)
    (l : Large s U (fun i => Play.Sub s (snd s (rd s F i)) (snd s (rd s G i)))) :
    Play.Sub s b c := by
  intro z m
  obtain ⟨t,x,y,ht,hx,hy,rfl,v⟩ := (p _).mp m
  exact q.write u ht hx hy ((l.and u ((entry_iff u).mp v)).mp fun _ a => a.1 _ a.2)

end Projection

end ZF.Prod

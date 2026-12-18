import ZF.ProdReps

namespace ZF.Prod
open Stage Codes Ultra Inc
variable {M : Type} {s : Str M} {N U A B D E S P V X Y Z R : M}
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000

/-- A formula agrees with its interpretation on a large set of coordinates. -/
def Trf (s : Str M) (U : M) (p : Prop) (q : M → Prop) :=
  Large s U (fun i => p ↔ q i)

namespace Trf
variable {p p' : Prop} {q q' : M → Prop}

theorem intro (h : Models s) (u : IsUltra s N U)
    (d : Def s (fun i _ => q i)) (e : p ↔ Large s U q) : Trf s U p q := by
  rcases decide_event h u d with t|t
  · exact t.mp (fun _ a => iff_of_true (e.mpr t) a)
  · exact t.mp (fun _ a => iff_of_false (fun b => (e.mp b).absurd u t) a)

theorem iff (t : Trf s U p q) (u : IsUltra s N U) : p ↔ Large s U q :=
  ⟨fun a => Large.mp t fun _ f => f.mp a,
    fun b => by obtain ⟨_,_,f,a⟩ := (Large.and t u b).some u; exact f.mpr a⟩

theorem combine (u : IsUltra s N U) (f : Prop → Prop → Prop)
    (a : Trf s U p q) (b : Trf s U p' q') :
    Trf s U (f p p') (fun i => f (q i) (q' i)) :=
  (Large.and a u b).mp (by intro i e; rw [propext e.1,propext e.2])

theorem conj (u : IsUltra s N U) (a : Trf s U p q) (b : Trf s U p' q') :
    Trf s U (p ∧ p') (fun i => q i ∧ q' i) := combine u And a b
theorem disj (u : IsUltra s N U) (a : Trf s U p q) (b : Trf s U p' q') :
    Trf s U (p ∨ p') (fun i => q i ∨ q' i) := combine u Or a b
theorem imp (u : IsUltra s N U) (a : Trf s U p q) (b : Trf s U p' q') :
    Trf s U (p → p') (fun i => q i → q' i) := combine u (fun x y => x → y) a b
theorem equiv (u : IsUltra s N U) (a : Trf s U p q) (b : Trf s U p' q') :
    Trf s U (p ↔ p') (fun i => q i ↔ q' i) := combine u Iff a b
theorem neg (a : Trf s U p q) : Trf s U (¬p) (fun i => ¬ q i) :=
  Large.mp a fun _ e => not_congr e

end Trf

def Mem (s : Str M) (U E Z R : M) :=
  ∀ x y, s.mem x Z → s.mem y Z →
    (Graph s R x y ↔ Large s U (fun i => Graph s (rd s E i) (rd s x i) (rd s y i)))

theorem mem_rel (h : Models s) (u : IsUltra s N U) (E Z : M) :
    ∃ R, Mem s U E Z R := by
  obtain ⟨R,e⟩ := (show Def s (fun x y => Large s U (fun i => ∃ e a b,
      Value s 0 E i e ∧ Value s 0 x i a ∧ Value s 0 y i b ∧ Graph s e a b))
      from by product_def).relation h Z Z
  refine ⟨R,?_⟩
  intro x y hx hy
  rw [e]
  simp only [hx,hy,true_and]
  apply large_iff u
  intro i _
  simp only [value_iff]
  constructor
  · rintro ⟨e,a,b,rfl,rfl,rfl,g⟩; exact g
  · exact fun g => ⟨_,_,_,rfl,rfl,rfl,g⟩

namespace Env
variable (r : Env s N U D E S P V X Z)
include r

theorem eq {x y} (hx : s.mem x Z) (hy : s.mem y Z) :
    Trf s U (x=y) (fun i => rd s x i = rd s y i) :=
  Trf.intro r.h r.free.1 (by product_def) (r.equal hx hy)

theorem graph (m : Mem s U E Z R) {x y} (hx : s.mem x Z) (hy : s.mem y Z) :
    Trf s U (Graph s R x y) (fun i => Graph s (rd s E i) (rd s x i) (rd s y i)) :=
  Trf.intro r.h r.free.1 (by product_def) (m x y hx hy)

theorem ex {p : M → Prop} {q : M → M → Prop}
    (d : Def s q) (e : Def s (fun i _ => ∃ y, s.mem y (rd s D i) ∧ q i y))
    (t : ∀ y, s.mem y Z → Trf s U (p y) (fun i => q i (rd s y i))) :
    Trf s U (∃ y, s.mem y Z ∧ p y) (fun i => ∃ y, s.mem y (rd s D i) ∧ q i y) := by
  apply Trf.intro r.h r.free.1 e
  constructor
  · rintro ⟨y,my,hy⟩
    exact (((t y my).iff r.free.1).mp hy).map r.free.1 (fun i hi a => ⟨_,r.mem my i hi,a⟩)
  · intro l
    obtain ⟨y,my,a⟩ := r.witness d l
    exact ⟨y,my,((t y my).iff r.free.1).mpr a⟩

theorem univ {p : M → Prop} {q : M → M → Prop}
    (d : Def s (fun i y => ¬ q i y))
    (e : Def s (fun i _ => ∃ y, s.mem y (rd s D i) ∧ ¬ q i y))
    (t : ∀ y, s.mem y Z → Trf s U (p y) (fun i => q i (rd s y i))) :
    Trf s U (∀ y, s.mem y Z → p y) (fun i => ∀ y, s.mem y (rd s D i) → q i y) := by
  have a := (r.ex (p:=fun y => ¬ p y) d e fun y hy => (t y hy).neg).neg
  simp only [not_exists,not_and,Classical.not_not] at a
  exact a

theorem edge (m : Mem s U E Z R) {x y z}
    (hz : s.mem z Z) (hx : s.mem x Z) (hy : s.mem y Z) :
    Trf s U (Edge s Z R z x y) (fun i => Edge s (rd s D i) (rd s E i)
      (rd s z i) (rd s x i) (rd s y i)) := by
  unfold Edge Pair
  apply r.ex
  · product_def
  · product_def
  intro p hp
  refine Trf.conj r.free.1 (r.graph m hp hz) ?_
  apply r.univ
  · product_def
  · product_def
  intro w hw
  exact Trf.equiv r.free.1 (r.graph m hw hp) (Trf.disj r.free.1 (r.eq hw hx) (r.eq hw hy))

end Env
end ZF.Prod

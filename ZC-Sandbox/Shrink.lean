import SmallNF.Limit

/-!
# Countable factors before taking the product

For one fixed finite depth, close a hull under witnesses and under four
functions of finite request histories. The latter replay a fixed winning
strategy. A board in the ambient play need not itself belong to the hull.
Its restriction to pairs from the hull is enough. This makes it possible
to take countable copies before making a simultaneous choice of factors.
-/

namespace ZFF.Small
namespace LocalGame
variable {M : Type}
open Board

/-- A finite list at each stage. Every application of a fixed function
to a finite tuple occurs once its index and the tuple length are small
enough and the tuple is present. -/
private def stage (S P : M) (f : Nat → List M → M) : Nat → List M
  | 0 => [S,P]
  | n+1 => stage S P f n ++ Strategy.expand f n (stage S P f n)

private theorem closure (S P : M) (f : Nat → List M → M) :
    ∃ A : M → Prop, A S ∧ A P ∧ Closed f A ∧ ∃ k : Subtype A → Nat, Function.Injective k := by
  let A (x : M) := ∃ n, x ∈ stage S P f n
  have inc {i j : Nat} (e : i ≤ j) (x : M) (h : x ∈ stage S P f i) : x ∈ stage S P f j := by
    induction e with
    | refl => exact h
    | step _ ih => rw [stage]; exact List.mem_append.mpr (.inl ih)
  have collect (l : List M) (h : ∀ x ∈ l, A x) :
      ∃ n, ∀ x ∈ l, x ∈ stage S P f n := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨i,hi⟩ := h x (by simp)
      obtain ⟨j,hj⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨i+j,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact inc (by omega) _ hi
      · exact inc (by omega) _ (hj _ hy)
  refine ⟨A,⟨0,by simp [stage]⟩,⟨0,by simp [stage]⟩,?_,?_⟩
  · intro i l hl
    obtain ⟨j,hj⟩ := collect l hl
    let n := i+j+l.length
    refine ⟨n+1,?_⟩
    rw [stage]
    apply List.mem_append.mpr
    right
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by unfold n; omega),List.mem_map.mpr
      ⟨l,Strategy.mem_words _ _ _ (fun x hx => inc (by unfold n; omega) x (hj x hx))
        (by unfold n; omega),rfl⟩⟩
  · have indexed (x : Subtype A) : ∃ p : Nat × Nat, (stage S P f p.1)[p.2]? = some x.val := by
      obtain ⟨n,hn⟩ := x.property
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hn
      exact ⟨(n,j),hj⟩
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice indexed
    refine ⟨fun x => (Hull.Expr.eq (g x).1 (g x).2).code,?_⟩
    intro x y e
    have both := Hull.Expr.eq.inj (Hull.Expr.inj e)
    have he : g x = g y := Prod.ext both.1 both.2
    have hx := hg x
    rw [he, hg y] at hx
    exact Subtype.ext (Option.some.inj hx).symm

private structure Move (M : Type) where
  c : Board M
  a : M
  d : M
  r : M
  q : M

variable (B : Base M) (S P : M)

/-- Specification after a move leaving k rounds unplayed. -/
private def Legal (k : Nat) (b : Board M) (x : M) (m : Move M) : Prop :=
  Extends b m.c ∧ Answers B S P m.c x m.a m.d m.r m.q ∧ Wins B S P k m.c

private noncomputable def chooseMove (k : Nat) (b : Board M) (x : M) : Move M :=
  letI : Nonempty (Move M) := ⟨⟨b,x,x,x,x⟩⟩
  Classical.epsilon (Legal B S P k b x)

private theorem legal_move {k : Nat} {b : Board M} (x : M) (win : Wins B S P (k+1) b) :
    Legal B S P k b x (chooseMove B S P k b x) := by
  letI : Nonempty (Move M) := ⟨⟨b,x,x,x,x⟩⟩
  apply Classical.epsilon_spec
  obtain ⟨c,a,d,r,q,e,u,v⟩ := win.2 x
  exact ⟨⟨c,a,d,r,q⟩,e,u,v⟩

/-- Requests are stored most recent first. The function is total, but
its specification will only be used for histories of length at most n. -/
private noncomputable def play (n : Nat) : List M → Move M
  | [] => ⟨Board.nil M,S,S,S,S⟩
  | x :: l => chooseMove B S P (n - (l.length + 1)) (play n l).c x

private noncomputable def functions (n : Nat) (f : Nat → List M → M) : Nat → List M → M
  | 0, l => (play B S P n l).a
  | 1, l => (play B S P n l).d
  | 2, l => (play B S P n l).r
  | 3, l => (play B S P n l).q
  | i+4, l => f i l

private def pull (A : M → Prop) (b : Board M) : Board (Subtype A) :=
  ⟨fun x y => b.pt x.val y.val,fun x y => b.rel x.val y.val⟩

private theorem pull_valid {A : M → Prop} (s p : Subtype A) {b : Board M}
    (edges : ∀ R x y : Subtype A, Edge (restricted B A) R x y ↔ Edge B R.val x.val y.val)
    (v : Valid B s.val p.val b) : Valid (restricted B A) s p (pull A b) := by
  constructor
  · exact fun _ _ e => v.points _ _ e
  · intro x y z w h k
    have eqv := v.equal x.val y.val z.val w.val h k
    exact ⟨fun e => Subtype.ext (eqv.mp (congrArg Subtype.val e)),
      fun e => Subtype.ext (eqv.mpr (congrArg Subtype.val e))⟩
  · intro R Q x y z w e h k
    exact (edges R x z).trans
      ((v.test R.val Q.val x.val y.val z.val w.val e h k).trans (edges Q y w).symm)

private theorem pull_win {A : M → Prop} (s p : Subtype A)
    (edges : ∀ R x y : Subtype A, Edge (restricted B A) R x y ↔ Edge B R.val x.val y.val)
    (n : Nat) (f : Nat → List M → M) (hc : Closed (functions B s.val p.val n f) A)
    (k : Nat) (l : List M) (hl : ∀ x ∈ l, A x) (len : l.length + k = n)
    (win : Wins B s.val p.val k (play B s.val p.val n l).c) :
    Wins (restricted B A) s p k (pull A (play B s.val p.val n l).c) := by
  induction k generalizing l with
  | zero => exact pull_valid B s p edges win.valid
  | succ k ih =>
    refine ⟨pull_valid B s p edges win.valid,fun x => ?_⟩
    let l' := x.val :: l
    have hl' : ∀ y ∈ l', A y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact x.property
      · exact hl _ hy
    let m := play B s.val p.val n l'
    have legal : Legal B s.val p.val k (play B s.val p.val n l).c x.val m := by
      unfold m l'
      rw [play,show n - (l.length + 1) = k by omega]
      exact legal_move B s.val p.val x.val win
    have a : A m.a := hc 0 l' hl'
    have d : A m.d := hc 1 l' hl'
    have r : A m.r := hc 2 l' hl'
    have q : A m.q := hc 3 l' hl'
    refine ⟨pull A m.c,⟨_,a⟩,⟨_,d⟩,⟨_,r⟩,⟨_,q⟩,?_,legal.2.1,?_⟩
    · exact ⟨fun x y => legal.1.pt x.val y.val, fun x y => legal.1.rel x.val y.val⟩
    · exact ih l' hl' (by simp only [l',List.length_cons]; omega) legal.2.2

theorem reduce {n : Nat} (w : Weak B S P) (v : Wins B S P n (Board.nil M)) :
    ∃ (N : Type) (C : Base N) (s p : N), Weak C s p ∧ Wins C s p n (Board.nil N) ∧
      ∃ k : N → Nat, Function.Injective k := by
  obtain ⟨f,hf⟩ := shrink w
  obtain ⟨A,hs,hp,hc,k⟩ := closure S P (functions B S P n f)
  have hf' : Closed f A := fun i l hl => hc (i+4) l hl
  obtain ⟨weak,edges⟩ := hf A hf'
  let s : Subtype A := ⟨S,hs⟩
  let p : Subtype A := ⟨P,hp⟩
  refine ⟨Subtype A,restricted B A,s,p,weak s p rfl rfl,?_,k⟩
  exact pull_win B s p edges n f hc n [] (by simp) (by simp) v

end LocalGame

/-- Shrink one winning factor at a time. This assertion takes a single
factor, with no assumption that the large factors have been collected. -/
theorem shrinkGame {n : Nat} (w : Finite n) :
    ∃ (N : Type) (C : Base N) (s p : N), Weak C s p ∧ Board.Wins C s p n (Board.nil N) ∧
      ∃ k : N → Nat, Function.Injective k :=
  LocalGame.reduce w.B w.S w.P w.weak w.win

end ZFF.Small

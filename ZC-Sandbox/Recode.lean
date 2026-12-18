import Shrink

namespace ZFF.Small
namespace Recode
variable {M : Type} {N : Type} (e : M → N) (d : N → M)
  (de : ∀ x, d (e x) = x) (ed : ∀ y, e (d y) = y) {B : Base M}

def base (d : N → M) (B : Base M) : Base N :=
  ⟨fun x y => B.mem (d x) (d y)⟩

def ctx (e : M → N) : (n : Nat) → Ctx M n → Ctx N n
  | 0, _ => PUnit.unit
  | n+1, r => (e r.1, ctx e n r.2)

include ed in
theorem all (p : N → Prop) : (∀ y, p y) ↔ ∀ x, p (e x) :=
  ⟨fun h x => h (e x), fun h y => ed y ▸ h (d y)⟩

include ed in
theorem ex (p : N → Prop) : (∃ y, p y) ↔ ∃ x, p (e x) := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨d y, by rw [ed]; exact hy⟩
  · rintro ⟨x,hx⟩
    exact ⟨e x,hx⟩

include ed in
theorem eq (x y : N) : x = y ↔ d x = d y := by
  refine ⟨congrArg d,fun h => ?_⟩
  exact (ed x).symm.trans ((congrArg e h).trans (ed y))

include de in
theorem term {n : Nat} {t : Ctx N n → N} (h : Term n t) :
    Term n (fun r : Ctx M n => d (t (ctx e n r))) := by
  induction h with
  | param a => exact .param (d a)
  | here => simp only [ctx, de]; exact .here
  | up _ ih => exact .up ih

include de ed in
theorem pure {n : Nat} {φ : Ctx N n → Prop} (h : Pure (base d B) n φ) :
    Pure B n (fun r => φ (ctx e n r)) := by
  induction h with
  | mem ha hb => exact .mem (term e d de ha) (term e d de hb)
  | eq ha hb =>
    simp only [eq e d ed]
    exact .eq (term e d de ha) (term e d de hb)
  | and _ _ i j => exact .and i j
  | or _ _ i j => exact .or i j
  | imp _ _ i j => exact .imp i j
  | iff _ _ i j => exact .iff i j
  | neg _ i => exact .neg i
  | @ex n p _ i =>
    simp only [ex e d ed]
    exact .ex (p := fun x r => p (e x) (ctx e n r)) i
  | @all n p _ i =>
    simp only [all e d ed]
    exact .all (p := fun x r => p (e x) (ctx e n r)) i

include de ed in
theorem edge (R x y : M) :
    Edge (base d B) (e R) (e x) (e y) ↔ Edge B R x y := by
  simp only [Edge,Pair,base,ex e d ed,all e d ed,eq e d ed,de]

include de ed in
theorem weak {S P : M} (w : Weak B S P) : Weak (base d B) (e S) (e P) where
  inhabited := by
    simpa only [base, ex e d ed, de] using w.inhabited
  ext := by
    simpa only [base, all e d ed, eq e d ed, de] using w.ext
  sub := by
    simpa only [base, Sub, all e d ed, de] using w.sub
  sep φ hφ := by
    obtain ⟨u,hu,h⟩ := w.sep (fun x => φ (e x)) (pure e d de ed hφ)
    refine ⟨e u,by simpa only [base,de] using hu,?_⟩
    rw [all e d ed]
    simpa only [base,de] using h
  graphs T ht φ hφ := by
    have t : d T = S ∨ d T = P := by
      rcases ht with rfl | rfl
      · exact .inl (de S)
      · exact .inr (de P)
    obtain ⟨Q,h⟩ := w.graphs (d T) t (fun x y => φ (e x) (e y)) (pure e d de ed hφ)
    refine ⟨e Q,?_⟩
    rw [all e d ed]
    intro x
    rw [all e d ed]
    simpa only [base, de, Edge, Pair, all e d ed, ex e d ed, eq e d ed] using h x
def board (d : N → M) (b : Board M) : Board N :=
  ⟨fun x y => b.pt (d x) (d y), fun x y => b.rel (d x) (d y)⟩

include de ed in
theorem valid {S P : M} {b : Board M} (v : Board.Valid B S P b) :
    Board.Valid (base d B) (e S) (e P) (board d b) := by
  constructor
  · simpa only [board,base,all e d ed,de] using v.points
  · simpa only [board,all e d ed,eq e d ed,de] using v.equal
  · simpa only [board,all e d ed,edge e d de ed,de] using v.test

include de ed in
theorem wins {S P : M} {n : Nat} {b : Board M} (w : Board.Wins B S P n b) :
    Board.Wins (base d B) (e S) (e P) n (board d b) := by
  induction n generalizing b with
  | zero => exact valid e d de ed w
  | succ n ih =>
    refine ⟨valid e d de ed w.valid,?_⟩
    rw [all e d ed]
    intro x
    obtain ⟨c,a,t,r,q,u,v,k⟩ := w.2 x
    refine ⟨board d c,e a,e t,e r,e q,?_,?_,ih k⟩
    · exact ⟨fun _ _ => u.pt _ _,fun _ _ => u.rel _ _⟩
    · simpa only [Board.Answers,board,base,de] using v
end Recode

structure Table where
  dom : Nat → Prop
  mem : Nat → Nat → Prop
  typed : ∀ i j, mem i j → dom i ∧ dom j
  S : Subtype dom
  P : Subtype dom

def Table.B (t : Table) : Base (Subtype t.dom) :=
  ⟨fun x y => t.mem x.val y.val⟩

def Table.Good (t : Table) (n : Nat) : Prop :=
  Weak t.B t.S t.P ∧ Board.Wins t.B t.S t.P n (Board.nil (Subtype t.dom))

theorem table_of_finite {n : Nat} (w : Finite n) : ∃ t : Table, t.Good n := by
  obtain ⟨M,B,S,P,hW,hG,k,hk⟩ := shrinkGame w
  let dom := fun i => ∃ x, k x = i
  let e : M → Subtype dom := fun x => ⟨k x,x,rfl⟩
  let d : Subtype dom → M := fun i => Classical.choose i.property
  have ed (i : Subtype dom) : e (d i) = i := Subtype.ext (Classical.choose_spec i.property)
  have de (x : M) : d (e x) = x := hk (congrArg Subtype.val (ed (e x)))
  let R := fun i j => ∃ x y, k x = i ∧ k y = j ∧ B.mem x y
  let t : Table := ⟨dom,R,fun _ _ ⟨x,y,hx,hy,_⟩ => ⟨⟨x,hx⟩,⟨y,hy⟩⟩,e S,e P⟩
  have ht : t.B = Recode.base d B := by
    apply congrArg Base.mk
    funext i j
    apply propext
    have di : k (d i) = i.val := congrArg Subtype.val (ed i)
    have dj : k (d j) = j.val := congrArg Subtype.val (ed j)
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      rw [← hk (hx.trans di.symm),← hk (hy.trans dj.symm)]
      exact h
    · exact fun h => ⟨d i,d j,di,dj,h⟩
  refine ⟨t,?_⟩
  unfold Table.Good
  rw [ht]
  exact ⟨Recode.weak e d de ed hW,Recode.wins e d de ed hG⟩

end ZFF.Small

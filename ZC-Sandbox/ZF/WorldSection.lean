import ZF.NormWorld
import ZF.WorldPairs

/-!
# Sections of available predicates

Encode a value x by {{x}} and the corresponding test point by {∅,{x}}.
Overlap reads the distinguished coordinate without an exceptional value.
Every other coordinate is constant across this test family.
-/
namespace ZF.Code.Norm
open Stage Inc Shift Lift
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {M : Type} {s : Str M} {b H u r a P v i E L o' : M}
local notation "D" => (store s b)
local notation "J" => (tables s u r a (o s) (o s))

def Twice (s : Str M) (u r x d : M) :=
  ∃ p, s.mem p u ∧ Single s u r x p ∧ Single s u r p d

theorem twice_image (w : Basis s u r) {R : M → M → Prop} (f : Binary s u r R) :
    ∃ Q, s.mem Q u ∧ ∀ x d y e, s.mem x u → s.mem y u → s.mem d u → s.mem e u →
      Twice s u r x d → Twice s u r y e → (Edge s u r Q d e ↔ R x y) := by
  obtain ⟨Q,hQ,g⟩ := liftBinary w (liftBinary w f)
  refine ⟨Q,hQ,?_⟩
  rintro x d y e hx hy hd he ⟨p,hp,f1,f2⟩ ⟨q,hq,g1,g2⟩
  refine (g _ _ hd he).trans ⟨?_,fun t => ⟨p,q,hp,hq,f2,g2,x,y,hx,hy,f1,g1,t⟩⟩
  rintro ⟨p',q',_,_,pf,qf,x',y',_,_,f',g',t⟩
  have eq := singleInj hp f2 pf
  have eq' := singleInj hq g2 qf
  subst p' q'
  have ex := singleInj hx f1 f'
  have ey := singleInj hy g1 g'
  subst x' y'
  exact t

theorem twice_encoding (w : Basis s u r)
    (ee : ∀ x y, s.mem x u → s.mem y u → (Graph s E x y ↔ Twice s u r x y)) :
    Encoding s u r E ∧ Sorted s u r E := by
  have t {x y} (m : Maps s u E x y) := (ee _ _ m.1 m.2.1).mp m.2.2
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨p,hp,g⟩ := single w hx
    obtain ⟨d,hd,h⟩ := single w hp
    exact ⟨d,hx,hd,(ee _ _ hx hd).mpr ⟨p,hp,g,h⟩⟩
  · intro x d y e m n
    obtain ⟨p,hp,f1,f2⟩ := t m
    obtain ⟨q,hq,g1,g2⟩ := t n
    constructor
    · rintro rfl
      have eq := uniqueSingle w hp hq f1 g1
      subst q
      exact uniqueSingle w m.2.1 n.2.1 f2 g2
    · rintro rfl
      have eq := singleInj hp f2 g2
      subst q
      exact singleInj m.1 f1 g1
  · refine unary_iff (singleton_image w (singles w)) ?_
    intro d hd
    constructor
    · rintro ⟨p,hp,g,x,hx,f⟩
      exact ⟨x,hx,hd,(ee _ _ hx hd).mpr ⟨p,hp,f,g⟩⟩
    · rintro ⟨x,m⟩
      obtain ⟨p,hp,f,g⟩ := t m
      exact ⟨p,hp,g,x,m.1,f⟩
  · intro R hR
    obtain ⟨Q,hQ,g⟩ := twice_image w (edge_binary (r:=r) hR)
    exact ⟨Q,hQ,fun _ _ _ _ m n => g _ _ _ _ m.1 n.1 m.2.1 n.2.1 (t m) (t n)⟩
  · intro x d m
    obtain ⟨p,hp,_,g⟩ := t m
    exact ⟨p,hp,g⟩

def TestLabel (s : Str M) (b u r a o' v i t m : M) :=
  ∃ x p, s.mem x u ∧ s.mem p u ∧ Single s u r x p ∧ Pair s u r o' p t ∧
    Upd (store s b) (tables s u r a (o s) (o s)) v i x m

theorem test_world (z : CodeModels s) (full : FullAssignments s b u a) (w : Basis s u r)
    (hv : s.mem v a) (hi : (D).num i) (ho : s.mem o' u) (empty : ¬ IsSingle s u r o')
    (ee : ∀ x y, s.mem x u → s.mem y u → (Graph s E x y ↔ Twice s u r x y))
    (ll : ∀ t m, s.mem t u → s.mem m a → (Graph s L t m ↔ TestLabel s b u r a o' v i t m)) :
    World s b u r a E L := by
  obtain ⟨enc,sorted⟩ := twice_encoding w ee
  have lab {t m} (l : Label s u a L t m) := (ll _ _ l.1 l.2.1).mp l.2.2
  have non {t m} (l : Label s u a L t m) : ¬ IsSingle s u r t := by
    obtain ⟨x,p,hx,hp,f,g,_⟩ := lab l
    exact not_single_pair ho hp (different empty ⟨x,hx,f⟩) g
  refine ⟨enc,sorted,fun _ _ l => non l,?_⟩
  intro j hj
  by_cases ji : j = i
  · subst j
    obtain ⟨R,hR,corr⟩ := overlap w
    refine ⟨R,hR,?_⟩
    intro t m y d l n
    obtain ⟨x,p,hx,hp,f,g,up⟩ := lab l
    obtain ⟨q,hq,k,h⟩ := (ee _ _ n.1 n.2.1).mp n.2.2
    refine (corr _ _ l.1 n.2.1).trans ⟨?_,?_⟩
    · intro a'
      rcases (g q hq).mp ((overlap_left hq h).mp (overlap_flip a')) with eq|eq
      · exact (different empty ⟨y,n.1,k⟩ eq.symm).elim
      · subst q
        have eq := singleInj hx f k
        subst y
        exact up.2.1
    · intro my
      have eq := ((full _).mp l.2.1).2.2 _ _ _ hi up.2.1 my
      subst y
      exact overlap_flip ((overlap_left hq h).mpr
        ((g _ hq).mpr (.inr (uniqueSingle w hq hp k f))))

  · obtain ⟨x,g⟩ := ((full _).mp hv).2.1 _ hj
    have hx := (((full _).mp hv).typed z g).2
    obtain ⟨d,xd⟩ := enc.1 _ hx
    obtain ⟨R,hR,corr⟩ := incident w (P:=fun p => p=d) (single w xd.2.1)
    refine ⟨R,hR,?_⟩
    intro t m y e l n
    obtain ⟨_,_,_,_,_,_,up⟩ := lab l
    refine (corr _ _ l.1 n.2.1).trans (Iff.trans ?_ (up.2.2 j y hj ji).symm)
    have eq := enc.2.1 _ _ _ _ n xd
    constructor
    · intro or'
      have yx := eq.mpr (or'.resolve_left (different (non l) (sorted _ _ xd)))
      subst y
      exact g
    · exact fun h => .inr (eq.mp (((full _).mp hv).2.2 _ _ _ hj h g))

theorem Available.sectionExists (z : CodeModels s) (_hs : Syntax s (store s b) H)
    (full : FullAssignments s b u a) (w : Basis s u r) (h : Available s b u r a P) :
    ∀ v i, s.mem v a → (store s b).num i → ∃ y, s.mem y u ∧
    ∀ x m, s.mem x u → Upd D J v i x m → (s.mem (c s x y) r ↔ s.mem m P) := by
  intro v i hv hi
  obtain ⟨o',ho,o0⟩ := compl w (allUnary w)
  have empty : ¬ IsSingle s u r o' := by
    rintro ⟨x,hx,f⟩
    exact (o0 x hx).mp ((f x hx).mpr rfl) trivial
  obtain ⟨E,ee⟩ := codeTwo z u u (Twice s u r) (by intro B; code_sep z)
  obtain ⟨L,ll⟩ := codeTwo z u a (TestLabel s b u r a o' v i) (by intro B; code_sep z)
  obtain ⟨A,hA,truth⟩ := h E L (test_world z full w hv hi ho empty ee ll)
  have g := bmeet w (edge_binary hA) (incident w (P:=fun t => t=o') (single w ho))
  obtain ⟨y,hy,sec⟩ := singleton_preimage w (domain w g)
  refine ⟨y,hy,?_⟩
  intro x m hx up
  have test {p t} (hp : s.mem p u) (f : Single s u r x p) (ht : s.mem t u)
      (j : Pair s u r o' p t) : Graph s r t A ↔ s.mem m P :=
    truth t m ⟨ht,up.1,(ll _ _ ht up.1).mpr ⟨x,p,hx,hp,f,j,up⟩⟩
  refine (sec x hx).trans ⟨?_,?_⟩
  · rintro ⟨p,hp,f,q,hq,edge,or'⟩
    have qo := or'.resolve_left (Ne.symm (different empty ⟨x,hx,f⟩))
    subst q
    obtain ⟨t,ht,g',j⟩ := edge_flip edge
    exact (test hp f ht j).mp g'
  · intro mP
    obtain ⟨p,hp,f⟩ := single w hx
    obtain ⟨t,ht,j⟩ := pair w ho hp
    exact ⟨p,hp,f,o',ho,edge_flip ⟨t,ht,(test hp f ht j).mpr mP,j⟩,.inr rfl⟩

end ZF.Code.Norm

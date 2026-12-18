import ZF.PushGame
import ZF.ProdBase
/-!
# One family of all internally finite games

Only the existence of a countably embeddable witness is needed separately
at each internal n. The choice function acts on a power set fixed before n.
No sequence of the original frames is gathered.
-/
namespace ZF.Relabel
open Stage Inc Codes
set_option maxHeartbeats 12000000
set_option maxRecDepth 42000
variable {M : Type} (s : Str M)

def entry (D E S P W : M) := s.pair (s.pair D E) (s.pair (s.pair S P) W)

def SmallGame (N n : M) :=
  ∃ D E S P W e, s.mem S D ∧ s.mem P D ∧ Weak s D E S P ∧
    Play.Finite s D E S P n W ∧ Skolem.Emb s N D e

def Wins (n x : M) :=
  ∃ D E S P W, x = entry s D E S P W ∧ s.mem S D ∧ s.mem P D ∧
    Weak s D E S P ∧ Play.Finite s D E S P n W

def Bounded (N C : M) :=
  ∀ n, s.mem n N → SmallGame s N n → ∃ x, s.mem x C ∧ Wins s n x

def Uniform :=
  ∀ N, Omega s N → (∃ C, Bounded s N C) ∧
    ((∀ n, s.mem n N → SmallGame s N n) → ∃ T, Prod.Family s N T)

variable {s} {N C : M}

theorem bounded (h : Models s) (o : Omega s N) : ∃ C, Bounded s N C := by
  obtain ⟨L,q⟩ := box h N
  obtain ⟨B,p⟩ := h.power L
  obtain ⟨A,a⟩ := product h N N
  obtain ⟨R,j⟩ := product h N B
  obtain ⟨X,x⟩ := h.power N
  obtain ⟨Y,y⟩ := h.power A
  obtain ⟨Z,z⟩ := h.power R
  obtain ⟨T,t⟩ := product h X Y
  obtain ⟨V,v⟩ := product h A Z
  obtain ⟨C,c⟩ := product h T V
  refine ⟨C,?_⟩
  rintro n nn ⟨D,E,S,P,W,e,hs,hp,w,g,em⟩
  obtain ⟨f,r⟩ := realize em
  obtain ⟨U,F,i,us,fs⟩ := r.carrier h E
  obtain ⟨K,k,ks⟩ := r.game h o nn q i hs hp g p
  refine ⟨entry s U F (f S) (f P) K,?_,U,F,_,_,K,rfl,i.go hs,i.go hp,i.weak hs hp w,k⟩
  exact (c _).mpr ⟨_,_,(t _).mpr ⟨U,F,(x _).mpr us,(y _).mpr
    (fun _ m => (a _).mpr (fs _ m)),rfl⟩,(v _).mpr
    ⟨_,K,(a _).mpr ⟨_,_,r.num hs,r.num hp,rfl⟩,
      (z _).mpr (fun _ m => (j _).mpr (ks _ m)),rfl⟩,rfl⟩

theorem gather (h : Models s) (b : Bounded s N C) (all : ∀ n, s.mem n N → SmallGame s N n) :
    ∃ T, Prod.Family s N T := by
  obtain ⟨L,g⟩ := product h N C
  obtain ⟨R,r⟩ : ∃ R, ∀ u, s.mem u R ↔ s.mem u L ∧
      ∃ n x, u = s.pair n x ∧ Wins s n x := by separate_fo h
  have total : Total s N C R := by
    intro n nn
    obtain ⟨x,m,w⟩ := b n nn (all n nn)
    exact ⟨x,m,(r _).mpr ⟨(g _).mpr ⟨n,x,nn,m,rfl⟩,n,x,rfl,w⟩⟩
  obtain ⟨T,_,choose⟩ := select h total
  refine ⟨T,?_⟩
  intro n nn
  obtain ⟨x,_,rx,only⟩ := choose n nn
  obtain ⟨_,j,y,eq,D,E,S,P,W,ey,hs,hp,w,win⟩ := (r _).mp rx
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  subst x
  refine ⟨D,E,S,P,W,(only _).mpr rfl,hs,hp,w,win,?_⟩
  intro d e a b v m
  obtain ⟨u,t⟩ := h.pair_inj.mp ((only _).mp m).symm
  obtain ⟨ds,es⟩ := h.pair_inj.mp u
  obtain ⟨l,ws⟩ := h.pair_inj.mp t
  exact ⟨ds,es,(h.pair_inj.mp l).1,(h.pair_inj.mp l).2,ws⟩

theorem uniform (h : Models s) : Uniform s := by
  intro N o
  obtain ⟨C,c⟩ := bounded h o
  exact ⟨⟨C,c⟩,gather h c⟩

def uniformSentence : Sentence Uniform := by reify_fo
theorem uniform_closed : uniformSentence.form.Closed := by check_fo_closed
def Collection := purify uniformSentence.form
theorem collection_pure : PureForm Collection ∧ Collection.Closed :=
  ⟨purify_pure _,purify_closed uniform_closed⟩
theorem zc_collection : Proves PureZC Collection := by
  apply (pure_iff uniformSentence.form).mpr
  apply complete
  intro M _ u h v
  exact (uniformSentence.correct u v).mpr (uniform h)

end ZF.Relabel

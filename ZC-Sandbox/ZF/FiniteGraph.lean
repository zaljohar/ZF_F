import ZF.GraphLocal
import ZF.GameWindow

/-!
# Window, palette and graph in one pure ZC theorem

The quantifier order is essential. For each internal depth, the diagram
alphabet and cap are chosen before the palette and graph are built.
The game conclusion holds for any arena equipped with diagram values
and a covering family of roots. Instantiating it with the supported
record frames is a further obligation.
-/

namespace ZF.Ray
open Stage Window Erase
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {M : Type} (s : Str M)

def LocalLaws (N C K H W T E : M) :=
  s.mem s.zero H ∧ Table s N C H W T ∧ Edges s T K E ∧
  Symmetric s E ∧ (∀ v, ¬ Graph s E v v) ∧
  (∀ U, KFinite s U → Sub s U W → ∃ n, s.mem n N ∧ Earlier s T U n) ∧
  (∀ v i c b X, Node s T v i c b X →
    ∀ w j d a Y, Node s T w j d a Y → Up s i j →
      (Graph s E v w ↔ s.mem j i ∧ Graph s K c d ∧ s.mem w X)) ∧
  Fresh s C K W T E

def HasGraph :=
  ∀ N C K, Omega s N → Symmetric s K → ∃ H W T E, LocalLaws s N C K H W T E

def WithPalette (N n : M) :=
  ∃ f C K H W T E, PowerChain s N n f ∧ Palette s N n f C ∧
    ColourGraph s N n f K ∧ Symmetric s K ∧ (∀ c, s.mem c C → ¬ Graph s K c c) ∧
    (∀ c i j, Located s N n f c i j → ∃ d k,
      Located s N n f d i k ∧ Succ s j k ∧ Graph s K c d) ∧
    LocalLaws s N C K H W T E

def HasWindowGraph :=
  ∃ N, Omega s N ∧ ∀ d, s.mem d N → ∃ D n, DiagramSpace s d D ∧
    s.mem n N ∧ WithPalette s N n ∧
    ∀ X O R T L, Values s X D O → Covers s n X L →
      ∃ g H, Ladder s X O R T d g ∧ Graph s g d H ∧ MatchedRoots s n X L H

variable {s}

theorem graph (h : Models s) : HasGraph s := by
  intro N C K hn sym
  obtain ⟨H,W,T,hz,t⟩ := table h hn C
  obtain ⟨E,e⟩ := edges h t K
  refine ⟨H,W,T,E,hz,t,e,e.symmetric h sym,?_,fun _ => cutoff h hn t,?_,fresh h hn hz t e⟩
  · intro v hv
    obtain ⟨v',w',i,c,b,X,j,d,a,Y,eq,m,l,_⟩ := (e _).mp hv
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain rfl := (t.unique m l).1
    exact e.same h t m l hv
  · intro v i c b X m w j d a Y l ji
    rcases ji with rfl|ji
    · exact ⟨fun a => (e.same h t m l a).elim,fun a => (h.mem_irrefl _ a.1).elim⟩
    · exact (e.older h hn t m l ji).trans (and_iff_right ji).symm

theorem windowGraph (h : Models s) : HasWindowGraph s := by
  obtain ⟨N,hn,pal⟩ := finitePalette h
  refine ⟨N,hn,?_⟩
  intro d hd
  obtain ⟨D,n,hD,nat,hw⟩ := gameWindow h d ((hn d).mp hd)
  have nn := (hn n).mpr nat
  obtain ⟨f,C,K,hf,hc,hk,irr,sym,up⟩ := pal n nn
  obtain ⟨H,W,T,E,law⟩ := graph h N C K hn sym
  exact ⟨D,n,hD,nn,⟨f,C,K,H,W,T,E,hf,hc,hk,sym,irr,up,law⟩,hw⟩

def graphSentence : Sentence HasGraph := by reify_fo
def windowGraphSentence : Sentence HasWindowGraph := by reify_fo

theorem graph_closed : graphSentence.form.Closed := by check_fo_closed
theorem windowGraph_closed : windowGraphSentence.form.Closed := by check_fo_closed

def UniversalGraph := purify graphSentence.form
def WindowGraph := purify windowGraphSentence.form

theorem graph_pure : PureForm UniversalGraph ∧ UniversalGraph.Closed :=
  ⟨purify_pure _,purify_closed graph_closed⟩
theorem windowGraph_pure : PureForm WindowGraph ∧ WindowGraph.Closed :=
  ⟨purify_pure _,purify_closed windowGraph_closed⟩

theorem pure_graph : Proves PureZC UniversalGraph := by
  apply (pure_iff graphSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (graphSentence.correct s v).mpr (graph h)

theorem pure_window_graph : Proves PureZC WindowGraph := by
  apply (pure_iff windowGraphSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (windowGraphSentence.correct s v).mpr (windowGraph h)

end ZF.Ray

import ZF.GraphTable
import ZF.FinitePalette

/-!
# The graph and its extension property

Internal finite sets of vertices have bounded birth times. One may
therefore choose a fresh vertex with any allowed pattern on that set.
-/
namespace ZF.Ray
open Stage Window
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {M : Type} (s : Str M)

def Symmetric (K : M) := ∀ c d, Graph s K c d → Graph s K d c

def Contacts (K i c X v j d Y w : M) :=
  Graph s K c d ∧ ((s.mem j i ∧ s.mem w X) ∨ (s.mem i j ∧ s.mem v Y))

def Edges (T K E : M) :=
  ∀ z, s.mem z E ↔ ∃ v w i c b X j d a Y, z = s.pair v w ∧
    Node s T v i c b X ∧ Node s T w j d a Y ∧ Contacts s K i c X v j d Y w

def Earlier (T U n : M) :=
  ∀ v i c b X, s.mem v U → Node s T v i c b X → s.mem i n

def Fresh (C K W T E : M) :=
  ∀ c U P, s.mem c C → KFinite s U → Sub s U W → Sub s P U →
    ∃ v i b X, s.mem v W ∧ ¬ s.mem v U ∧ Node s T v i c b X ∧ Earlier s T U i ∧
      ∀ w j d a Y, s.mem w U → Node s T w j d a Y →
        (Graph s E v w ↔ Graph s K c d ∧ s.mem w P)

variable {s} {N C H W T K E v w i j c d a b X Y U P : M}

theorem edges (h : Models s) (t : Table s N C H W T) (K : M) : ∃ E, Edges s T K E := by
  obtain ⟨B,hB⟩ := pairBox h W W
  obtain ⟨E,hE⟩ : ∃ E, ∀ z, s.mem z E ↔ s.mem z B ∧
      ∃ v w i c b X j d a Y, z = s.pair v w ∧
        Node s T v i c b X ∧ Node s T w j d a Y ∧ Contacts s K i c X v j d Y w :=
    by separate_fo h
  refine ⟨E,fun z => (hE _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨v,w,i,c,b,X,j,d,a,Y,rfl,m,l,_⟩ := e
  exact hB _ _ (t.mem m) (t.mem l)

theorem Edges.contact (h : Models s) (t : Table s N C H W T)
    (e : Edges s T K E) (m : Node s T v i c b X) (l : Node s T w j d a Y) :
    Graph s E v w ↔ Contacts s K i c X v j d Y w := by
  refine (e _).trans ⟨?_,fun co => ⟨_,_,_,_,_,_,_,_,_,_,rfl,m,l,co⟩⟩
  rintro ⟨v',w',i',c',b',X',j',d',a',Y',eq,m',l',co⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := t.unique m m'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := t.unique l l'
  exact co

theorem Edges.symmetric (e : Edges s T K E) (h : Models s)
    (sym : Symmetric s K) : Symmetric s E := by
  intro v w he
  obtain ⟨v',w',i,c,b,X,j,d,a,Y,eq,m,l,cx,k⟩ := (e _).mp he
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact (e _).mpr ⟨_,_,_,_,_,_,_,_,_,_,rfl,l,m,sym _ _ cx,k.symm⟩

theorem Edges.same (e : Edges s T K E) (h : Models s) (t : Table s N C H W T)
    (m : Node s T v i c b X) (l : Node s T w i d a Y) : ¬ Graph s E v w := by
  intro hv
  rcases ((e.contact h t m l).mp hv).2 with ⟨bad,_⟩|⟨bad,_⟩ <;> exact h.mem_irrefl _ bad

theorem Edges.older (e : Edges s T K E) (h : Models s) (hn : Omega s N)
    (t : Table s N C H W T) (m : Node s T v i c b X) (l : Node s T w j d a Y)
    (ji : s.mem j i) : Graph s E v w ↔ Graph s K c d ∧ s.mem w X := by
  rw [e.contact h t m l]
  refine and_congr Iff.rfl ⟨?_,fun hw => .inl ⟨ji,hw⟩⟩
  rintro (⟨_,hw⟩|⟨ij,_⟩)
  · exact hw
  · exact (h.mem_irrefl _ ((numGood h ((hn _).mp (t.spec m).1)).1 _ _ ji ij)).elim

theorem cutoff (h : Models s) (hn : Omega s N) (t : Table s N C H W T)
    (fin : KFinite s U) (sub : Sub s U W) :
    ∃ n, s.mem n N ∧ Earlier s T U n := by
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨B,hb⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x P ∧
      ∃ n, s.mem n N ∧ Earlier s T x n := by separate_fo h
  have base : s.mem s.zero B := (hb _).mpr ⟨(hp _).mpr (fun z hz => (h.empty _ hz).elim),
    _,(hn _).mpr (numZero s),fun z _ _ _ _ hz => (h.empty _ hz).elim⟩
  have step : ClosedUnder s U B := by
    intro x v y hx hv add
    obtain ⟨px,n,nn,prev⟩ := (hb _).mp hx
    obtain ⟨i,c,b,X,m⟩ := (t.2.1 v).mp (sub _ hv)
    have ni := (hn _).mp (t.spec m).1
    obtain ⟨k,hk⟩ := h.adjoin i i
    refine (hb _).mpr ⟨(hp _).mpr (sub_add ((hp _).mp px) (sub _ hv) add),?_⟩
    rcases compareNum h ni ((hn _).mp nn) with le|lt
    · refine ⟨k,(hn _).mpr (succNum h ni hk),?_⟩
      intro w j d a Y hw l
      rcases (add _).mp hw with old|rfl
      · exact (hk _).mpr (.inl (strip (numGood h ni).1 le (prev _ _ _ _ _ old l)))
      · exact (hk _).mpr (.inr (t.unique l m).1)
    · refine ⟨n,nn,?_⟩
      intro w j d a Y hw l
      rcases (add _).mp hw with old|rfl
      · exact prev _ _ _ _ _ old l
      · rw [(t.unique l m).1]; exact lt
  exact ((hb _).mp (fin B base step)).2

/-- Finiteness is inherited by an arbitrary subset, by intersecting
the stages of the adjoining process with that subset. -/
theorem subfinite (h : Models s) (fin : KFinite s U) (sub : Sub s P U) :
    KFinite s P := by
  obtain ⟨Q,hq⟩ := h.power U
  obtain ⟨B,hb⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x Q ∧
      ∃ y, KFinite s y ∧ ∀ z, s.mem z y ↔ s.mem z x ∧ s.mem z P := by separate_fo h
  have base : s.mem s.zero B := (hb _).mpr ⟨(hq _).mpr (fun z hz => (h.empty _ hz).elim),
    s.zero,emptyFin s,fun z => by simp [h.empty]⟩
  have step : ClosedUnder s U B := by
    intro x v y hx hv add
    obtain ⟨px,Z,fZ,hZ⟩ := (hb _).mp hx
    refine (hb _).mpr ⟨(hq _).mpr (sub_add ((hq _).mp px) hv add),?_⟩
    unfold AddOne at add
    by_cases pv : s.mem v P
    · obtain ⟨R,hr⟩ := h.adjoin Z v
      refine ⟨R,addFin fZ hr,fun z => ?_⟩
      by_cases eq : z = v
      · subst z; simp [hr,add,pv]
      · simp only [hr,add,hZ,eq,or_false]
    · refine ⟨Z,fZ,fun z => ?_⟩
      by_cases eq : z = v
      · subst z; simp [hZ,pv]
      · simp only [hZ,add,eq,or_false]
  obtain ⟨_,Z,fZ,hZ⟩ := (hb _).mp (fin B base step)
  have eq : Z = P := h.ext fun z => (hZ _).trans ⟨And.right,fun hz => ⟨sub _ hz,hz⟩⟩
  exact eq ▸ fZ

theorem fresh (h : Models s) (hn : Omega s N) (hz : s.mem s.zero H)
    (t : Table s N C H W T) (e : Edges s T K E) : Fresh s C K W T E := by
  intro c U P hc fin sub inc
  obtain ⟨n,nn,cut⟩ := cutoff h hn t fin sub
  obtain ⟨v,m⟩ := t.2.2.2.2 _ _ _ _ nn hc hz (subfinite h fin inc)
    (fun x hx => t.1 _ (sub _ (inc x hx)))
  exact ⟨v,n,s.zero,P,t.mem m,fun hv => h.mem_irrefl n (cut _ _ _ _ _ hv m),m,cut,
    fun w j d a Y hw l => e.older h hn t m l (cut _ _ _ _ _ hw l)⟩

end ZF.Ray

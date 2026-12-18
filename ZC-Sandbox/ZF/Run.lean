import ZF.Selectors

/-!
# Dependent choice on one fixed set

First select a deterministic continuation for every input in N × A.
Separate its least closed graph from that product, and separate the
initial pair and immediate consequences from that graph to prove inversion.
Induction takes place over the ambient model's own natural numbers.
-/

namespace ZF.Run
open Stage Codes
variable {M : Type} (s : Str M)

def Step (R i x y : M) := Graph s R (s.pair i x) y

def Path (N A R a f : M) :=
  Graph s f s.zero a ∧
  (∀ i, s.mem i N → ∃ x, s.mem x A ∧ ∀ y, Graph s f i y ↔ y = x) ∧
  (∀ i j x y, s.mem i N → Succ s i j → Graph s f i x → Graph s f j y →
    Step s R i x y) ∧
  (∀ t, s.mem t f → InProduct s N A t)

def DC := ∀ N A R a, Omega s N → s.mem a A →
  (∀ i x, s.mem i N → s.mem x A → ∃ y, s.mem y A ∧ Step s R i x y) →
  ∃ f, Path s N A R a f

def Closed (N A g a f : M) :=
  Graph s f s.zero a ∧
  ∀ i j x y, s.mem i N → Succ s i j → s.mem x A → s.mem y A →
    Graph s f i x → Step s g i x y → Graph s f j y

def Least (N A g a f : M) :=
  Closed s N A g a f ∧
  (∀ t, s.mem t f → InProduct s N A t) ∧
  ∀ d, Closed s N A g a d → ∀ t, s.mem t f → s.mem t d

def Output (N A g a f t : M) :=
  t = s.pair s.zero a ∨
  ∃ i j x y, t = s.pair j y ∧ s.mem i N ∧ Succ s i j ∧
    s.mem x A ∧ s.mem y A ∧ Graph s f i x ∧ Step s g i x y

def Deterministic (N A g : M) :=
  ∀ i x, s.mem i N → s.mem x A →
    ∃ y, s.mem y A ∧ ∀ z, Step s g i x z ↔ z = y

variable {s} {N A g a f : M}

theorem least (h : Models s) (hN : Omega s N) (ha : s.mem a A) (g : M) :
    ∃ f, Least s N A g a f := by
  obtain ⟨L,hL⟩ := product h N A
  obtain ⟨f,hf⟩ : ∃ f, ∀ t, s.mem t f ↔ s.mem t L ∧
      ∀ d, Closed s N A g a d → s.mem t d := by separate_fo h
  refine ⟨f,⟨?_,?_⟩,fun t ht => (hL _).mp ((hf _).mp ht).1,
    fun d hd t ht => ((hf _).mp ht).2 _ hd⟩
  · exact (hf _).mpr ⟨(hL _).mpr ⟨_,_,(hN _).mpr (numZero s),ha,rfl⟩,fun _ hd => hd.1⟩
  · intro i j x y hi ij hx hy ix xy
    have hj := (hN _).mpr (succNum h ((hN _).mp hi) ij)
    exact (hf _).mpr ⟨(hL _).mpr ⟨j,y,hj,hy,rfl⟩,
      fun d hd => hd.2 i j x y hi ij hx hy (((hf _).mp ix).2 d hd) xy⟩

theorem inversion (h : Models s) (hf : Least s N A g a f) :
    ∀ t, s.mem t f → Output s N A g a f t := by
  obtain ⟨d,hd⟩ : ∃ d, ∀ t, s.mem t d ↔ s.mem t f ∧ Output s N A g a f t := by
    separate_fo h
  have cl : Closed s N A g a d := by
    refine ⟨(hd _).mpr ⟨hf.1.1,.inl rfl⟩,?_⟩
    intro i j x y hi ij hx hy ix xy
    have x' := ((hd _).mp ix).1
    exact (hd _).mpr ⟨hf.1.2 i j x y hi ij hx hy x' xy,
      .inr ⟨i,j,x,y,rfl,hi,ij,hx,hy,x',xy⟩⟩
  exact fun t ht => ((hd _).mp (hf.2.2 d cl t ht)).2

theorem recValues (h : Models s) (hN : Omega s N) (ha : s.mem a A)
    (hf : Least s N A g a f) (det : Deterministic s N A g) :
    ∀ i, s.mem i N → ∃ x, s.mem x A ∧ ∀ y, Graph s f i y ↔ y = x := by
  obtain ⟨B,hB⟩ : ∃ B, ∀ i, s.mem i B ↔ s.mem i N ∧
      ∃ x, s.mem x A ∧ ∀ y, Graph s f i y ↔ y = x := by separate_fo h
  have inv := inversion h hf
  have ind : Ind s B := by
    constructor
    · refine (hB _).mpr ⟨(hN _).mpr (numZero s),a,ha,fun y => ⟨?_,?_⟩⟩
      · intro hy
        rcases inv _ hy with e|⟨i,j,x,z,e,_,ij,_⟩
        · exact (h.pair_inj.mp e).2
        · obtain ⟨rfl,_⟩ := h.pair_inj.mp e
          exact (h.empty i (succMem ij)).elim
      · rintro rfl
        exact hf.1.1
    intro i hi
    obtain ⟨ni,x,hx,fx⟩ := (hB _).mp hi
    obtain ⟨j,ij⟩ := h.adjoin i i
    have nj := (hN _).mpr (succNum h ((hN _).mp ni) ij)
    obtain ⟨y,hy,vy⟩ := det i x ni hx
    refine ⟨j,(hB _).mpr ⟨nj,y,hy,fun z => ⟨?_,?_⟩⟩,ij⟩
    · intro hz
      rcases inv _ hz with e|⟨k,l,u,v,e,_,kl,_,_,fu,uv⟩
      · obtain ⟨rfl,_⟩ := h.pair_inj.mp e
        exact (h.empty i (succMem ij)).elim
      · obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
        have eq : k = i := by
          rcases (ij k).mp (succMem kl) with ki|eq
          · rcases (kl i).mp (succMem ij) with ik|eq
            · exact (h.mem_irrefl i ((numGood h ((hN i).mp ni)).1 _ _ ki ik)).elim
            · exact eq.symm
          · exact eq
        subst k
        obtain rfl := (fx u).mp fu
        exact (vy _).mp uv
    · rintro rfl
      exact hf.1.2 i j x z ni ij hx hy ((fx _).mpr rfl) ((vy _).mpr rfl)
  exact fun i hi => ((hB _).mp ((hN _).mp hi B ind)).2

theorem dc (h : Models s) : DC s := by
  intro N A R a hN ha next
  obtain ⟨L,hL⟩ := product h N A
  have tot : Total s L A R := by
    intro z hz
    obtain ⟨i,x,hi,hx,rfl⟩ := (hL _).mp hz
    exact next i x hi hx
  obtain ⟨g,hg⟩ := Codes.select h tot
  have det : Deterministic s N A g := by
    intro i x hi hx
    obtain ⟨y,hy,_,e⟩ := hg.2 _ ((hL _).mpr ⟨i,x,hi,hx,rfl⟩)
    exact ⟨y,hy,e⟩
  obtain ⟨f,hf⟩ := least h hN ha g
  have vals := recValues h hN ha hf det
  refine ⟨f,hf.1.1,vals,?_,hf.2.1⟩
  intro i j x y hi ij fx fy
  obtain ⟨u,hu,vu⟩ := vals i hi
  have nj := (hN _).mpr (succNum h ((hN _).mp hi) ij)
  obtain ⟨v,_,vv⟩ := vals j nj
  obtain rfl := (vu _).mp fx
  obtain ⟨w,hw,rw,vw⟩ := hg.2 _ ((hL _).mpr ⟨i,x,hi,hu,rfl⟩)
  have fw := hf.1.2 i j x w hi ij hu hw fx ((vw _).mpr rfl)
  have e : y = w := ((vv _).mp fy).trans ((vv _).mp fw).symm
  exact e.symm ▸ rw

set_option maxHeartbeats 2000000

def dcSentence : Sentence DC := by reify_fo
theorem dc_closed : dcSentence.form.Closed := by check_fo_closed

def DependentChoice := purify dcSentence.form
theorem dc_pure_closed : PureForm DependentChoice ∧ DependentChoice.Closed :=
  ⟨purify_pure _,purify_closed dc_closed⟩

theorem zc_dc : Proves PureZC DependentChoice := by
  apply (pure_iff dcSentence.form).mpr
  apply complete
  intro M _ s h v
  exact (dcSentence.correct s v).mpr (dc h)

end ZF.Run

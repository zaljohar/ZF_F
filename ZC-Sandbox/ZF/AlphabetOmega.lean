import ZF.AlphabetBase

/-!
# Coding ordered pairs of internal naturals

Close a countably numbered subdomain of N × N under successor in each
coordinate, beginning at (0,0). Internal induction in the two coordinates
then shows that the subdomain contains the whole square.
-/
namespace ZF.Alphabet
open Stage Window Codes Skolem
set_option maxHeartbeats 3000000
variable {M : Type} (s : Str M)

def Pairing (X p : M) :=
  (∀ x y, s.mem x X → s.mem y X → ∃ z, s.mem z X ∧ Graph s p (s.pair x y) z) ∧
  ∀ x y i j z, s.mem x X → s.mem y X → s.mem i X → s.mem j X →
    Graph s p (s.pair x y) z → Graph s p (s.pair i j) z → x = i ∧ y = j

def PairStep (N t Y : M) :=
  ∃ i j k l, t = s.pair i j ∧ s.mem i N ∧ s.mem j N ∧ Succ s i k ∧ Succ s j l ∧
    s.mem (s.pair k j) Y ∧ s.mem (s.pair i l) Y

def Demand (N X Y : M) :=
  s.mem (s.pair s.zero s.zero) Y ∧ ∀ t, s.mem t X → PairStep s N t Y

variable {s} {N X D : M}

theorem smallDemand (h : Models s) (o : Omega s N) (p : ProductSpace s N N D)
    (fx : FinIn s D X) : Small s D (Demand s N X) := by
  have nz := (o _).mpr (numZero s)
  apply smallAnd h (smallMem h ((p _).mpr ⟨_,_,nz,nz,rfl⟩))
  apply smallAll h fx.1 (PairStep s N)
  · intro t ht
    obtain ⟨i,j,ni,nj,rfl⟩ := (p _).mp (fx.2 _ ht)
    obtain ⟨k,ik⟩ := h.adjoin i i
    obtain ⟨l,jl⟩ := h.adjoin j j
    have nk := (o _).mpr (succNum h ((o _).mp ni) ik)
    have nl := (o _).mpr (succNum h ((o _).mp nj) jl)
    obtain ⟨V,fv,q⟩ := smallAnd h (smallMem h ((p _).mpr ⟨_,_,nk,nj,rfl⟩))
      (smallMem h ((p _).mpr ⟨_,_,ni,nl,rfl⟩))
    exact ⟨V,fv,fun Y hy => ⟨i,j,k,l,rfl,ni,nj,ik,jl,q Y hy⟩⟩
  · intro L; separate_fo h

theorem omegaPair (h : Models s) (o : Omega s N) : ∃ p, Pairing s N p := by
  obtain ⟨D,p⟩ := product h N N
  obtain ⟨B,hB⟩ := h.power D
  obtain ⟨C,hC⟩ := product h B B
  obtain ⟨R,hR⟩ : ∃ R, ∀ t, s.mem t R ↔ s.mem t C ∧ ∃ X Y, t = s.pair X Y ∧
      ∀ Z, Sub s Y Z → Demand s N X Z := by separate_fo h
  have total : TotalStep s D R := by
    intro X fx
    obtain ⟨V,fv,k⟩ := smallDemand h o p fx
    obtain ⟨Y,q⟩ := h.binUnion X V
    have yu : Sub s Y D := fun _ t => ((q _).mp t).elim (fx.2 _) (fv.2 _)
    exact ⟨Y,⟨joinFin h fx.1 fv.1 q,yu⟩,fun _ t => (q _).mpr (.inl t),
      (hR _).mpr ⟨(hC _).mpr ⟨X,Y,(hB _).mpr fx.2,(hB _).mpr yu,rfl⟩,X,Y,rfl,
        fun Z z => k Z (fun _ t => z _ ((q _).mpr (.inr t)))⟩⟩
  obtain ⟨A,g,_,emb,r⟩ := closure h _ _ _ o total
  have cof (L) (fl : FinIn s A L) : ∃ X, Sub s L X ∧ Demand s N X A := by
    obtain ⟨X,Y,_,_,lx,_,ya,xy⟩ := r _ fl
    obtain ⟨_,m,n,e,w⟩ := (hR _).mp xy
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact ⟨_,lx,w _ ya⟩
  obtain ⟨_,_,base,_⟩ := cof s.zero ⟨emptyFin _,emptySub h _⟩
  have step {i j} (e : s.mem (s.pair i j) A) : PairStep s N (s.pair i j) A := by
    obtain ⟨L,fl,q⟩ := smallMem h e
    obtain ⟨_,lx,_,k⟩ := cof _ fl
    exact k _ (q _ lx)
  have nz := (o _).mpr (numZero s)
  have first (i) (ni : s.mem i N) : s.mem (s.pair i s.zero) A := by
    obtain ⟨V,v⟩ : ∃ V, ∀ x, s.mem x V ↔ s.mem x N ∧ s.mem (s.pair x s.zero) A := by
      separate_fo h
    apply And.right ∘ (v _).mp
    apply ((o _).mp ni) V
    refine ⟨(v _).mpr ⟨nz,base⟩,?_⟩
    intro x hx
    obtain ⟨_,_,k,l,eq,nx,_,xk,_,m,_⟩ := step ((v _).mp hx).2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨k,(v _).mpr ⟨(o _).mpr (succNum h ((o _).mp nx) xk),m⟩,xk⟩
  have all (i j) (ni : s.mem i N) (nj : s.mem j N) : s.mem (s.pair i j) A := by
    obtain ⟨V,v⟩ : ∃ V, ∀ x, s.mem x V ↔ s.mem x N ∧ s.mem (s.pair i x) A := by
      separate_fo h
    apply And.right ∘ (v _).mp
    apply ((o _).mp nj) V
    refine ⟨(v _).mpr ⟨nz,first _ ni⟩,?_⟩
    intro x hx
    obtain ⟨_,_,k,l,eq,_,nx,_,xl,_,m⟩ := step ((v _).mp hx).2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨l,(v _).mpr ⟨(o _).mpr (succNum h ((o _).mp nx) xl),m⟩,xl⟩
  refine ⟨g,?_,?_⟩
  · intro x y nx ny
    obtain ⟨i,hi,f⟩ := emb.1 _ (all _ _ nx ny)
    exact ⟨i,hi,(f _).mpr rfl⟩
  · intro x y i j k nx ny ni nj m e
    exact h.pair_inj.mp (emb.2 _ _ _ (all _ _ nx ny) (all _ _ ni nj) m e)

end ZF.Alphabet

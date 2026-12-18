import ZF.Frame

/-!
# The two roles of a request

Every position is one set of tagged ordered pairs. The point matches carry
tag zero, the pairs of graph codes carry tag one. No game round requires
a graph-code reply to agree with a point reply.
-/
namespace ZF.Play
open Stage Codes Inc
variable {M : Type} (s : Str M)
def Pt (b x y : M) := s.mem (s.pair s.zero (s.pair x y)) b
def Rel (b x y : M) := s.mem (s.pair (s.pair s.zero s.zero) (s.pair x y)) b
def Sub (b c : M) := ∀ z, s.mem z b → s.mem z c

def Valid (D E S P b : M) :=
  (∀ x y, Pt s b x y → On s D E S x ∧ On s D E P y) ∧
  (∀ x y u v, Pt s b x y → Pt s b u v → (x = u ↔ y = v)) ∧
  (∀ R Q x y u v, Rel s b R Q → Pt s b x y → Pt s b u v →
    (Edge s D E R x u ↔ Edge s D E Q y v))

def Answers (D E S P c i : M) :=
  (On s D E S i → ∃ y, Pt s c i y) ∧
  (On s D E P i → ∃ x, Pt s c x i) ∧
  (∃ Q, s.mem Q D ∧ Rel s c i Q) ∧ (∃ R, s.mem R D ∧ Rel s c R i)

def Strategy (D E S P W : M) :=
  (∃ b, s.mem b W) ∧
  (∀ b, s.mem b W → Valid s D E S P b) ∧
  ∀ b i, s.mem b W → s.mem i D →
    ∃ c, s.mem c W ∧ Sub s b c ∧ Answers s D E S P c i

def Passage :=
  ∀ N D E S P W, Omega s N → (∀ x, s.mem x D → s.mem x N) →
    Strategy s D E S P W → ∃ f, Link s D E S P f

def Along (N r b : M) := ∃ i, s.mem i N ∧ Graph s r i b

def Trace (N D E S P r : M) :=
  (∀ b, Along s N r b → Valid s D E S P b) ∧
  (∀ b c, Along s N r b → Along s N r c → ∃ d, Along s N r d ∧ Sub s b d ∧ Sub s c d) ∧
  (∀ i, s.mem i D → ∃ b, Along s N r b ∧ Answers s D E S P b i)

variable {s} {N D E S P r W : M}

theorem takeUnion (h : Models s) (t : Trace s N D E S P r) :
    ∃ f, Link s D E S P f := by
  obtain ⟨L,hl⟩ := product h D D
  obtain ⟨f,hf⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z L ∧
      ∃ b, Along s N r b ∧ s.mem (s.pair s.zero z) b := by separate_fo h
  have read (b x y) (hb : Along s N r b) (e : Pt s b x y) :
      Match s D E S P f x y := by
    obtain ⟨hx,hy⟩ := (t.1 _ hb).1 _ _ e
    exact ⟨hx,hy,(hf _).mpr ⟨(hl _).mpr ⟨x,y,hx.1,hy.1,rfl⟩,b,hb,e⟩⟩
  have tr (b R Q) (hb : Along s N r b) (m : Rel s b R Q) :
      Tracks s D E S P f R Q := by
    intro x u y v a c
    obtain ⟨i,hi,mi⟩ := ((hf _).mp a.2.2).2
    obtain ⟨j,hj,mj⟩ := ((hf _).mp c.2.2).2
    obtain ⟨k,hk,bi,ii⟩ := t.2.1 _ _ hb hi
    obtain ⟨l,hl',ki,ji⟩ := t.2.1 _ _ hk hj
    exact (t.1 _ hl').2.2 R Q x u y v (ki _ (bi _ m)) (ki _ (ii _ mi)) (ji _ mj)
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb,a⟩ := t.2.2 _ hx.1
    obtain ⟨y,e⟩ := a.1 hx
    exact ⟨y,(read b x y hb e).2⟩
  · intro y hy
    obtain ⟨b,hb,a⟩ := t.2.2 _ hy.1
    obtain ⟨x,e⟩ := a.2.1 hy
    have m := read b x y hb e
    exact ⟨x,m.1,m.2.2⟩
  · intro x u y v a c
    obtain ⟨i,hi,mi⟩ := ((hf _).mp a.2.2).2
    obtain ⟨j,hj,mj⟩ := ((hf _).mp c.2.2).2
    obtain ⟨k,hk,ik,jk⟩ := t.2.1 _ _ hi hj
    exact (t.1 _ hk).2.1 x u y v (ik _ mi) (jk _ mj)
  · intro R hR
    obtain ⟨b,hb,a⟩ := t.2.2 R hR
    obtain ⟨Q,hQ,m⟩ := a.2.2.1
    exact ⟨Q,hQ,tr b R Q hb m⟩
  · intro Q hQ
    obtain ⟨b,hb,a⟩ := t.2.2 Q hQ
    obtain ⟨R,hR,m⟩ := a.2.2.2
    exact ⟨R,hR,tr b R Q hb m⟩

end ZF.Play

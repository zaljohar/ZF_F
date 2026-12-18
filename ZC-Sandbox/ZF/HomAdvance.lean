import ZF.HomReply

/-!
# Advancing both frontiers

On the source side the newly matched vertices are all older than the
next source frontier. On the target side, if an unmatched vertex is
older than a new image it cannot be a neighbour of that image, since
the image only named vertices that were already matched.
-/
namespace ZF.Hom
open Stage Window Ray Codes
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
variable {M : Type} {s : Str M} {N C H W T E K R n m f x y u v i j k g F : M}

theorem above (h : Models s) (hn : Omega s N) (ni : s.mem i N) (nj : s.mem j N) :
    ∃ k, s.mem k N ∧ s.mem i k ∧ s.mem j k := by
  rcases compareNum h ((hn i).mp ni) ((hn j).mp nj) with le|lt
  · obtain ⟨u,hu⟩ := h.adjoin i i
    exact ⟨u,(hn _).mpr (succNum h ((hn i).mp ni) hu),succMem hu,promote hu le⟩
  · obtain ⟨u,hu⟩ := h.adjoin j j
    exact ⟨u,(hn _).mpr (succNum h ((hn j).mp nj) hu),promote hu (.inr lt),succMem hu⟩

theorem New.bound (a : New s C W T E R n k f g) (h : Models s) (hn : Omega s N)
    (t : Table s N C H W T) (nn : s.mem n N) (nk : s.mem k N)
    (bd : Before s T f k) (join : Join s f g F) : Bounded s N T F := by
  obtain ⟨l,nl,kl,il⟩ := above h hn nk nn
  have tr := (numGood h ((hn _).mp nl)).1
  refine ⟨l,nl,?_⟩
  intro x y i c b X j d q Y xy nx ny
  rcases (join _).mp xy with p|p
  · obtain ⟨ik,jk⟩ := bd _ _ _ _ _ _ _ _ _ _ p nx ny
    exact ⟨tr _ _ kl ik,tr _ _ kl jk⟩
  · rw [a.left t p nx,a.right t p ny]
    exact ⟨il,kl⟩

theorem New.sparseLeft (a : New s C W T E R n k f g) (h : Models s)
    (hn : Omega s N) (t : Table s N C H W T) (edges : Edges s T K E)
    (old : Sparse s T E n (Graph s f)) (next : Succ s n m) (join : Join s f g F) :
    Sparse s T E m (Graph s F) := by
  intro z i c b X nz le free
  have lt := strip (numGood h ((hn _).mp (t.spec nz).1)).1 le (succMem next)
  obtain ⟨L,fl,left⟩ := old _ _ _ _ _ nz (.inr lt)
    (fun ⟨y,p⟩ => free ⟨y,(join _).mpr (.inl p)⟩)
  obtain ⟨U,hu⟩ := h.binUnion L X
  refine ⟨U,joinFin h fl (t.spec nz).2.2.2.1 hu,?_⟩
  intro u v uv zu
  apply (hu u).mpr
  rcases (join _).mp uv with p|p
  · exact .inl (left _ _ p zu)
  · obtain ⟨_,_,_,_,nu,_⟩ := (a.2.1 _ _ p).1.1
    exact .inr ((edges.older h hn t nz nu lt).mp zu).2

theorem New.sparseRight (a : New s C W T E R n k f g) (h : Models s)
    (_hn : Omega s N) (t : Table s N C H W T) (edges : Edges s T K E)
    (sym : Symmetric s E) (old : Sparse s T E j (fun y x => Graph s f x y))
    (join : Join s f g F) : Sparse s T E j (fun y x => Graph s F x y) := by
  intro z i c b X nz le free
  obtain ⟨L,fl,right⟩ := old _ _ _ _ _ nz le
    (fun ⟨y,p⟩ => free ⟨y,(join _).mpr (.inl p)⟩)
  obtain ⟨U,hu⟩ := h.binUnion L X
  refine ⟨U,joinFin h fl (t.spec nz).2.2.2.1 hu,?_⟩
  intro v u uv zv
  apply (hu v).mpr
  rcases (join _).mp uv with p|p
  · exact .inl (right _ _ p zv)
  · obtain ⟨_,_,⟨_,_,nv⟩,_,extra⟩ := a.2.1 u v p
    rcases ((edges.contact h t nz nv).mp zv).2 with ⟨_,e⟩|⟨ik,_⟩
    · exact .inr e
    · obtain ⟨w,wz⟩ := extra _ _ _ _ _ nz ik (sym _ _ zv)
      exact (free ⟨w,(join _).mpr (.inl wz)⟩).elim

theorem advance (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (compat : Compatible s K R) (part : Part s N W T E R n j f)
    (nn : s.mem n N) (succ : Succ s n m) :
    ∃ F, Part s N W T E R m j F ∧ Sub s f F ∧ CoversAt s C T R n F := by
  obtain ⟨_,t,edges,sym,_⟩ := law
  obtain ⟨b,nb,bd⟩ := part.2.1
  obtain ⟨q,a⟩ := pick h hn t edges compat part nb bd
  obtain ⟨L,join⟩ := h.binUnion f q
  refine ⟨L,⟨a.combined part.1 h t edges sym bd join,a.bound h hn t nn nb bd join,
    a.sparseLeft h hn t edges part.2.2.1 succ join,
    a.sparseRight h hn t edges sym part.2.2.2 join⟩,
    fun _ e => (join _).mpr (.inl e),?_⟩
  intro x c b X d nx cd r
  by_cases old : ∃ y, Graph s f x y
  · obtain ⟨y,xy⟩ := old
    exact ⟨y,(join _).mpr (.inl xy)⟩
  · obtain ⟨y,xy⟩ := a.2.2.2 _ ⟨⟨c,b,X,d,nx,cd,r⟩,old⟩
    exact ⟨y,(join _).mpr (.inr xy)⟩

theorem both (h : Models s) (hn : Omega s N) (law : LocalLaws s N C K H W T E)
    (rr : Pairs s C R) (compat : Compatible s K R)
    (part : Part s N W T E R n n f) (nn : s.mem n N) (succ : Succ s n m) :
    ∃ F, Part s N W T E R m m F ∧ Sub s f F ∧ CoversBoth s C T R n F := by
  obtain ⟨a,pa,fa,ca⟩ := advance h hn law compat part nn succ
  obtain ⟨q,_,rq⟩ := reverse h rr
  obtain ⟨b,pb,ab⟩ := reverse h pa.1.1
  obtain ⟨d,pd,bd,cd⟩ := advance h hn law (compat.flip rq) (pa.flip rq pb ab) nn succ
  obtain ⟨e,pe,de⟩ := reverse h pd.1.1
  have sub : Sub s a e := by
    intro z hz
    obtain ⟨x,y,_,_,rfl⟩ := pa.1.1 _ hz
    exact (de _ _).mpr (bd _ ((ab _ _).mpr hz))
  refine ⟨e,pd.flip rq.symm pe de,fun z hz => sub z (fa _ hz),?_,?_⟩
  · intro x c b X j nx cj g
    obtain ⟨y,xy⟩ := ca _ _ _ _ _ nx cj g
    exact ⟨y,sub _ xy⟩
  · intro y c b X j ny cj g
    obtain ⟨x,yx⟩ := cd _ _ _ _ _ ny cj ((rq _ _).mpr g)
    exact ⟨x,(de _ _).mpr yx⟩

end ZF.Hom

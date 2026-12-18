import ZF.LiftAlgebra

/-!
# Identity, singleton images and preimages

The complement of the product of overlap with disjointness is the
diagonal. Distinct sets admit a witness containing just one point of
their symmetric difference. We filter by genuine pair objects before
performing unions, so no member of a graph code outside the pair sort
can affect a unary trace.
-/
namespace ZF.Code.Lift
open Stage Inc
variable {M : Type} {s : Str M} {u r a b x y z p q : M}
variable {P Q : M → Prop} {R T : M → M → Prop}
variable (w : Basis s u r)

theorem pair_single (hx : Single s u r x a) : Pair s u r x x a :=
  fun _ ht => (hx _ ht).trans ⟨Or.inl,fun e => e.elim id id⟩

theorem overlap_left (hx : s.mem x u) (ha : Single s u r x a) :
    Overlap s u r a y ↔ Graph s r x y := by
  refine ⟨?_,fun e => ⟨x,hx,(ha _ hx).mpr rfl,e⟩⟩
  rintro ⟨t,ht,g,e⟩
  exact (ha _ ht).mp g ▸ e

theorem overlap_flip (e : Overlap s u r x y) : Overlap s u r y x := by
  obtain ⟨t,ht,f,g⟩ := e
  exact ⟨t,ht,g,f⟩

include w
theorem diagonal : Binary s u r Eq := by
  have O := overlap w
  refine binary_iff (bcompl w (prod w O (bcompl w O))) ?_
  intro x y hx hy
  constructor
  · intro no
    apply ext w hx hy
    intro t ht
    obtain ⟨a,ha,g⟩ := single w ht
    constructor
    · intro m
      apply Classical.byContradiction
      intro bad
      exact no ⟨a,ha,.inl ⟨overlap_flip ((overlap_left ht g).mpr m),
        fun ov => bad ((overlap_left ht g).mp ov)⟩⟩
    · intro m
      apply Classical.byContradiction
      intro bad
      exact no ⟨a,ha,.inr ⟨overlap_flip ((overlap_left ht g).mpr m),
        fun ov => bad ((overlap_left ht g).mp ov)⟩⟩
  · rintro rfl ⟨t,_,⟨ov,dis⟩|⟨ov,dis⟩⟩ <;> exact dis (overlap_flip ov)

theorem raw_product (hR : Binary s u r R) (hT : Binary s u r T) :
    Unary s u r (fun p => ∃ x y z, s.mem x u ∧ s.mem y u ∧ s.mem z u ∧
      Pair s u r x z p ∧ R x y ∧ T y z) := by
  obtain ⟨A,hA,a⟩ := hR
  obtain ⟨B,hB,b⟩ := hT
  obtain ⟨d,hd,k⟩ := w.2.2.2.2.2.2.1 _ _ hA hB
  refine ⟨d,hd,fun p hp => (k _ hp).trans ?_⟩
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,q,f,g⟩
    exact ⟨x,y,z,hx,hy,hz,q,(a _ _ hx hy).mp f,(b _ _ hy hz).mp g⟩
  · rintro ⟨x,y,z,hx,hy,hz,q,f,g⟩
    exact ⟨x,y,z,hx,hy,hz,q,(a _ _ hx hy).mpr f,(b _ _ hy hz).mpr g⟩

theorem singles : Unary s u r (IsSingle s u r) := by
  refine unary_iff (raw_product w (diagonal w) (diagonal w)) ?_
  intro p hp
  constructor
  · rintro ⟨x,y,z,hx,_,_,t,rfl,rfl⟩
    exact ⟨x,hx,fun _ hn => (t _ hn).trans (by simp)⟩
  · rintro ⟨x,hx,t⟩
    exact ⟨x,x,x,hx,hx,hx,pair_single t,rfl,rfl⟩

theorem flatten (hp : Unary s u r P) :
    Unary s u r (fun t => ∃ y, s.mem y u ∧ P y ∧ Graph s r t y) := by
  obtain ⟨A,hA,a⟩ := hp
  obtain ⟨d,hd,k⟩ := w.2.2.2.2.2.1 _ hA
  refine ⟨d,hd,fun _ ht => (k _ ht).trans ?_⟩
  apply exists_congr
  intro y
  exact and_congr_right (fun hy => and_congr (a _ hy) Iff.rfl)

theorem domain (hR : Binary s u r R) :
    Unary s u r (fun x => ∃ y, s.mem y u ∧ R x y) := by
  refine unary_iff (flatten w (raw_product w hR (diagonal w))) ?_
  intro x hx
  constructor
  · rintro ⟨p,_,⟨a,b,c,ha,hb,_,pab,rab,rfl⟩,xp⟩
    rcases (pab x hx).mp xp with rfl|rfl
    · exact ⟨b,hb,rab⟩
    · exact ⟨a,ha,symm hR ha hb rab⟩
  · rintro ⟨y,hy,rxy⟩
    obtain ⟨p,hp,q⟩ := pair w hx hy
    exact ⟨p,hp,⟨x,y,y,hx,hy,hy,q,rxy,rfl⟩,(q _ hx).mpr (.inl rfl)⟩

theorem neighborhood (ha : s.mem a u) : Unary s u r (fun x => Overlap s u r x a) := by
  obtain ⟨U,hU,v⟩ := single w ha
  obtain ⟨V,hV,v'⟩ := single w hU
  have B : Binary s u r (fun x y => x=a ∧ y=a) := by
    refine ⟨V,hV,?_⟩
    intro x y hx hy
    refine ⟨?_,?_⟩
    · rintro ⟨p,hp,pV,q⟩
      obtain rfl := (v' _ hp).mp pV
      exact ⟨(v _ hx).mp ((q _ hx).mpr (.inl rfl)),(v _ hy).mp ((q _ hy).mpr (.inr rfl))⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨U,hU,(v' _ hU).mpr rfl,pair_single v⟩
  refine unary_iff (domain w (prod w (overlap w) B)) ?_
  intro x hx
  constructor
  · rintro ⟨y,hy,z,hz,⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩⟩
    · exact t
    · obtain ⟨v,hv,_,vz⟩ := t
      exact ⟨v,hv,vz,vz⟩
  · intro t
    exact ⟨a,ha,a,ha,.inl ⟨t,rfl,rfl⟩⟩

theorem singleton_image (hp : Unary s u r P) :
    Unary s u r (fun a => ∃ x, s.mem x u ∧ Single s u r x a ∧ P x) := by
  obtain ⟨A,hA,p⟩ := hp
  refine unary_iff (meet w (singles w) (neighborhood w hA)) ?_
  intro a _
  constructor
  · rintro ⟨⟨x,hx,v⟩,ov⟩
    exact ⟨x,hx,v,(p _ hx).mp ((overlap_left hx v).mp ov)⟩
  · rintro ⟨x,hx,v,hpx⟩
    exact ⟨⟨x,hx,v⟩,(overlap_left hx v).mpr ((p _ hx).mpr hpx)⟩

theorem singleton_preimage (hp : Unary s u r P) :
    Unary s u r (fun x => ∃ a, s.mem a u ∧ Single s u r x a ∧ P a) := by
  refine unary_iff (flatten w (meet w (singles w) hp)) ?_
  intro x hx
  constructor
  · rintro ⟨a,ha,⟨⟨y,hy,t⟩,pa⟩,xa⟩
    obtain rfl := (t x hx).mp xa
    exact ⟨a,ha,t,pa⟩
  · rintro ⟨a,ha,t,pa⟩
    exact ⟨a,ha,⟨⟨x,hx,t⟩,pa⟩,(t _ hx).mpr rfl⟩

end ZF.Code.Lift

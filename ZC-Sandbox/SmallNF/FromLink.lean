import SmallNF.Basic

/-!
Interpret the unordered finite basis on the point sort. The only images
and inverse images we need are diagonals of transported incidence graphs.
No collection of all ambient subsets or principle of Replacement is used.
-/
namespace ZFF.Small
variable {M : Type} {B : Base M} {S P : M}

namespace Link

abbrev Point (B : Base M) (S : M) := {x : M // B.mem x S}

def interpreted (L : Link B S P) : Base (Point B S) :=
  ⟨fun x a => B.mem x.val (L.f a.val)⟩

private theorem pureEdge {n : Nat} {x y : Ctx M n → M} (R : M)
    (hx : Term n x) (hy : Term n y) :
    Pure B n (fun ρ => Edge B R (x ρ) (y ρ)) :=
  .ex (.and (.mem .v0 (.param R)) (.pair (.up hx) (.up hy) .v0))

variable (w : Weak B S P) (L : Link B S P)

private theorem reaches (u : M) (hu : B.mem u P) :
    ∃ x : Point B S, L.f x.val = u := by
  obtain ⟨x,hx,e⟩ := L.onto u hu
  exact ⟨⟨x,hx⟩,e⟩

include w

private theorem within (a : Point B S) : Sub B (L.f a.val) S :=
  w.sub _ (L.range _ a.property)

/-- Translate a pure unary condition on points to an interpreted set. -/
private theorem collect (φ : M → Prop) (hp : Pure B 1 (fun ρ => φ ρ.1)) :
    ∃ d, ∀ x, L.interpreted.mem x d ↔ φ x.val := by
  obtain ⟨u,hu,h⟩ := w.sep φ hp
  obtain ⟨d,hd⟩ := reaches L u hu
  refine ⟨d, fun x => ?_⟩
  change B.mem x.val (L.f d.val) ↔ _
  rw [hd]
  exact (h _).trans (and_iff_right x.property)

/-- Translate a pure unary condition on extensions by transporting loops.
The extra variable in the purity hypothesis is unused. -/
private theorem pull (φ : M → Prop) (hp : Pure B 2 (fun ρ => φ ρ.1)) :
    ∃ d, ∀ x, L.interpreted.mem x d ↔ φ (L.f x.val) := by
  obtain ⟨Q,hQ⟩ := w.graphs P (.inr rfl) (fun _ y => φ y) hp
  obtain ⟨R,hR⟩ := L.backward Q
  obtain ⟨d,hd⟩ := collect w L (fun x => Edge B R x x) (pureEdge R .v0 .v0)
  refine ⟨d, fun x => ?_⟩
  have hx := L.range _ x.property
  exact (hd x).trans ((hR _ _ x.property x.property).trans
    ((hQ _ _ hx hx).trans ⟨fun h => h.elim id id, Or.inl⟩))

/-- An interpreted set determines a graph on extensions whose diagonal
is precisely the family of extensions of the members of that set. -/
private theorem loops (a : Point B S) :
    ∃ Q, ∀ x : Point B S, Edge B Q (L.f x.val) (L.f x.val) ↔ L.interpreted.mem x a := by
  obtain ⟨R,hR⟩ := w.graphs S (.inl rfl) (fun _ y => B.mem y (L.f a.val))
    (.mem .v0 (.param _))
  obtain ⟨Q,hQ⟩ := L.forward R
  refine ⟨Q, fun x => ?_⟩
  exact (hQ _ _ x.property x.property).trans ((hR _ _ x.property x.property).trans ⟨fun h => h.elim id id, Or.inl⟩)

private theorem pairMatch (x y p : Point B S) :
    Pair L.interpreted x y p ↔ Pair B x.val y.val (L.f p.val) := by
  constructor
  · intro h z
    constructor
    · intro hz
      let t : Point B S := ⟨z, within w L p _ hz⟩
      exact ((h t).mp hz).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h z
    exact (h z.val).trans ⟨fun e => e.imp Subtype.ext Subtype.ext,
      fun e => e.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

private def readPair (B : Base M) (P Q x y : M) : Prop :=
  ∃ u, B.mem u P ∧ Edge B Q u u ∧ Pair B x y u

omit w in
private theorem pureRead {n : Nat} {x y : Ctx M n → M} (Q : M)
    (hx : Term n x) (hy : Term n y) :
    Pure B n (fun ρ => readPair B P Q (x ρ) (y ρ)) :=
  .ex (.and (.mem .v0 (.param P))
    (.and (pureEdge Q .v0 .v0) (.pair (.up hx) (.up hy) .v0)))

private theorem pairTrace (a : Point B S) :
    ∃ Q, ∀ x y : Point B S, Edge L.interpreted a x y ↔ readPair B P Q x.val y.val := by
  obtain ⟨Q,hQ⟩ := loops w L a
  refine ⟨Q, fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨_,L.range _ p.property,(hQ p).mpr hp,(pairMatch w L x y p).mp e⟩
  · rintro ⟨u,hu,hh,e⟩
    obtain ⟨p,rfl⟩ := reaches L u hu
    exact ⟨p,(hQ p).mp hh,(pairMatch w L x y p).mpr e⟩

private theorem unions (a : Point B S) :
    ∃ d, ∀ x, L.interpreted.mem x d ↔ ∃ y,
      L.interpreted.mem y a ∧ L.interpreted.mem x y := by
  obtain ⟨Q,hQ⟩ := loops w L a
  obtain ⟨d,hd⟩ := collect w L (fun x => ∃ u, B.mem u P ∧ Edge B Q u u ∧ B.mem x u)
    (.ex (.and (.mem .v0 (.param P)) (.and (pureEdge Q .v0 .v0) (.mem .v1 .v0))))
  refine ⟨d, fun x => (hd x).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,hh,hx⟩
    obtain ⟨y,rfl⟩ := reaches L u hu
    exact ⟨y,(hQ y).mp hh,hx⟩
  · rintro ⟨y,hy,hx⟩
    exact ⟨_,L.range _ y.property,(hQ y).mpr hy,hx⟩

private theorem compose (a b : Point B S) :
    ∃ d, ∀ p, L.interpreted.mem p d ↔ ∃ x y z,
      Pair L.interpreted x z p ∧ Edge L.interpreted a x y ∧ Edge L.interpreted b y z := by
  obtain ⟨Q,hQ⟩ := pairTrace w L a
  obtain ⟨R,hR⟩ := pairTrace w L b
  let φ := fun p => ∃ x y z, B.mem x S ∧ B.mem y S ∧ B.mem z S ∧
      Pair B x z p ∧ readPair B P Q x y ∧ readPair B P R y z
  have pure : Pure B 2 (fun ρ => φ ρ.1) :=
    .ex (.ex (.ex (.and (.mem .v2 (.param S)) (.and (.mem .v1 (.param S))
      (.and (.mem .v0 (.param S)) (.and (.pair .v2 .v0 .v3)
        (.and (pureRead Q .v2 .v1) (pureRead R .v1 .v0))))))))
  obtain ⟨d,hd⟩ := pull w L φ pure
  refine ⟨d,fun p => (hd p).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,y,z,hx,hy,hz,pair,q,r⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,(pairMatch w L _ _ p).mpr pair,
      (hQ _ _).mpr q,(hR _ _).mpr r⟩
  · rintro ⟨x,y,z,pair,q,r⟩
    exact ⟨x.val,y.val,z.val,x.property,y.property,z.property,
      (pairMatch w L _ _ p).mp pair,(hQ _ _).mp q,(hR _ _).mp r⟩

private theorem intersection :
    ∃ d, ∀ p, L.interpreted.mem p d ↔ ∃ x y,
      Pair L.interpreted x y p ∧ Overlap L.interpreted x y := by
  obtain ⟨Q,hQ⟩ := w.graphs P (.inr rfl) (Overlap B) (.overlap .v1 .v0)
  obtain ⟨R,hR⟩ := L.backward Q
  have read (x y : Point B S) : Edge B R x.val y.val ↔ Overlap L.interpreted x y := by
    apply (hR _ _ x.property y.property).trans
    apply (hQ _ _ (L.range _ x.property) (L.range _ y.property)).trans
    constructor
    · rintro (⟨z,hx,hy⟩ | ⟨z,hy,hx⟩)
      · exact ⟨⟨z,within w L x _ hx⟩,hx,hy⟩
      · exact ⟨⟨z,within w L x _ hx⟩,hx,hy⟩
    · rintro ⟨z,hx,hy⟩
      exact .inl ⟨z.val,hx,hy⟩
  obtain ⟨d,hd⟩ := pull w L (fun p => ∃ x y, B.mem x S ∧ B.mem y S ∧
      Pair B x y p ∧ Edge B R x y)
    (.ex (.ex (.and (.mem .v1 (.param S)) (.and (.mem .v0 (.param S))
      (.and (.pair .v1 .v0 .v2) (pureEdge R .v1 .v0))))))
  refine ⟨d,fun p => (hd p).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,y,hx,hy,e,r⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,(pairMatch w L _ _ p).mpr e,(read _ _).mp r⟩
  · rintro ⟨x,y,e,r⟩
    exact ⟨x.val,y.val,x.property,y.property,(pairMatch w L _ _ p).mp e,(read _ _).mpr r⟩

theorem basis : Basis L.interpreted where
  inhabited := by
    obtain ⟨x,hx⟩ := w.inhabited
    exact ⟨⟨x,hx⟩⟩
  ext a b h := by
    apply Subtype.ext
    apply L.inject _ _ a.property b.property
    apply w.ext _ _ (L.range _ a.property) (L.range _ b.property)
    intro x
    exact ⟨fun hx => (h ⟨x,within w L a _ hx⟩).mp hx,
           fun hx => (h ⟨x,within w L b _ hx⟩).mpr hx⟩
  sheffer a b := collect w L (fun x => ¬B.mem x (L.f a.val) ∨ ¬B.mem x (L.f b.val))
    (.or (.neg (.mem .v0 (.param _))) (.neg (.mem .v0 (.param _))))
  singleton a := by
    obtain ⟨d,hd⟩ := collect w L (fun x => x = a.val) (.eq .v0 (.param _))
    exact ⟨d,fun x => (hd x).trans ⟨Subtype.ext,congrArg Subtype.val⟩⟩
  union := unions w L
  compose := compose w L
  intersection := intersection w L

end Link

theorem fromLink {M : Type} {B : Base M} {S P : M} (w : Weak B S P) (L : Link B S P) :
    ∃ (X : Type) (E : Base X), Basis E :=
  ⟨Link.Point B S,L.interpreted,Link.basis w L⟩

end ZFF.Small

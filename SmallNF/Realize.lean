import ZFF.Lower
import SmallNF.Read
import SmallNF.LogicalSupport

/-!
Realize the definability schemes directly on the tagged graph structure.
All formula parameters have finite supports. Thus the trace of a unary
formula, and the symmetrized trace of a binary formula, are available.
-/
namespace ZFF.Small
variable {a : Nat} {h : Nat → Nat}

theorem moves (g : Ray.G) (x y : D a h) :
    (base a h).mem (move g x) (move g y) ↔ (base a h).mem x y := by
  have lo (u v : Ray.X a h) :
      (Ray.action a h).point g u = (Ray.action a h).point g v ↔ u = v := by
    refine ⟨fun e => D.atom.inj (move_inj g (a:=a) (h:=h) ?_), congrArg _⟩
    exact congrArg D.atom e
  have hi (u v : (Ray.action a h).Supported) :
      (Ray.action a h).moveSubset g u = (Ray.action a h).moveSubset g v ↔ u = v := by
    refine ⟨fun e => D.upper.inj (move_inj g (a:=a) (h:=h) ?_), congrArg _⟩
    exact congrArg D.upper e
  cases x <;> cases y <;> simp [base,incid,lo,hi]

private theorem symLo (φ : D a h → D a h → Prop)
    (hp : Pure (base a h) 2 (fun ρ => φ ρ.2.1 ρ.1)) :
    ∃ R : (Ray.frame a h).Graph, ∀ x y, R.val x y ↔
      φ (.atom x) (.atom y) ∨ φ (.atom y) (.atom x) := by
  obtain ⟨E,s⟩ := pure2 (base a h) move move_inj move_onto moves support φ hp
  refine ⟨⟨fun x y => φ (.atom x) (.atom y) ∨ φ (.atom y) (.atom x),
    fun _ _ => or_comm, E, ?_⟩,fun _ _ => Iff.rfl⟩
  exact fun g hg x y => or_congr (s g hg (.atom x) (.atom y)) (s g hg (.atom y) (.atom x))

private theorem symHi (φ : D a h → D a h → Prop)
    (hp : Pure (base a h) 2 (fun ρ => φ ρ.2.1 ρ.1)) :
    ∃ R : (Ray.nextFrame a h).Graph, ∀ x y, R.val x y ↔
      φ (.upper x) (.upper y) ∨ φ (.upper y) (.upper x) := by
  obtain ⟨E,s⟩ := pure2 (base a h) move move_inj move_onto moves support φ hp
  refine ⟨⟨fun x y => φ (.upper x) (.upper y) ∨ φ (.upper y) (.upper x),
    fun _ _ => or_comm, E, ?_⟩,fun _ _ => Iff.rfl⟩
  exact fun g hg x y => or_congr (s g hg (.upper x) (.upper y)) (s g hg (.upper y) (.upper x))

theorem weak (a : Nat) (h : Nat → Nat) : Weak (base a h) .s .p where
  inhabited := ⟨.atom ⟨Graph.Record.single (fun _ => True) [],
    Graph.Record.valid_single (Ray.region h) _ [] (by simp)⟩, trivial⟩
  ext := by
    intro u v hu hv eq
    obtain ⟨u,rfl⟩ := higher hu
    obtain ⟨v,rfl⟩ := higher hv
    exact congrArg D.upper (Subtype.ext (funext fun x => propext (eq (.atom x))))
  sub := by
    intro u hu
    obtain ⟨u,rfl⟩ := higher hu
    intro x
    cases x <;> simp [base,incid]
  sep := by
    intro φ hp
    obtain ⟨E,s⟩ := pure1 (base a h) move move_inj move_onto moves support φ hp
    let R : (Ray.action a h).Supported := ⟨fun x => φ (.atom x), E, fun g hg x => s g hg (.atom x)⟩
    refine ⟨.upper R,trivial,?_⟩
    intro x
    cases x <;> simp [base,incid,R]
  graphs := by
    rintro T (rfl|rfl) φ hp
    · obtain ⟨R,r⟩ := symLo φ hp
      refine ⟨.loRel R, ?_⟩
      intro x y hx hy
      obtain ⟨x,rfl⟩ := lower hx
      obtain ⟨y,rfl⟩ := lower hy
      exact (loRead R x y).trans (r x y)
    · obtain ⟨R,r⟩ := symHi φ hp
      refine ⟨.hiRel R, ?_⟩
      intro x y hx hy
      obtain ⟨x,rfl⟩ := higher hx
      obtain ⟨y,rfl⟩ := higher hy
      exact (hiRead R x y).trans (r x y)

private theorem edgeSym {M : Type} {B : Base M} {Q x y : M} :
    (Edge B Q x y ∨ Edge B Q y x) ↔ Edge B Q x y := by
  refine ⟨?_, Or.inl⟩
  rintro (e|⟨p,hp,hpair⟩)
  · exact e
  · exact ⟨p,hp,fun w => (hpair w).trans or_comm⟩

def lowTransport (a : Nat) (h : Nat → Nat) :
    EF.Transport (Ray.frame a h) (EF.arena (base a h) .s) where
  f x := ⟨.atom x,trivial⟩
  inject := fun _ _ e => D.atom.inj (congrArg Subtype.val e)
  onto := by
    intro z
    obtain ⟨x,hx⟩ := lower z.property
    exact ⟨x,Subtype.ext hx.symm⟩
  forward R := ⟨.loRel R,fun x y => (loRead R x y).symm⟩
  backward Q := by
    obtain ⟨R,s⟩ := symLo (fun x y => Edge (base a h) Q x y)
      (.ex (.and (.mem .v0 (.param Q)) (.pair .v2 .v1 .v0)))
    exact ⟨R,fun x y => (s x y).trans edgeSym⟩

def highTransport (a : Nat) (h : Nat → Nat) :
    EF.Transport (Ray.nextFrame a h) (EF.arena (base a h) .p) where
  f x := ⟨.upper x,trivial⟩
  inject := fun _ _ e => D.upper.inj (congrArg Subtype.val e)
  onto := by
    intro z
    obtain ⟨x,hx⟩ := higher z.property
    exact ⟨x,Subtype.ext hx.symm⟩
  forward R := ⟨.hiRel R,fun x y => (hiRead R x y).symm⟩
  backward Q := by
    obtain ⟨R,s⟩ := symHi (fun x y => Edge (base a h) Q x y)
      (.ex (.and (.mem .v0 (.param Q)) (.pair .v2 .v1 .v0)))
    exact ⟨R,fun x y => (s x y).trans edgeSym⟩

end ZFF.Small

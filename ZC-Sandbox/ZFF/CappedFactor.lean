import ZFF.Capped
import ZFF.RecordMatch
import SmallNF.Finite

/-!
# A single bounded tagged factor

The following realization specializes the tagged carrier, logical support,
and two transports of SmallNF to one finite table. It imports only the
theory of finite comparisons, without the all-rays construction.
-/

namespace ZFF.Capped.Tagged
open ZFF.Small
variable [T0 : Tower]

inductive D (a : Nat) (h : Nat → Nat) where
 | atom (x : Capped.X a h)
 | upper (y : (Capped.action a h).Supported)
 | loPair (x y : Capped.X a h)
 | hiPair (x y : (Capped.action a h).Supported)
 | loRel (R : (Capped.frame a h).Graph)
 | hiRel (Q : (Capped.nextFrame a h).Graph)
 | s
 | p

variable {a : Nat} {h : Nat → Nat}

open Universal

private theorem shift_ok {X : Type} (act : Capped.G → X → X)
    (mul : ∀ g k x, act (Auto.mul g k) x = act g (act k x))
    (left : ∀ g x, act (Auto.inv g) (act g x) = x)
    (g : Capped.G) (R : X → X → Prop)
    (hr : Graph.SupportedGraph (fun (j : Capped.G) => j.toFun) act R) :
    Graph.SupportedGraph (fun (j : Capped.G) => j.toFun) act
      (fun x y => R (act (Auto.inv g) x) (act (Auto.inv g) y)) := by
  obtain ⟨sym,E,he⟩ := hr
  refine ⟨fun _ _ => sym _ _, E.map g.toFun, ?_⟩
  intro j hj x y
  have fix : ∀ v ∈ E, (Auto.mul (Auto.inv g) (Auto.mul j g)).toFun v = v := by
    intro v hv
    change g.invFun (j.toFun (g.toFun v)) = v
    exact (congrArg g.invFun (hj _ (List.mem_map.mpr ⟨v,hv,rfl⟩))).trans (g.left v)
  have eq := he _ fix (act (Auto.inv g) x) (act (Auto.inv g) y)
  have right (u : X) : act g (act (Auto.inv g) u) = u := left (Auto.inv g) u
  simpa only [mul, right] using eq

private theorem upper_mul (g k : Capped.G) (R : (Capped.action a h).Supported) :
    (Capped.action a h).moveSubset (Auto.mul g k) R =
      (Capped.action a h).moveSubset g ((Capped.action a h).moveSubset k R) := by
  apply Subtype.ext
  funext x
  exact congrArg R.val ((Capped.action a h).point_mul (Auto.inv k) (Auto.inv g) x)

def shiftLo (g : Capped.G) (R : (Capped.frame a h).Graph) : (Capped.frame a h).Graph :=
  ⟨_,shift_ok (Capped.action a h).point (Capped.action a h).point_mul
    (Capped.action a h).point_left g R.val R.property⟩

def shiftHi (g : Capped.G) (R : (Capped.nextFrame a h).Graph) : (Capped.nextFrame a h).Graph :=
  ⟨_,shift_ok (Capped.action a h).moveSubset upper_mul
    (Capped.action a h).moveSubset_inverse g R.val R.property⟩

@[simp] theorem upper_apply (g : Capped.G) (R : (Capped.action a h).Supported)
    (x : Capped.X a h) :
    ((Capped.action a h).moveSubset g R).val ((Capped.action a h).point g x) ↔ R.val x := by
  change R.val ((Capped.action a h).point ((Capped.action a h).inv g) ((Capped.action a h).point g x)) ↔ _
  rw [Graph.FreshAction.point_left]

@[simp] theorem shiftLo_apply (g : Capped.G) (R : (Capped.frame a h).Graph)
    (x y : Capped.X a h) :
    (shiftLo g R).val ((Capped.action a h).point g x) ((Capped.action a h).point g y) ↔ R.val x y := by
  change R.val ((Capped.action a h).point ((Capped.action a h).inv g) ((Capped.action a h).point g x))
    ((Capped.action a h).point ((Capped.action a h).inv g) ((Capped.action a h).point g y)) ↔ _
  rw [Graph.FreshAction.point_left, Graph.FreshAction.point_left]

@[simp] theorem shiftHi_apply (g : Capped.G) (R : (Capped.nextFrame a h).Graph)
    (x y : (Capped.action a h).Supported) :
    (shiftHi g R).val ((Capped.action a h).moveSubset g x) ((Capped.action a h).moveSubset g y) ↔ R.val x y := by
  let A := Capped.action a h
  change R.val (A.moveSubset (A.inv g) (A.moveSubset g x))
    (A.moveSubset (A.inv g) (A.moveSubset g y)) ↔ _
  rw [A.moveSubset_inverse, A.moveSubset_inverse]

def move (g : Capped.G) : D a h → D a h
 | .atom x => .atom ((Capped.action a h).point g x)
 | .upper y => .upper ((Capped.action a h).moveSubset g y)
 | .loPair x y => .loPair ((Capped.action a h).point g x) ((Capped.action a h).point g y)
 | .hiPair x y => .hiPair ((Capped.action a h).moveSubset g x) ((Capped.action a h).moveSubset g y)
 | .loRel R => .loRel (shiftLo g R)
 | .hiRel R => .hiRel (shiftHi g R)
 | .s => .s
 | .p => .p

@[simp] theorem move_atom (g : Capped.G) (x : Capped.X a h) :
    move g (.atom x) = .atom ((Capped.action a h).point g x) := rfl
@[simp] theorem move_upper (g : Capped.G) (x : (Capped.action a h).Supported) :
    move g (.upper x) = .upper ((Capped.action a h).moveSubset g x) := rfl
@[simp] theorem move_loPair (g : Capped.G) (x y : Capped.X a h) :
    move g (.loPair x y) = .loPair ((Capped.action a h).point g x) ((Capped.action a h).point g y) := rfl
@[simp] theorem move_hiPair (g : Capped.G) (x y : (Capped.action a h).Supported) :
    move g (.hiPair x y) =
      .hiPair ((Capped.action a h).moveSubset g x) ((Capped.action a h).moveSubset g y) := rfl
@[simp] theorem move_loRel (g : Capped.G) (R : (Capped.frame a h).Graph) :
    move g (.loRel R) = .loRel (shiftLo g R) := rfl
@[simp] theorem move_hiRel (g : Capped.G) (R : (Capped.nextFrame a h).Graph) :
    move g (.hiRel R) = .hiRel (shiftHi g R) := rfl
@[simp] theorem move_s (g : Capped.G) : move g (D.s (a:=a) (h:=h)) = .s := rfl
@[simp] theorem move_p (g : Capped.G) : move g (D.p (a:=a) (h:=h)) = .p := rfl

omit T0 in
private theorem congrArg₂ {X Y : Type} (f : X → X → Y) {a b c d : X}
    (h : a = b) (k : c = d) : f a c = f b d := h ▸ k ▸ rfl

theorem move_left (g : Capped.G) (x : D a h) : move (Auto.inv g) (move g x) = x := by
  have p (x : Capped.X a h) : (Capped.action a h).point (Auto.inv g) ((Capped.action a h).point g x) = x :=
    (Capped.action a h).point_left g x
  have r (x : (Capped.action a h).Supported) :
      (Capped.action a h).moveSubset (Auto.inv g) ((Capped.action a h).moveSubset g x) = x :=
    (Capped.action a h).moveSubset_inverse g x
  cases x with
  | atom x => exact congrArg D.atom (p x)
  | upper x => exact congrArg D.upper (r x)
  | loPair x y => exact congrArg₂ D.loPair (p x) (p y)
  | hiPair x y => exact congrArg₂ D.hiPair (r x) (r y)
  | loRel R =>
    apply congrArg D.loRel
    exact Subtype.ext (funext fun x => funext fun y => propext (shiftLo_apply g R x y))
  | hiRel R =>
    apply congrArg D.hiRel
    exact Subtype.ext (funext fun x => funext fun y => propext (shiftHi_apply g R x y))
  | s | p => rfl

theorem move_inj (g : Capped.G) : Function.Injective (move (a:=a) (h:=h) g) := by
  intro x y e
  exact (move_left g x).symm.trans ((congrArg (move (Auto.inv g)) e).trans (move_left g y))

theorem move_onto (g : Capped.G) : Function.Surjective (move (a:=a) (h:=h) g) :=
  fun x => ⟨move (Auto.inv g) x, move_left (Auto.inv g) x⟩

private theorem inverse_fix {g : Capped.G} {E : List Capped.Vtx} (e : ∀ w ∈ E, g.toFun w = w) :
    ∀ w ∈ E, (Auto.inv g).toFun w = w :=
  fun w hw => (congrArg g.invFun (e w hw)).symm.trans (g.left w)

private theorem atom_support (x : Capped.X a h) : ∃ E : List Capped.Vtx,
    ∀ g : Capped.G, (∀ w ∈ E, g.toFun w = w) → (Capped.action a h).point g x = x := by
  obtain ⟨E,hE,_⟩ := Capped.cover a h x
  exact ⟨E,hE⟩

private theorem upper_support (x : (Capped.action a h).Supported) : ∃ E : List Capped.Vtx,
    ∀ g : Capped.G, (∀ w ∈ E, g.toFun w = w) → (Capped.action a h).moveSubset g x = x := by
  obtain ⟨E,hE⟩ := x.property
  exact ⟨E,fun g e => Subtype.ext (funext fun y => propext (hE (Auto.inv g) (inverse_fix e) y))⟩

theorem support (x : D a h) : ∃ E : List Capped.Vtx,
    ∀ g : Capped.G, (∀ w ∈ E, g.toFun w = w) → move g x = x := by
  cases x with
  | atom x =>
    obtain ⟨E,hE⟩ := atom_support x
    exact ⟨E,fun g hg => congrArg D.atom (hE g hg)⟩
  | upper x =>
    obtain ⟨E,hE⟩ := upper_support x
    exact ⟨E,fun g hg => congrArg D.upper (hE g hg)⟩
  | loPair x y =>
    obtain ⟨E,hE⟩ := atom_support x
    obtain ⟨F,hF⟩ := atom_support y
    exact ⟨E++F,fun g hg => congrArg₂ D.loPair
      (hE g (fun w hw => hg w (List.mem_append.mpr (.inl hw))))
      (hF g (fun w hw => hg w (List.mem_append.mpr (.inr hw))))⟩
  | hiPair x y =>
    obtain ⟨E,hE⟩ := upper_support x
    obtain ⟨F,hF⟩ := upper_support y
    exact ⟨E++F,fun g hg => congrArg₂ D.hiPair
      (hE g (fun w hw => hg w (List.mem_append.mpr (.inl hw))))
      (hF g (fun w hw => hg w (List.mem_append.mpr (.inr hw))))⟩
  | loRel R =>
    obtain ⟨E,hE⟩ := R.property.2
    refine ⟨E,fun g e => congrArg D.loRel ?_⟩
    exact Subtype.ext (funext fun x => funext fun y =>
      propext (hE (Auto.inv g) (inverse_fix e) x y))
  | hiRel R =>
    obtain ⟨E,hE⟩ := R.property.2
    refine ⟨E,fun g e => congrArg D.hiRel ?_⟩
    exact Subtype.ext (funext fun x => funext fun y =>
      propext (hE (Auto.inv g) (inverse_fix e) x y))
  | s | p => exact ⟨[],fun _ _ => rfl⟩

end ZFF.Capped.Tagged

/-!
A finite number of sorts, tagged inside a single domain. Only the upper
points represent subsets of the lower points. No ambient ZF axioms are
imposed on this structure.
-/
namespace ZFF.Capped.Tagged
open ZFF.Small
variable [T0 : Tower]
variable {a : Nat} {h : Nat → Nat}

def incid : D a h → D a h → Prop
  | .atom _, .s => True
  | .upper _, .p => True
  | .atom x, .upper y => y.val x
  | .atom x, .loPair u v => x = u ∨ x = v
  | .upper x, .hiPair u v => x = u ∨ x = v
  | .loPair x y, .loRel R => R.val x y
  | .hiPair x y, .hiRel R => R.val x y
  | _, _ => False

def base (a : Nat) (h : Nat → Nat) : Base (D a h) := ⟨incid⟩

theorem lower {z : D a h} (hz : (base a h).mem z .s) : ∃ x, z = .atom x := by
  cases z <;> simp_all [base,incid]

theorem higher {z : D a h} (hz : (base a h).mem z .p) : ∃ x, z = .upper x := by
  cases z <;> simp_all [base,incid]

omit T0 in
private theorem swap {X : Type} {x y u v : X}
    (l : x = u ∨ x = v) (r : y = u ∨ y = v)
    (i : u = x ∨ u = y) (j : v = x ∨ v = y) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases l with e|e <;> rcases r with g|g
  · cases j with
    | inl h => exact .inr ⟨h.symm,g⟩
    | inr h => exact .inl ⟨e,h.symm⟩
  · exact .inl ⟨e,g⟩
  · exact .inr ⟨e,g⟩
  · cases i with
    | inl h => exact .inl ⟨h.symm,g⟩
    | inr h => exact .inr ⟨e,h.symm⟩

theorem loRead (R : (Capped.frame a h).Graph) (x y : Capped.X a h) :
    Edge (base a h) (.loRel R) (.atom x) (.atom y) ↔ R.val x y := by
  constructor
  · rintro ⟨z,hz,hp⟩
    cases z <;> try exact False.elim hz
    rename_i u v
    have i : u = x ∨ u = y := by
      simpa using (hp (.atom u)).mp (Or.inl rfl)
    have j : v = x ∨ v = y := by
      simpa using (hp (.atom v)).mp (Or.inr rfl)
    rcases swap (x:=x) (y:=y) ((hp (.atom x)).mpr (.inl rfl))
        ((hp (.atom y)).mpr (.inr rfl)) i j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz
    · exact (R.property.1 _ _).mp hz
  · intro r
    refine ⟨.loPair x y,r,?_⟩
    intro z
    cases z <;> simp [base,incid]

theorem hiRead (R : (Capped.nextFrame a h).Graph) (x y : (Capped.action a h).Supported) :
    Edge (base a h) (.hiRel R) (.upper x) (.upper y) ↔ R.val x y := by
  constructor
  · rintro ⟨z,hz,hp⟩
    cases z <;> try exact False.elim hz
    rename_i u v
    have i : u = x ∨ u = y := by
      simpa using (hp (.upper u)).mp (Or.inl rfl)
    have j : v = x ∨ v = y := by
      simpa using (hp (.upper v)).mp (Or.inr rfl)
    rcases swap (x:=x) (y:=y) ((hp (.upper x)).mpr (.inl rfl))
        ((hp (.upper y)).mpr (.inr rfl)) i j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz
    · exact (R.property.1 _ _).mp hz
  · intro r
    refine ⟨.hiPair x y,r,?_⟩
    intro z
    cases z <;> simp [base,incid]

end ZFF.Capped.Tagged

/-! Every pure predicate is invariant under the simultaneous action on
its free variables once a finite support for its parameters is fixed. -/

namespace ZFF.Capped.Tagged
open ZFF.Small
variable [T0 : Tower]

private def fixedOften (Q : Capped.G → Prop) : Prop :=
  ∃ E : List Capped.Vtx, ∀ g : Capped.G, (∀ w ∈ E, g.toFun w = w) → Q g

private theorem monoOften {Q R : Capped.G → Prop}
    (s : fixedOften Q) (m : ∀ g, Q g → R g) : fixedOften R := by
  obtain ⟨E,h⟩ := s
  exact ⟨E,fun g hg => m g (h g hg)⟩

private theorem bothOften {Q R : Capped.G → Prop}
    (s : fixedOften Q) (t : fixedOften R) : fixedOften (fun g => Q g ∧ R g) := by
  obtain ⟨E,h⟩ := s
  obtain ⟨D,k⟩ := t
  exact ⟨E ++ D,fun g hg => ⟨h g (fun w hw => hg w (List.mem_append.mpr (.inl hw))),
    k g (fun w hw => hg w (List.mem_append.mpr (.inr hw)))⟩⟩

variable {M : Type} (B : Base M) (f : Capped.G → M → M)
  (hi : ∀ g, Function.Injective (f g)) (ho : ∀ g, Function.Surjective (f g))
  (hm : ∀ g x y, B.mem (f g x) (f g y) ↔ B.mem x y)
  (hs : ∀ x, ∃ E : List Capped.Vtx, ∀ g : Capped.G, (∀ w ∈ E, g.toFun w = w) → f g x = x)

private def moved (g : Capped.G) : ∀ n, Ctx M n → Ctx M n
  | 0, _ => PUnit.unit
  | n+1, ρ => (f g ρ.1, moved g n ρ.2)

include hs in
private theorem term_support {n : Nat} {t : Ctx M n → M} (h : Term n t) :
    fixedOften (fun g => ∀ ρ, t (moved f g n ρ) = f g (t ρ)) := by
  induction h with
  | param a => exact monoOften (Q := fun g => f g a = a) (hs a) fun _ h _ => h.symm
  | here => exact ⟨[], fun _ _ _ => rfl⟩
  | up _ ih => exact monoOften ih fun _ h ρ => h ρ.2

include hi ho hm hs

private theorem pure_support {n : Nat} {φ : Ctx M n → Prop} (h : Pure B n φ) :
    fixedOften (fun g => ∀ ρ, φ (moved f g n ρ) ↔ φ ρ) := by
  induction h with
  | mem u v =>
    refine monoOften (bothOften (term_support f hs u) (term_support f hs v)) ?_
    intro g e ρ
    dsimp only
    rw [e.1 ρ,e.2 ρ]
    exact hm g _ _
  | eq u v =>
    refine monoOften (bothOften (term_support f hs u) (term_support f hs v)) ?_
    intro g e ρ
    dsimp only
    rw [e.1 ρ,e.2 ρ]
    exact ⟨fun h => hi g h,congrArg (f g)⟩
  | and _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => and_congr (e.1 ρ) (e.2 ρ)
  | or _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => or_congr (e.1 ρ) (e.2 ρ)
  | imp _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => imp_congr (e.1 ρ) (e.2 ρ)
  | iff _ _ i j =>
    exact monoOften (bothOften i j) fun _ e ρ => iff_congr (e.1 ρ) (e.2 ρ)
  | neg _ i => exact monoOften i fun _ e ρ => not_congr (e ρ)
  | ex _ i =>
    refine monoOften i ?_
    intro g e ρ
    constructor
    · rintro ⟨y,t⟩
      obtain ⟨x,rfl⟩ := ho g y
      exact ⟨x,(e (x,ρ)).mp t⟩
    · rintro ⟨x,t⟩
      exact ⟨f g x,(e (x,ρ)).mpr t⟩
  | all _ i =>
    refine monoOften i ?_
    intro g e ρ
    constructor
    · exact fun t x => (e (x,ρ)).mp (t (f g x))
    · intro t y
      obtain ⟨x,rfl⟩ := ho g y
      exact (e (x,ρ)).mpr (t x)

theorem pure1 (φ : M → Prop) (hp : Pure B 1 (fun ρ => φ ρ.1)) :
    ∃ E : List Capped.Vtx, ∀ g : Capped.G, (∀ w ∈ E, g.toFun w = w) →
      ∀ x, φ (f g x) ↔ φ x := by
  obtain ⟨E,e⟩ := pure_support B f hi ho hm hs hp
  exact ⟨E,fun g h x => e g h (x,PUnit.unit)⟩

theorem pure2 (φ : M → M → Prop) (hp : Pure B 2 (fun ρ => φ ρ.2.1 ρ.1)) :
    ∃ E : List Capped.Vtx, ∀ g : Capped.G, (∀ w ∈ E, g.toFun w = w) →
      ∀ x y, φ (f g x) (f g y) ↔ φ x y := by
  obtain ⟨E,e⟩ := pure_support B f hi ho hm hs hp
  exact ⟨E,fun g h x y => e g h (y,x,PUnit.unit)⟩

end ZFF.Capped.Tagged

/-!
Realize the definability schemes directly on the tagged graph structure.
All formula parameters have finite supports. Thus the trace of a unary
formula, and the symmetrized trace of a binary formula, are available.
-/
namespace ZFF.Capped.Tagged
open ZFF.Small
variable [T0 : Tower]
variable {a : Nat} {h : Nat → Nat}

theorem moves (g : Capped.G) (x y : D a h) :
    (base a h).mem (move g x) (move g y) ↔ (base a h).mem x y := by
  have lo (u v : Capped.X a h) :
      (Capped.action a h).point g u = (Capped.action a h).point g v ↔ u = v := by
    refine ⟨fun e => D.atom.inj (move_inj g (a:=a) (h:=h) ?_), congrArg _⟩
    exact congrArg D.atom e
  have hi (u v : (Capped.action a h).Supported) :
      (Capped.action a h).moveSubset g u = (Capped.action a h).moveSubset g v ↔ u = v := by
    refine ⟨fun e => D.upper.inj (move_inj g (a:=a) (h:=h) ?_), congrArg _⟩
    exact congrArg D.upper e
  cases x <;> cases y <;> simp [base,incid,lo,hi]

private theorem symLo (φ : D a h → D a h → Prop)
    (hp : Pure (base a h) 2 (fun ρ => φ ρ.2.1 ρ.1)) :
    ∃ R : (Capped.frame a h).Graph, ∀ x y, R.val x y ↔
      φ (.atom x) (.atom y) ∨ φ (.atom y) (.atom x) := by
  obtain ⟨E,s⟩ := pure2 (base a h) move move_inj move_onto moves support φ hp
  refine ⟨⟨fun x y => φ (.atom x) (.atom y) ∨ φ (.atom y) (.atom x),
    fun _ _ => or_comm, E, ?_⟩,fun _ _ => Iff.rfl⟩
  exact fun g hg x y => or_congr (s g hg (.atom x) (.atom y)) (s g hg (.atom y) (.atom x))

private theorem symHi (φ : D a h → D a h → Prop)
    (hp : Pure (base a h) 2 (fun ρ => φ ρ.2.1 ρ.1)) :
    ∃ R : (Capped.nextFrame a h).Graph, ∀ x y, R.val x y ↔
      φ (.upper x) (.upper y) ∨ φ (.upper y) (.upper x) := by
  obtain ⟨E,s⟩ := pure2 (base a h) move move_inj move_onto moves support φ hp
  refine ⟨⟨fun x y => φ (.upper x) (.upper y) ∨ φ (.upper y) (.upper x),
    fun _ _ => or_comm, E, ?_⟩,fun _ _ => Iff.rfl⟩
  exact fun g hg x y => or_congr (s g hg (.upper x) (.upper y)) (s g hg (.upper y) (.upper x))

theorem weak (a : Nat) (h : Nat → Nat) : Weak (base a h) .s .p where
  inhabited := ⟨.atom ⟨Graph.Record.single (fun _ => True) [],
    Graph.Record.valid_single (Capped.region h) _ [] (by simp)⟩, trivial⟩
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
    let R : (Capped.action a h).Supported := ⟨fun x => φ (.atom x), E, fun g hg x => s g hg (.atom x)⟩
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

omit T0 in
private theorem edgeSym {M : Type} {B : Base M} {Q x y : M} :
    (Edge B Q x y ∨ Edge B Q y x) ↔ Edge B Q x y := by
  refine ⟨?_, Or.inl⟩
  rintro (e|⟨p,hp,hpair⟩)
  · exact e
  · exact ⟨p,hp,fun w => (hpair w).trans or_comm⟩

def lowTransport (a : Nat) (h : Nat → Nat) :
    EF.Transport (Capped.frame a h) (EF.arena (base a h) .s) where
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
    EF.Transport (Capped.nextFrame a h) (EF.arena (base a h) .p) where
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

end ZFF.Capped.Tagged


namespace ZFF.Small
open Capped Tagged

/-- Any sufficiently long finite table produces a tagged structure
winning for n rounds. Its horizon is chosen before computing colours. -/
theorem cappedFactorFrom (n : Nat) (l : List (EF.Color n)) (cover : ∀ x, x ∈ l)
    [T : Tower] (fits : windowBound l.length ≤ T.top+1) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d ≤ T.top ∧
      let h := highCut b c d
      Weak (base a h) .s .p ∧ Board.Wins (base a h) .s .p n (Board.nil (D a h)) := by
  obtain ⟨a,b,c,d,ab,bc,cd,cap,e⟩ := graphAgreement n l cover fits
  let h := highCut b c d
  have win := EF.wins (((lowTransport a h).colorEq n).symm.trans
    (e.trans ((highTransport a h).colorEq n)))
  exact ⟨a,b,c,d,ab,bc,cd,cap,weak a h,win⟩

/-- No family of large factors or of all the powers of Nat is collected.
The table has exactly windowBound l.length entries. -/
theorem cappedFactor (n : Nat) : Nonempty (Finite n) := by
  obtain ⟨l,cover⟩ := EF.finiteColor n
  obtain ⟨T,ht⟩ := Tower.exists_top (2 ^ (2 ^ l.length))
  letI : Tower := T
  obtain ⟨a,b,c,d,_,_,_,_,w,win⟩ := cappedFactorFrom n l cover (by rw [ht]; exact Nat.le_refl _)
  let h := highCut b c d
  exact ⟨⟨D a h,base a h,.s,.p,w,win⟩⟩

end ZFF.Small

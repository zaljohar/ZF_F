import ZFF.Tails
import ZFF.RecordMatch

namespace ZFF.Small

inductive D (a : Nat) (h : Nat → Nat) where
 | atom (x : Ray.X a h)
 | upper (y : (Ray.action a h).Supported)
 | loPair (x y : Ray.X a h)
 | hiPair (x y : (Ray.action a h).Supported)
 | loRel (R : (Ray.frame a h).Graph)
 | hiRel (Q : (Ray.nextFrame a h).Graph)
 | s
 | p

variable {a : Nat} {h : Nat → Nat}

open Universal

private theorem shift_ok {X : Type} (act : Ray.G → X → X)
    (mul : ∀ g k x, act (Auto.mul g k) x = act g (act k x))
    (left : ∀ g x, act (Auto.inv g) (act g x) = x)
    (g : Ray.G) (R : X → X → Prop)
    (hr : Graph.SupportedGraph (fun (j : Ray.G) => j.toFun) act R) :
    Graph.SupportedGraph (fun (j : Ray.G) => j.toFun) act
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

private theorem upper_mul (g k : Ray.G) (R : (Ray.action a h).Supported) :
    (Ray.action a h).moveSubset (Auto.mul g k) R =
      (Ray.action a h).moveSubset g ((Ray.action a h).moveSubset k R) := by
  apply Subtype.ext
  funext x
  exact congrArg R.val ((Ray.action a h).point_mul (Auto.inv k) (Auto.inv g) x)

def shiftLo (g : Ray.G) (R : (Ray.frame a h).Graph) : (Ray.frame a h).Graph :=
  ⟨_,shift_ok (Ray.action a h).point (Ray.action a h).point_mul
    (Ray.action a h).point_left g R.val R.property⟩

def shiftHi (g : Ray.G) (R : (Ray.nextFrame a h).Graph) : (Ray.nextFrame a h).Graph :=
  ⟨_,shift_ok (Ray.action a h).moveSubset upper_mul
    (Ray.action a h).moveSubset_inverse g R.val R.property⟩

@[simp] theorem upper_apply (g : Ray.G) (R : (Ray.action a h).Supported)
    (x : Ray.X a h) :
    ((Ray.action a h).moveSubset g R).val ((Ray.action a h).point g x) ↔ R.val x := by
  change R.val ((Ray.action a h).point ((Ray.action a h).inv g) ((Ray.action a h).point g x)) ↔ _
  rw [Graph.FreshAction.point_left]

@[simp] theorem shiftLo_apply (g : Ray.G) (R : (Ray.frame a h).Graph)
    (x y : Ray.X a h) :
    (shiftLo g R).val ((Ray.action a h).point g x) ((Ray.action a h).point g y) ↔ R.val x y := by
  change R.val ((Ray.action a h).point ((Ray.action a h).inv g) ((Ray.action a h).point g x))
    ((Ray.action a h).point ((Ray.action a h).inv g) ((Ray.action a h).point g y)) ↔ _
  rw [Graph.FreshAction.point_left, Graph.FreshAction.point_left]

@[simp] theorem shiftHi_apply (g : Ray.G) (R : (Ray.nextFrame a h).Graph)
    (x y : (Ray.action a h).Supported) :
    (shiftHi g R).val ((Ray.action a h).moveSubset g x) ((Ray.action a h).moveSubset g y) ↔ R.val x y := by
  let A := Ray.action a h
  change R.val (A.moveSubset (A.inv g) (A.moveSubset g x))
    (A.moveSubset (A.inv g) (A.moveSubset g y)) ↔ _
  rw [A.moveSubset_inverse, A.moveSubset_inverse]

def move (g : Ray.G) : D a h → D a h
 | .atom x => .atom ((Ray.action a h).point g x)
 | .upper y => .upper ((Ray.action a h).moveSubset g y)
 | .loPair x y => .loPair ((Ray.action a h).point g x) ((Ray.action a h).point g y)
 | .hiPair x y => .hiPair ((Ray.action a h).moveSubset g x) ((Ray.action a h).moveSubset g y)
 | .loRel R => .loRel (shiftLo g R)
 | .hiRel R => .hiRel (shiftHi g R)
 | .s => .s
 | .p => .p

@[simp] theorem move_atom (g : Ray.G) (x : Ray.X a h) :
    move g (.atom x) = .atom ((Ray.action a h).point g x) := rfl
@[simp] theorem move_upper (g : Ray.G) (x : (Ray.action a h).Supported) :
    move g (.upper x) = .upper ((Ray.action a h).moveSubset g x) := rfl
@[simp] theorem move_loPair (g : Ray.G) (x y : Ray.X a h) :
    move g (.loPair x y) = .loPair ((Ray.action a h).point g x) ((Ray.action a h).point g y) := rfl
@[simp] theorem move_hiPair (g : Ray.G) (x y : (Ray.action a h).Supported) :
    move g (.hiPair x y) =
      .hiPair ((Ray.action a h).moveSubset g x) ((Ray.action a h).moveSubset g y) := rfl
@[simp] theorem move_loRel (g : Ray.G) (R : (Ray.frame a h).Graph) :
    move g (.loRel R) = .loRel (shiftLo g R) := rfl
@[simp] theorem move_hiRel (g : Ray.G) (R : (Ray.nextFrame a h).Graph) :
    move g (.hiRel R) = .hiRel (shiftHi g R) := rfl
@[simp] theorem move_s (g : Ray.G) : move g (D.s (a:=a) (h:=h)) = .s := rfl
@[simp] theorem move_p (g : Ray.G) : move g (D.p (a:=a) (h:=h)) = .p := rfl

private theorem congrArg₂ {X Y : Type} (f : X → X → Y) {a b c d : X}
    (h : a = b) (k : c = d) : f a c = f b d := h ▸ k ▸ rfl

theorem move_left (g : Ray.G) (x : D a h) : move (Auto.inv g) (move g x) = x := by
  have p (x : Ray.X a h) : (Ray.action a h).point (Auto.inv g) ((Ray.action a h).point g x) = x :=
    (Ray.action a h).point_left g x
  have r (x : (Ray.action a h).Supported) :
      (Ray.action a h).moveSubset (Auto.inv g) ((Ray.action a h).moveSubset g x) = x :=
    (Ray.action a h).moveSubset_inverse g x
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

theorem move_inj (g : Ray.G) : Function.Injective (move (a:=a) (h:=h) g) := by
  intro x y e
  exact (move_left g x).symm.trans ((congrArg (move (Auto.inv g)) e).trans (move_left g y))

theorem move_onto (g : Ray.G) : Function.Surjective (move (a:=a) (h:=h) g) :=
  fun x => ⟨move (Auto.inv g) x, move_left (Auto.inv g) x⟩

private theorem inverse_fix {g : Ray.G} {E : List Ray.Vtx} (e : ∀ w ∈ E, g.toFun w = w) :
    ∀ w ∈ E, (Auto.inv g).toFun w = w :=
  fun w hw => (congrArg g.invFun (e w hw)).symm.trans (g.left w)

private theorem atom_support (x : Ray.X a h) : ∃ E : List Ray.Vtx,
    ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) → (Ray.action a h).point g x = x := by
  obtain ⟨E,hE,_⟩ := Ray.cover a h x
  exact ⟨E,hE⟩

private theorem upper_support (x : (Ray.action a h).Supported) : ∃ E : List Ray.Vtx,
    ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) → (Ray.action a h).moveSubset g x = x := by
  obtain ⟨E,hE⟩ := x.property
  exact ⟨E,fun g e => Subtype.ext (funext fun y => propext (hE (Auto.inv g) (inverse_fix e) y))⟩

theorem support (x : D a h) : ∃ E : List Ray.Vtx,
    ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) → move g x = x := by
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

end ZFF.Small

import ZFF.FinitePalette
import ZFF.Window
import ZFF.UniversalGraph
import ZFF.Local
import ZFF.SupportedFrames
import ZFF.Lower
import ZFF.Alphabet

/-!
# The graph on one finite tip table

The arguments for ray regions and supports are adapted from ZFF.Concrete,
Cutoffs, Tails, RayProbes, RayDiagrams and RayMatch to a fixed finite
palette table. Every use of a power comparison requires evidence that
the new tip fits in the table. Positive-height colours remain unrestricted.
-/

namespace ZFF.Capped
variable [T0 : Tower]

def low (b c : Nat) (i : Nat) : Nat :=
  if i ≤ b then 0 else if i ≤ c then 1 else 2

def highCut (b c d : Nat) (i : Nat) : Nat :=
  if i ≤ b then 0 else if i ≤ c then 1 else if i ≤ d then 2 else 3

omit T0 in
theorem cut_zero (b c d i : Nat) : highCut b c d i = 0 ↔ i ≤ b := by
  unfold highCut
  (repeat' split) <;> omega

omit T0 in
theorem cut_next {b c d : Nat} (bc : b < c) :
    (fun i => highCut b c d i - 1) = low c d := by
  funext i
  unfold highCut low
  (repeat' split) <;> omega

/-- On rays past d, only positive levels are paired. -/
def slide (d : Nat) (x y : Color) : Prop :=
  (ray x ≤ d ∧ x = y) ∨
  (d < ray x ∧ 0 < level x ∧ y = .high (ray x) (level x))

theorem slide_unique {d : Nat} {x y z : Color} (p : slide d x y) (q : slide d x z) :
    y = z := by
  rcases p with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rcases q with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;>
    first | rfl | omega

theorem slide_ray {d : Nat} {x y : Color} (p : slide d x y) : ray x = ray y := by
  rcases p with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

theorem slide_height {d : Nat} {x y : Color} (p : slide d x y) :
    level y = level x + (if ray x ≤ d then 0 else 1) := by
  rcases p with ⟨h,rfl⟩ | ⟨h,_,rfl⟩
  · simp [h]
  · simp [level, Nat.not_le.mpr h]

theorem slide_inj {d : Nat} {x y z : Color} (p : slide d x z) (q : slide d y z) :
    x = y := by
  have hr := (slide_ray p).trans (slide_ray q).symm
  by_cases h : ray x ≤ d
  · have k : ray y ≤ d := hr ▸ h
    exact (p.resolve_right (fun e => Nat.not_lt.mpr h e.1)).2.trans
      (q.resolve_right (fun e => Nat.not_lt.mpr k e.1)).2.symm
  have hp := (p.resolve_left (fun e => h e.1)).2.1
  have hq := (q.resolve_left (fun e => h (hr.symm ▸ e.1))).2.1
  have l := (slide_height p).symm.trans (slide_height q)
  rw [hr] at l
  have eq := Nat.add_right_cancel l
  cases x <;> cases y <;> simp_all [ray,level]

theorem slide_colors (d : Nat) (x y z w : Color)
    (p : slide d x y) (q : slide d z w) : allow x z ↔ allow y w := by
  unfold allow
  rw [← slide_ray p, ← slide_ray q, slide_height p, slide_height q]
  by_cases h : ray x = ray z
  · rw [h]
    omega
  · simp [h]

theorem slide_domains {b c d : Nat} (bc : b < c) (cd : c < d) {x y : Color}
    (p : slide d x y) :
    low b c (ray x) ≤ level x ↔ highCut b c d (ray y) ≤ level y := by
  rw [← slide_ray p, slide_height p]
  unfold low highCut
  (repeat' split) <;> omega

theorem slide_left {b c d : Nat} (bc : b < c) (cd : c < d) (x : Color)
    (h : low b c (ray x) - 1 ≤ level x) : ∃ y, slide d x y := by
  by_cases e : ray x ≤ d
  · exact ⟨x,.inl ⟨e,rfl⟩⟩
  unfold low at h
  (repeat' split at h) <;> try omega
  exact ⟨_,.inr ⟨by omega,by omega,rfl⟩⟩

theorem slide_right {b c d : Nat} (bc : b < c) (cd : c < d) (y : Color)
    (h : highCut b c d (ray y) - 1 ≤ level y) : ∃ x, slide d x y := by
  by_cases e : ray y ≤ d
  · exact ⟨y,.inl ⟨e,rfl⟩⟩
  have ge : 2 ≤ level y := by unfold highCut at h; (repeat' split at h) <;> omega
  cases y with
  | tip i t => simp [level] at ge
  | high i k =>
    cases k with
    | zero => simp [level] at ge
    | succ k => exact ⟨.high i k,.inr ⟨Nat.lt_of_not_ge e,Nat.succ_pos _,rfl⟩⟩

end ZFF.Capped

/-!
# The action on finite records in the coloured graph

A colour-preserving graph automorphism acts on every name in a record.
The tag stays fixed. All vertices occurring in the names give a finite
support. The graph's fresh points also compute the exact region required
for one supported power set.
-/

namespace ZFF.Capped
variable [T0 : Tower]
open Graph
abbrev Vtx := Universal.W Color
abbrev G := Universal.Auto allow

def region (h : Nat → Nat) (v : Vtx) : Prop :=
  h (ray (Universal.color v)) ≤ level (Universal.color v)

abbrev X (a : Nat) (h : Nat → Nat) :=
  {r : Graph.Record Vtx (I a) // Graph.ValidRecord (region h) r}

theorem allow_symm (a b : Color) (e : allow a b) : allow b a :=
  ⟨e.1.symm, e.2.symm⟩

theorem allow_irrefl (a : Color) : ¬ allow a a := by
  rintro ⟨_, h⟩
  omega

def g0 : G where
  toFun := id
  invFun := id
  left _ := rfl
  right _ := rfl
  colors _ := rfl
  adj _ _ := Iff.rfl

theorem stable (h : Nat → Nat) (g : G) (v : Vtx) (hv : region h v) :
    region h (g.toFun v) := by
  unfold region
  rw [g.colors]
  exact hv

def action (a : Nat) (h : Nat → Nat) :
    Graph.FreshAction G Vtx (X a h) Color where
  vertex g := g.toFun
  point g := Graph.actRecord g.toFun (region h) (stable h g)
  mul := Universal.Auto.mul
  inv := Universal.Auto.inv
  vertex_mul _ _ _ := rfl
  point_mul g k x := by
    apply Subtype.ext
    exact (Graph.map_map x.val k.toFun g.toFun).symm
  vertex_left g v := g.left v
  point_right g x := by
    apply Subtype.ext
    change (x.val.map g.invFun).map g.toFun = x.val
    rw [Graph.map_map, show g.toFun ∘ g.invFun = id from funext g.right,
      Graph.map_id]
  color := Universal.color
  edge := Universal.edge allow
  color_map g := g.colors
  edge_map g := g.adj
  independent x y col e := by
    have he := Universal.edge_ok allow e
    rw [col] at he
    exact allow_irrefl _ he
  fresh := Universal.fresh_copy allow allow_symm
  extend := Universal.move_one allow allow_symm

theorem cover (a : Nat) (h : Nat → Nat) :
    (action a h).coveredBy (region h) := by
  intro x
  obtain ⟨L, hL, hv⟩ := Graph.vertices x
  refine ⟨L, ?_, hL⟩
  intro g hg
  apply Subtype.ext
  change x.val.map g.toFun = x.val
  rw [Graph.map_same hv (f := g.toFun) (g := id) hg, Graph.map_id]

theorem region_expanded (a : Nat) (h : Nat → Nat) :
    (action a h).expanded (region h) = region (fun i => h i - 1) := by
  funext v
  apply propext
  change (region h v ∨ ∃ w, region h w ∧ Universal.edge allow v w) ↔
    h (ray (Universal.color v)) - 1 ≤ level (Universal.color v)
  constructor
  · rintro (hv | ⟨w, hw, e⟩)
    · unfold region at hv
      omega
    · obtain ⟨hr, hl⟩ := Universal.edge_ok allow e
      unfold region at hw
      rw [hr]
      omega
  · intro hv
    let c := Color.high (ray (Universal.color v)) (level (Universal.color v))
    obtain ⟨w, hw, _, he⟩ := Universal.fresh allow allow_symm c [v] (fun _ => True)
    refine .inr ⟨w, ?_, ?_⟩
    · unfold region
      rw [hw]
      change h (ray (Universal.color v)) ≤ level (Universal.color v) + 1
      omega
    · have e := (he v (List.mem_singleton.mpr rfl)).mpr ⟨⟨rfl, .inl rfl⟩, True.intro⟩
      exact Universal.symm allow allow_symm e

/-- Any partial isomorphism whose domain is a finite list extends.
Only values of the supplied map on that list are relevant. -/
theorem realize (L : List Vtx) (f : Vtx → Vtx)
    (inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (col : ∀ x ∈ L, Universal.color (f x) = Universal.color x)
    (edges : ∀ x ∈ L, ∀ y ∈ L, Universal.edge allow (f x) (f y) ↔
      Universal.edge allow x y) :
    ∃ g : G, ∀ x ∈ L, g.toFun x = f x :=
  Universal.realize allow allow_symm L f inj col edges

end ZFF.Capped

/-! The two enlarged regions need only a partial colour correspondence.
Conjugating on a finite list cancels the colour change. -/
namespace ZFF.Capped
variable [T0 : Tower]
open Graph Universal

variable {U V : Nat → Nat} {R : Color → Color → Prop}
  {T : Vtx → Vtx → Prop}

def expands (h : Nat → Nat) : Nat → Nat := fun i => h i - 1

theorem inner {h : Nat → Nat} {w : Vtx} (hw : region h w) :
    region (expands h) w := Nat.le_trans (Nat.sub_le _ _) hw

theorem vertex_test (a : Nat) (u : Nat → Nat)
    (m : Universal.Match allow R T)
    (inj : ∀ {x y z}, R x z → R y z → x = y)
    (coverR : ∀ y, (∃ c, R c (color y)) → ∃ x, T x y)
    (f g : Vtx → Vtx) (hf : ∀ x, region (expands U) x → T x (f x))
    (hg : ∀ y, (∃ x, T x y) → T (g y) y) :
    VertexTest (action a u) (region U) f := by
  intro E hE
  change ∀ w ∈ E, (action a U).expanded (region U) w at hE
  rw [region_expanded] at hE
  refine ⟨E.map f,?_⟩
  intro k fix t ht
  let l := E ++ t
  have good (w : Vtx) (hw : w ∈ l) : T w (f w) :=
    hf w ((List.mem_append.mp hw).elim (hE w) (fun z => inner (ht w z)))
  let p := fun w => g (k.toFun (f w))
  have conj (w : Vtx) (hw : w ∈ l) : T (p w) (k.toFun (f w)) := by
    apply hg
    apply coverR
    rw [k.colors]
    exact ⟨_,m.colors (good w hw)⟩
  have same (w : Vtx) (hw : w ∈ l) : color (p w) = color w := by
    have h := m.colors (conj w hw)
    rw [k.colors] at h
    exact inj h (m.colors (good w hw))
  have pe (x : Vtx) (hx : x ∈ l) (y : Vtx) (hy : y ∈ l) : p x = p y → x = y := by
    intro eq
    have h := (m.one (conj x hx) (conj y hy)).mp eq
    have z := congrArg k.invFun h
    rw [k.left,k.left] at z
    exact (m.one (good x hx) (good y hy)).mpr z
  have adj (x : Vtx) (hx : x ∈ l) (y : Vtx) (hy : y ∈ l) :
      edge allow (p x) (p y) ↔ edge allow x y :=
    (m.adj (conj x hx) (conj y hy)).trans
      ((k.adj _ _).trans (m.adj (good x hx) (good y hy)).symm)
  obtain ⟨j,hj⟩ := realize l p pe same adj
  refine ⟨j,?_,?_⟩
  · intro w hw
    have hl : w ∈ l := List.mem_append.mpr (.inl hw)
    exact (hj _ hl).trans ((m.one (conj w hl) (good w hl)).mpr
      (fix _ (List.mem_map.mpr ⟨_,hw,rfl⟩)))
  · intro w hw
    have hl : w ∈ l := List.mem_append.mpr (.inr hw)
    have hup := hf (j.toFun w) (stable (expands U) j w (inner (ht w hw)))
    exact (m.one hup (conj w hl)).mp (hj _ hl)

theorem selector (L : Vtx → Vtx → Prop) :
    ∃ f : Vtx → Vtx, ∀ x, (∃ y, L x y) → L x (f x) := by
  classical
  refine ⟨fun x => if h : ∃ y, L x y then Classical.choose h else x, ?_⟩
  intro x h
  simpa only [dite_eq_left h] using Classical.choose_spec h

def frame (a : Nat) (h : Nat → Nat) : EF.Frame :=
  supportedFrame (action a h).vertex (action a h).point

def nextFrame (a : Nat) (h : Nat → Nat) : EF.Frame :=
  supportedFrame (action a h).vertex (action a h).moveSubset

theorem transport (a : Nat) (m : Universal.Match allow R T)
    (inj : ∀ {x y z}, R x z → R y z → x = y)
    (uniq : ∀ {x y z}, R x y → R x z → y = z)
    (cl : ∀ x, (∃ c, R (color x) c) → ∃ y, T x y)
    (cr : ∀ y, (∃ c, R c (color y)) → ∃ x, T x y)
    (left : ∀ x, region (expands U) x → ∃ c, R (color x) c)
    (right : ∀ y, region (expands V) y → ∃ c, R c (color y))
    (pres : ∀ x y, T x y → (region U x ↔ region V y)) :
    Nonempty (EF.Transport (frame a U) (frame a V)) := by
  obtain ⟨f,hf⟩ := selector T
  obtain ⟨g,hg⟩ := selector (fun y x => T x y)
  have l (x) (h : region (expands U) x) := hf x (cl x (left x h))
  have r (y) (h : region (expands V) y) := hg y (cr y (right y h))
  have fwd (w) (h : region U w) : region V (f w) := (pres _ _ (l w (inner h))).mp h
  have bwd (w) (h : region V w) : region U (g w) := (pres _ _ (r w (inner h))).mpr h
  have inv (w) (h : region U w) : g (f w) = w :=
    (m.one (r _ (inner (fwd w h))) (l w (inner h))).mpr rfl
  have inv' (w) (h : region V w) : f (g w) = w :=
    (m.one (l _ (inner (bwd w h))) (r w (inner h))).mp rfl
  have mr : Universal.Match allow (fun x y => R y x) (fun x y => T y x) :=
    ⟨fun p => m.colors p,fun p q => (m.one p q).symm,fun p q => (m.adj p q).symm⟩
  exact ⟨recordTransport (I a) (action a U) (region U) (region V)
    (stable U) (stable V) f g fwd bwd inv inv'
    (vertex_test a U m inj cr f g l hg)
    (vertex_test a U mr uniq cl g f r hf)⟩

theorem tail_transport (a b c d : Nat) (bc : b < c) (cd : c < d) :
    Nonempty (EF.Transport (frame a (low b c)) (frame a (highCut b c d))) := by
  have empty : Universal.Match allow (slide d) (fun _ _ => False) :=
    ⟨fun h => h.elim,fun h => h.elim,fun h => h.elim⟩
  obtain ⟨T,m,_,cl,cr⟩ := Universal.extend allow allow_symm (slide d) (slide_colors d)
    _ empty [] (fun _ _ h => h.elim)
  exact transport a m slide_inj slide_unique cl cr
    (fun x => slide_left bc cd (color x)) (fun y => slide_right bc cd (color y))
    (fun _ _ h => slide_domains bc cd (m.colors h))

end ZFF.Capped

/-!
Probe points for the ray graph.  Choose a vertex one level above the
target and ask for a single positive incidence among finitely many tests.
A second tag marks singletons in the tip colours of ray b.
-/
namespace ZFF.Capped
variable [T0 : Tower]

private theorem tipInjective (b : Fin (T0.top+1)) : Function.Injective (Color.tip b) := by
  intro i j h
  cases h
  rfl

theorem isolateVertex (a : Nat) (h : Nat → Nat) (w : Vtx)
    (hw : (action a h).expanded (region h) w) (L : List Vtx) :
    ∃ z, region h z ∧ ∀ v ∈ L, ((action a h).edge z v ↔ w = v) := by
  let t := Universal.color w
  let c := Color.high (ray t) (level t)
  have bound : h (ray t) ≤ level t + 1 := by
    rw [region_expanded] at hw
    change h (ray t) - 1 ≤ level t at hw
    omega
  obtain ⟨z, hz, _, test⟩ := Universal.fresh allow allow_symm c L (fun v => w = v)
  refine ⟨z, ?_, ?_⟩
  · unfold region
    rw [hz]
    exact bound
  · intro v hv
    apply (test v hv).trans
    exact ⟨fun hh => hh.2, fun he => by subst v; exact ⟨⟨rfl,.inl rfl⟩,rfl⟩⟩

noncomputable def probes (a b : Nat) (h : Nat → Nat) (hb : h b = 0) (cap : b ≤ T0.top) :
    (action a h).ProbeData ((action a h).expanded (region h)) (I b) := by
  refine (action a h).recordProbes _ (I b) (natCode 0) (fun _ _ => rfl)
    (isolateVertex a h) (Color.tip ⟨b,Nat.lt_succ_of_le cap⟩) (tipInjective ⟨b,Nat.lt_succ_of_le cap⟩) ?_
  intro i
  obtain ⟨w,hw,_,_⟩ :=
    Universal.fresh allow allow_symm (.tip ⟨b,Nat.lt_succ_of_le cap⟩ i) [] (fun _ => False)
  refine ⟨w,?_,hw⟩
  unfold region
  rw [hw]
  exact Nat.le_of_eq hb

end ZFF.Capped

/-! Concrete codes for the ordered diagrams of a ray region. The old tag
embeds at level b since a<b. Only colours present in the region are needed. -/

namespace ZFF.Capped
variable [T0 : Tower]
open ZFF.Graph

omit T0 in
private theorem map_word_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l r h
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => contradiction
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      obtain ⟨ab, lr⟩ := List.cons.inj h
      rw [hf ab, ih lr]

private noncomputable def truthNumber (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

omit T0 in
private theorem truthNumber_inj : Function.Injective truthNumber := by
  intro p q e
  apply propext
  by_cases hp : p <;> by_cases hq : q <;> simp [truthNumber, hp, hq] at e ⊢

private noncomputable def twoBits {b : Nat} (q : Prop × Prop) : I b :=
  join (natCode (truthNumber q.1)) (natCode (truthNumber q.2))

private theorem twoBits_inj {b : Nat} : Function.Injective (twoBits (b := b)) := by
  intro x y e
  obtain ⟨a, c⟩ := join_inj e
  exact Prod.ext (truthNumber_inj (natCode_inj a)) (truthNumber_inj (natCode_inj c))

private noncomputable def packRow {b : Nat} (r : I b × List (Prop × Prop)) : I b :=
  join r.1 (word (r.2.map twoBits))

private theorem packRow_inj {b : Nat} : Function.Injective (packRow (b := b)) := by
  intro x y e
  obtain ⟨a, c⟩ := join_inj e
  exact Prod.ext a (map_word_inj twoBits_inj (word_inj c))

noncomputable def diagramIndex {a b : Nat} (h : a < b) (cap : b ≤ T0.top) (d : AlphabetIndex (I a) (I b)) : I b :=
  join (promoteSet h cap d.1)
    (join (word (d.2.1.map natCode)) (word (d.2.2.map packRow)))

theorem diagramIndex_inj {a b : Nat} (h : a < b) (cap : b ≤ T0.top) :
    Function.Injective (diagramIndex h cap) := by
  intro x y e
  obtain ⟨tag, rest⟩ := join_inj e
  obtain ⟨lens, rows⟩ := join_inj rest
  exact Prod.ext (promoteSet_inj h cap tag) (Prod.ext (map_word_inj natCode_inj (word_inj lens))
    (map_word_inj packRow_inj (word_inj rows)))

theorem region_bound {b : Nat} (h : Nat → Nat) (cut : ∀ i, h i = 0 ↔ i ≤ b)
    (v : Vtx) (hv : region h v) : Bound b (Universal.color v) := by
  intro lt
  apply Nat.pos_of_ne_zero
  intro hz
  unfold region at hv
  rw [hz] at hv
  exact (Nat.not_le_of_lt lt) ((cut _).mp (Nat.eq_zero_of_le_zero hv))

noncomputable def presentation (a b : Nat) (cap : b ≤ T0.top) (h : Nat → Nat)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) :
    (action a h).Presentation (region h) (I a) (I b) where
  seed := g0
  stable := stable h
  code := fun x => x.val
  injective := fun _ _ he => Subtype.ext he
  valid := fun x => x.property
  equivariant := fun _ _ => rfl
  palette := colorCode
  faithful := fun x y hx hy e =>
    colorCode_inj cap (region_bound h cut x hx) (region_bound h cut y hy) e

noncomputable def alphabet (a b : Nat) (cap : b ≤ T0.top) (h : Nat → Nat) (hab : a < b)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) : (action a h).Alphabet (I b) :=
  (presentation a b cap h cut).reindex (diagramIndex hab cap) (diagramIndex_inj hab cap)

end ZFF.Capped

/-!
# One supported power of the concrete graph carrier

The upper injection uses a small alphabet of diagrams over shortest
supports. The reverse injection uses one-step edge tests and tagged points.
The comparison concerns one pair of untyped incidence structures.
-/

namespace ZFF.Capped
variable [T0 : Tower]
open Graph
omit T0 in
private theorem changeDomain {W I S G : Type} {U V : W → Prop} (eq : U = V)
    (act : G → S → S) (vertex : G → W → W)
    (u : ∀ g w, U w → U (vertex g w)) (v : ∀ g w, V w → V (vertex g w))
    (h : ∃ f : S → {r : Record W I // ValidRecord U r}, Function.Injective f ∧
      Function.Surjective f ∧ ∀ g x, f (act g x) = actRecord (vertex g) U (u g) (f x)) :
    ∃ f : S → {r : Record W I // ValidRecord V r}, Function.Injective f ∧
      Function.Surjective f ∧ ∀ g x, f (act g x) = actRecord (vertex g) V (v g) (f x) := by
  cases eq
  exact h

/-- All supported subsets are matched. No restricted subfamily is used. -/
theorem powerBijection (a b : Nat) (h : Nat → Nat) (hab : a < b) (cap : b ≤ T0.top)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) :
    ∃ f : (action a h).Supported → X b (fun i => h i - 1),
      Function.Injective f ∧ Function.Surjective f ∧
      ∀ g x, f ((action a h).moveSubset g x) =
        (action b (fun i => h i - 1)).point g (f x) := by
  have m := (action a h).supported_power_match (alphabet a b cap h hab cut) (cover a h)
    (stable h) (probes a b h ((cut b).mpr (Nat.le_refl b)) cap)
  exact changeDomain (I := I b) (region_expanded a h) (action a h).moveSubset
    (action a h).vertex ((action a h).expanded_stable (stable h))
    (stable (fun i => h i - 1)) m

/-- Transport of all supported symmetric graph relations in both directions. -/
theorem powerTransport (a b : Nat) (h : Nat → Nat) (hab : a < b) (cap : b ≤ T0.top)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) :
    Nonempty (EF.Transport
      (Graph.supportedFrame (action a h).vertex (action a h).moveSubset)
      (Graph.supportedFrame (action b (fun i => h i - 1)).vertex
        (action b (fun i => h i - 1)).point)) := by
  obtain ⟨f, inj, onto, eq⟩ := powerBijection a b h hab cap cut
  exact ⟨Graph.supportTransport (action a h).vertex (action a h).moveSubset
    (action b (fun i => h i - 1)).point f inj onto eq⟩

end ZFF.Capped


namespace ZFF.Capped

/-- The finite interval lemma can be used for *any* table of sufficient
length.  The colours are computed only after the table is fixed. -/
theorem graphAgreement (n : Nat) (l : List (EF.Color n)) (cover : ∀ x, x ∈ l)
    [T : Tower] (fits : windowBound l.length ≤ T.top+1) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d ≤ T.top ∧
      EF.color n (frame a (highCut b c d)) =
      EF.color n (nextFrame a (highCut b c d)) := by
  obtain ⟨a,b,c,d,ab,bc,cd,hd,eq⟩ := adjacentTriplesBound l cover
    (fun i j k => EF.color n (frame i (low j k)))
  obtain ⟨L⟩ := tail_transport a b c d bc cd
  obtain ⟨R⟩ := powerTransport a b (highCut b c d) ab (by omega) (cut_zero b c d)
  have rr : EF.color n (nextFrame a (highCut b c d)) =
      EF.color n (frame b (fun i => highCut b c d i - 1)) := R.colorEq n
  rw [cut_next bc] at rr
  exact ⟨a,b,c,d,ab,bc,cd,by omega,(L.colorEq n).symm.trans (eq.trans rr.symm)⟩

end ZFF.Capped

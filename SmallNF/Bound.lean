import SmallNF.Encoding
import SmallNF.Carrier
import ZFF.GraphSize
import ZFF.RayMatch

/-!
## The whole weak arena fits in the ray palette

An equivariant pairing function recodes a supported binary relation as a
supported unary predicate. Apply the first supported-power bijection to
the graphs on the lower points and the second one to graphs on the upper
points. Thus the added graph sorts incur no extra power set in the bound.
-/
namespace ZFF.Small
open Ray Graph

variable {a : Nat} {h : Nat → Nat}

private def paired (x y : X a h) : X a h :=
  ⟨RecPair.pair x.val y.val, RecPair.pair_valid x.property y.property⟩

private theorem paired_inj {x y z t : X a h} (eq : paired x y = paired z t) :
    x = z ∧ y = t := by
  obtain ⟨e,d⟩ := RecPair.pair_inj (congrArg Subtype.val eq)
  exact ⟨Subtype.ext e,Subtype.ext d⟩

private theorem paired_move (g : G) (x y : X a h) :
    (action a h).point g (paired x y) =
      paired ((action a h).point g x) ((action a h).point g y) :=
  Subtype.ext (RecPair.pair_map x.val y.val g.toFun)

abbrev binarySort {Y : Type} (act : G → Y → Y) :=
  (supportedFrame (fun (g : G) => g.toFun) act).Graph

/-- An equivariant point bijection to a record region lets us encode all
supported graphs on those points into the supported power of the region. -/
theorem graph_injection {Y : Type} (act : G → Y → Y) (f : Y → X a h)
    (inj : Function.Injective f) (onto : Function.Surjective f)
    (moves : ∀ g y, f (act g y) = (action a h).point g (f y)) :
    ∃ k : binarySort act → (action a h).Supported, Function.Injective k := by
  let A := action a h
  let read (R : binarySort act) (x : X a h) :=
    ∃ u v, R.val u v ∧ paired (f u) (f v) = x
  have read_at (R : binarySort act) (u v : Y) :
      read R (paired (f u) (f v)) ↔ R.val u v := by
    constructor
    · rintro ⟨i,j,hij,eq⟩
      obtain ⟨l,r⟩ := paired_inj eq
      rwa [← inj l,← inj r]
    · exact fun e => ⟨u,v,e,rfl⟩
  have back (g : G) (x : Y) : ∃ i, act g i = x := by
    obtain ⟨i,eq⟩ := onto (A.point (A.inv g) (f x))
    refine ⟨i,inj ?_⟩
    rw [moves,eq,A.point_right]
  have supp (R : binarySort act) : ∃ E, A.supports (read R) E := by
    obtain ⟨E,hr⟩ := R.property.2
    refine ⟨E,?_⟩
    intro g hg x
    constructor
    · rintro ⟨u,v,huv,eq⟩
      obtain ⟨i,rfl⟩ := back g u
      obtain ⟨j,rfl⟩ := back g v
      refine ⟨i,j,(hr g hg i j).mp huv,?_⟩
      rw [moves,moves,← paired_move] at eq
      have e := congrArg (A.point (A.inv g)) eq
      rwa [A.point_left,A.point_left] at e
    · rintro ⟨u,v,huv,rfl⟩
      refine ⟨act g u,act g v,(hr g hg u v).mpr huv,?_⟩
      rw [moves,moves,paired_move]
  refine ⟨fun R => ⟨read R,supp R⟩,?_⟩
  intro R T he
  have hrt : read R = read T := congrArg Subtype.val he
  apply Subtype.ext
  funext x y
  exact propext ((read_at R x y).symm.trans (by rw [hrt]; exact read_at T x y))

theorem point_bound (a : Nat) (h : Nat → Nat) :
    ∃ f : X a h → List Color, Function.Injective f := by
  obtain ⟨u,hu⟩ := records_code (fun v => [vertexCode v])
    (fun _ _ eq => vertexCode_inj (List.cons.inj eq).1) a
  exact ⟨fun x => u x.val, fun _ _ e => Subtype.ext (hu e)⟩

private theorem assemble (u : X a h → List Color) (hu : Function.Injective u)
    (v : (action a h).Supported → List Color) (hv : Function.Injective v)
    (r : (frame a h).Graph → List Color) (hr : Function.Injective r)
    (t : (nextFrame a h).Graph → List Color) (ht : Function.Injective t) :
    ∃ f : D a h → Color, Function.Injective f := by
  obtain ⟨uu,huu⟩ := pair_code u hu u hu
  obtain ⟨vv,hvv⟩ := pair_code v hv v hv
  let f : D a h → List Color
    | .atom x => .high 0 0 :: u x
    | .upper y => .high 0 1 :: v y
    | .loPair x y => .high 0 2 :: uu (x,y)
    | .hiPair x y => .high 0 3 :: vv (x,y)
    | .loRel x => .high 0 4 :: r x
    | .hiRel y => .high 0 5 :: t y
    | .s => [.high 0 6]
    | .p => [.high 0 7]
  have hi : Function.Injective f := by
    intro x y e
    cases x <;> cases y <;> simp [f] at e ⊢
    · exact hu e
    · exact hv e
    · exact Prod.mk.inj (huu e)
    · exact Prod.mk.inj (hvv e)
    · exact hr e
    · exact ht e
  obtain ⟨g,hg⟩ := color_compress
  exact ⟨g ∘ f,hg.comp hi⟩

/-- The bound covers every point, pair and graph sort at both levels. -/
theorem carrier_bound (a b c d : Nat) (ab : a < b) (bc : b < c) (_cd : c < d) :
    ∃ f : D a (highCut b c d) → Color, Function.Injective f := by
  let h := highCut b c d
  let k := fun i => h i - 1
  have single (i : Nat) : k i = 0 ↔ i ≤ c := by
    change (fun i => highCut b c d i - 1) i = 0 ↔ _
    rw [cut_next (d := d) bc]
    unfold low
    (repeat' split) <;> omega
  obtain ⟨u,hu⟩ := point_bound a h
  obtain ⟨v,hv⟩ := point_bound b k
  obtain ⟨z,hz⟩ := point_bound c (fun i => k i - 1)
  obtain ⟨f,hf,onto,move⟩ := powerBijection a b h ab (cut_zero b c d)
  obtain ⟨g,hg,_,_⟩ := powerBijection b c k bc single
  obtain ⟨r,hr⟩ := graph_injection (action a h).point (fun x : X a h => x)
    (fun _ _ e => e) (fun x => ⟨x,rfl⟩) (fun _ _ => rfl)
  obtain ⟨t,ht⟩ := graph_injection (action a h).moveSubset f hf onto move
  exact assemble u hu (v ∘ f) (hv.comp hf) (v ∘ f ∘ r) (hv.comp (hf.comp hr))
    (z ∘ g ∘ t) (hz.comp (hg.comp ht))

end ZFF.Small

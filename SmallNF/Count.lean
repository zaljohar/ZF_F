import ZFF.GraphSize
import ZFF.Ultraproduct
import ZFF.Game
import SmallNF.Carrier
import ZFF.Lower

/-!
Size of the section space and its quotient. Encode a section by its graph.
In the other direction, every predicate on the palette can be cut into
bounded parts, one per natural index, whose codes recover the predicate
even modulo a filter containing all tails. The final strategy hull admits
a separate countable coding.
-/

namespace ZFF.Ray

private def atSlot (i : Nat) (c : Color) : Color :=
  FiniteWord.pack [.inl i,.inr c]

private theorem atSlot_inj {i j : Nat} {x y : Color} (e : atSlot i x = atSlot j y) :
    i = j ∧ x = y := by
  have h := FiniteWord.pack_inj e
  simpa using h

variable {M : Nat → Type}

/-- Dependent sections of palette-sized carriers are coded by predicates
on the original palette. -/
theorem section_code (small : ∀ i, ∃ f : M i → Color, Function.Injective f) :
    ∃ k : ((i : Nat) → M i) → (Color → Prop), Function.Injective k := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice small
  let k (x : ∀ i, M i) (c : Color) := ∃ i, atSlot i (f i (x i)) = c
  refine ⟨k,?_⟩
  intro x y h
  funext i
  obtain ⟨j,e⟩ := (show k y (atSlot i (f i (x i))) from
    Eq.mp (congrFun h _) ⟨i,rfl⟩)
  obtain rfl := (atSlot_inj e).1
  exact (hf j (atSlot_inj e).2).symm

theorem uprod_code (D : FreeFilter) (small : ∀ i, ∃ f : M i → Color, Function.Injective f) :
    ∃ k : UProd D M → (Color → Prop), Function.Injective k := by
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice (UProd.surj D (M := M))
  obtain ⟨k,hk⟩ := section_code small
  refine ⟨k ∘ s,?_⟩
  intro x y h
  exact (hs x).symm.trans ((congrArg (UProd.mk D) (hk h)).trans (hs y))

private def trace (i : Nat) (p : Color → Prop) : I i → Prop :=
  fun t => ∃ c, ray c ≤ i ∧ colorCode c = t ∧ p c

private theorem read_trace {i : Nat} {c : Color} (hc : ray c ≤ i) (p : Color → Prop) :
    trace i p (colorCode c) ↔ p c := by
  constructor
  · rintro ⟨d,hd,e,h⟩
    have ed : d = c := colorCode_inj (b:=i) (fun t => False.elim ((Nat.not_lt.mpr hd) t))
      (fun t => False.elim ((Nat.not_lt.mpr hc) t)) e
    exact ed ▸ h
  · exact fun h => ⟨c,hc,rfl,h⟩

/-- A matching lower bound holds whenever each stage carries at least
the predicates on its own tip alphabet. -/
theorem uprod_lower (D : FreeFilter)
    (large : ∀ i, ∃ f : (I i → Prop) → M i, Function.Injective f) :
    ∃ k : (Color → Prop) → UProd D M, Function.Injective k := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice large
  let s (p : Color → Prop) (i : Nat) := f i (trace i p)
  refine ⟨fun p => UProd.mk D (s p),?_⟩
  intro p q eq
  funext c
  have h := D.inter ((UProd.mk_eq D _ _).mp eq) (D.tail (ray c))
  apply Classical.byContradiction
  intro hp
  apply D.bot
  apply D.mono h
  rintro i ⟨e,b⟩
  have t : trace i p = trace i q := hf i e
  exact hp (propext ((read_trace b p).symm.trans
    ((Iff.of_eq (congrFun t _)).trans (read_trace b q))))

end ZFF.Ray

namespace ZFF.Strategy

variable {M I : Type} {B : Base M} {S P : M}

/-- An element of the final strategy hull is specified by the stage and
the position in its finite list. -/
theorem hull_code (G : Strategy B S P I) (f : Nat → List M → M) :
    ∃ k : Subtype (G.inside f) → Nat, Function.Injective k := by
  have indexed (x : Subtype (G.inside f)) :
      ∃ ij : Nat × Nat, (G.stages f ij.1).l[ij.2]? = some x.val := by
    obtain ⟨n,hn⟩ := x.property
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hn
    exact ⟨(n,j),hj⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice indexed
  let code (p : Nat × Nat) : Ray.I 0 := Ray.join (Ray.natCode p.1) (Ray.natCode p.2)
  refine ⟨fun x => code (g x), ?_⟩
  intro x y e
  have i : g x = g y :=
    Prod.ext (Ray.natCode_inj (Ray.join_inj e).1) (Ray.natCode_inj (Ray.join_inj e).2)
  have h := hg x
  rw [i,hg y] at h
  exact Subtype.ext (Option.some.inj h).symm

end ZFF.Strategy

namespace ZFF.Small
open Ray

/-- A single admitted colour suffices. The tag of a stage-one vertex
retains an arbitrary stage-zero colour even when the cut is small. -/
private def marked (h : Nat → Nat) (c : Color) : Vtx :=
  ⟨1,⟨.high 0 (h 0), .inr (.inr ⟨c,.inl 0,[]⟩), []⟩⟩

private theorem marked_inj (h : Nat → Nat) : Function.Injective (marked h) := by
  intro c d e
  have k : some (Universal.initial c) = some (Universal.initial d) := congrArg Universal.readTag e
  exact Universal.initial_inj (Option.some.inj k)

theorem carrier_lower (a : Nat) (h : Nat → Nat) :
    ∃ f : Color → D a h, Function.Injective f := by
  let tag := fun _ : I a => False
  have hv (c : Color) : ∀ y ∈ [marked h c], region h y := by
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact Nat.le_succ (h 0)
  let pt (c : Color) : X a h := ⟨_,Graph.Record.valid_single _ tag [marked h c] (hv c)⟩
  refine ⟨fun c => D.atom (pt c),?_⟩
  intro c d e
  have l := Graph.Record.single_inj tag (congrArg Subtype.val (D.atom.inj e))
  exact marked_inj h (List.cons.inj l).1

theorem product_lower (D₀ : FreeFilter) (a : Nat → Nat) (h : Nat → Nat → Nat) :
    ∃ f : (Color → Prop) → UProd D₀ (fun i => D (a i) (h i)), Function.Injective f := by
  apply uprod_lower
  intro i
  obtain ⟨k,hk⟩ := carrier_lower (a i) (h i)
  refine ⟨fun p => k (.tip (i+1) p),?_⟩
  intro p q e
  exact eq_of_heq (Color.tip.inj (hk e)).2

end ZFF.Small

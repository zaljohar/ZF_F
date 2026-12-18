import ZFF.CappedFactor
import ZFF.VertexWord

/-!
# Bounding the tagged structure at one depth

All graph vertices, lower and upper points, pair objects and supported
relations on the two sorts can be injected into the final index set of
the finite table. This is a bound on carrier codes. It does not assert
that all auxiliary power sets are themselves at that same level.
-/

namespace ZFF.Capped
open Graph Tagged

variable [T : Tower]

/-- No high ray index requires a further power-set level. -/
theorem visible (c : Color) : Bound T.top c := by
  cases c with
  | tip i t =>
    intro h
    exact False.elim ((Nat.not_lt.mpr (Nat.le_of_lt_succ i.isLt)) h)
  | high _ _ => exact fun _ => Nat.succ_pos _

private noncomputable def letter : Nat ⊕ Color → I T.top
  | .inl n => join (natCode 0) (natCode n)
  | .inr c => join (natCode 1) (colorCode c)

private theorem letter_inj : Function.Injective letter := by
  rintro (n|c) (m|d) e
  · exact congrArg Sum.inl (natCode_inj (join_inj e).2)
  · exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj e).1))
  · exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj e).1).symm)
  · exact congrArg Sum.inr (colorCode_inj (Nat.le_refl T.top)
      (visible c) (visible d) (join_inj e).2)

private def listCode {A : Type} (f : A → I T.top) (xs : List A) : I T.top :=
  word (xs.map f)

private theorem listCode_inj {A : Type} {f : A → I T.top} (hf : Function.Injective f) :
    Function.Injective (listCode f) := by
  intro l r h
  have e := word_inj h
  clear h
  induction l generalizing r with
  | nil => simpa using e.symm
  | cons x l ih =>
    cases r with
    | nil => contradiction
    | cons y r =>
      obtain ⟨u,v⟩ := List.cons.inj e
      rw [hf u,ih v]

/-- Vertices at all birth stages fit into a single level. -/
theorem vertex_bound : ∃ f : Vtx → I T.top, Function.Injective f :=
  ⟨listCode letter ∘ Universal.vertexWord,
    (listCode_inj letter_inj).comp Universal.vertexWord_inj⟩

/-- Each tag has an available promotion and the finite presentation
has a code over that same level. -/
theorem point_bound (a : Nat) (h : Nat → Nat) (ha : a < T.top) :
    ∃ f : X a h → I T.top, Function.Injective f := by
  obtain ⟨u,hu⟩ := vertex_bound
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice (fun x : X a h => x.val.has_presentation)
  let f (x : X a h) := join (promoteSet ha (Nat.le_refl _) x.val.tag)
    (listCode (listCode u) (p x))
  refine ⟨f,?_⟩
  intro x y e
  have t := promoteSet_inj ha (Nat.le_refl _) (join_inj e).1
  have l := listCode_inj (listCode_inj hu) (join_inj e).2
  have pr := hp x
  rw [l] at pr
  exact Subtype.ext (Record.same_presentation pr (hp y) t)

/-!
## Equivariant pairing without increasing the ray alphabet

Left names are doubled, while a nonempty right name is encoded by
preserving its head and doubling its tail. The two classes have opposite
parities. The tag contains both original tags and the bit for the empty
name on the right. Every operation commutes with moving vertices.
-/
namespace RecPair
variable {a : Nat} {W : Type}
private def emptyBit (a : Nat) (p : Prop) : I a → Prop := fun _ => p
private def bitJoin (a : Nat) : (I a → Prop) → (I a → Prop) → (I a → Prop) :=
  (T.codes (atIndex a)).power.pair

private theorem bitJoin_inj {u v w z : I a → Prop} (e : bitJoin a u v = bitJoin a w z) :
    u = w ∧ v = z := (T.codes (atIndex a)).power.faithful e
private def dup (l : List W) := l ++ l

omit T in
private theorem dup_eq {u v : List W} (h : dup u = dup v) : u = v := by
  have h' := congrArg List.length h
  simp only [dup, List.length_append] at h'
  exact List.append_inj_left h (by omega)

omit T in
private theorem disjoint {u v : List W} {x : W} : dup u ≠ x :: dup v := by
  intro h
  have h' := congrArg List.length h
  simp only [dup, List.length_append, List.length_cons] at h'
  omega

private def odd : List W → List W
  | [] => []
  | x :: l => x :: dup l

def pair (r s : Record W (I a)) : Record W (I a) where
  tag := bitJoin a r.tag (bitJoin a s.tag (emptyBit a (s.names [])))
  names e := (∃ l, r.names l ∧ dup l = e) ∨ (∃ x l, s.names (x::l) ∧ x::dup l = e)
  finite := by
    obtain ⟨R,hR⟩ := r.finite
    obtain ⟨S,hS⟩ := s.finite
    refine ⟨R.map dup ++ S.map odd,?_⟩
    rintro _ (⟨l,hl,rfl⟩|⟨x,l,hl,rfl⟩)
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨l,hR l hl,rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x::l,hS _ hl,rfl⟩))

private theorem left_read (r s : Record W (I a)) (e : List W) :
    (pair r s).names (dup e) ↔ r.names e := by
  constructor
  · rintro (⟨l,hl,h⟩|⟨x,l,_,h⟩)
    · exact dup_eq h ▸ hl
    · exact False.elim (disjoint h.symm)
  · exact fun h => .inl ⟨e,h,rfl⟩

private theorem right_read (r s : Record W (I a)) (x : W) (e : List W) :
    (pair r s).names (x::dup e) ↔ s.names (x::e) := by
  constructor
  · rintro (⟨l,_,h⟩|⟨y,l,hl,h⟩)
    · exact False.elim (disjoint h)
    · obtain ⟨rfl,h'⟩ := List.cons.inj h
      exact dup_eq h' ▸ hl
  · exact fun h => .inr ⟨x,e,h,rfl⟩

theorem pair_inj {r s t u : Record W (I a)} (eq : pair r s = pair t u) :
    r = t ∧ s = u := by
  have e := bitJoin_inj (a := a) (congrArg Record.tag eq)
  have k := bitJoin_inj (a := a) e.2
  constructor
  · refine Record.ext e.1 fun l => ?_
    rw [← left_read r s l,eq,left_read]
  · refine Record.ext k.1 fun l => ?_
    cases l with
    | nil => exact Iff.of_eq (congrFun k.2 (natCode (b:=a) 0))
    | cons x l => rw [← right_read r s x l,eq,right_read]

theorem pair_valid {r s : Record W (I a)} {U : W → Prop}
    (hr : ValidRecord U r) (hs : ValidRecord U s) : ValidRecord U (pair r s) := by
  rintro _ (⟨l,hl,rfl⟩|⟨x,l,hl,rfl⟩) w hw
  · exact hr l hl w ((List.mem_append.mp hw).elim id id)
  · apply hs _ hl w
    rcases List.mem_cons.mp hw with h|h
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons.mpr (.inr ((List.mem_append.mp h).elim id id))

theorem pair_map (r s : Record W (I a)) (g : W → W) :
    (pair r s).map g = pair (r.map g) (s.map g) := by
  apply Record.ext
  · have e : s.names [] = (s.map g).names [] := by
      apply propext
      constructor
      · exact fun h => ⟨[],h,rfl⟩
      · rintro ⟨l,hl,h⟩
        exact (List.map_eq_nil_iff.mp h) ▸ hl
    simp only [pair,e,show (r.map g).tag = r.tag from rfl,show (s.map g).tag = s.tag from rfl]
    rfl
  intro v
  constructor
  · rintro ⟨_,(⟨l,hl,rfl⟩|⟨x,l,hl,rfl⟩),rfl⟩
    · exact .inl ⟨l.map g,⟨l,hl,rfl⟩,List.map_append.symm⟩
    · exact .inr ⟨g x,l.map g,⟨x::l,hl,rfl⟩,by simp [dup]⟩
  · rintro (⟨_,⟨l,hl,rfl⟩,rfl⟩|⟨x,l,⟨k,hk,h⟩,rfl⟩)
    · exact ⟨_,.inl ⟨l,hl,rfl⟩,List.map_append⟩
    · cases k with
      | nil => simp at h
      | cons y t =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact ⟨_,.inr ⟨y,t,hk,rfl⟩,by simp [dup]⟩

end RecPair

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


private theorem assemble (u : X a h → I T.top) (hu : Function.Injective u)
    (v : (action a h).Supported → I T.top) (hv : Function.Injective v)
    (r : (frame a h).Graph → I T.top) (hr : Function.Injective r)
    (t : (nextFrame a h).Graph → I T.top) (ht : Function.Injective t) :
    ∃ f : D a h → I T.top, Function.Injective f := by
  let f : D a h → Nat × I T.top
    | .atom x => (0,u x)
    | .upper y => (1,v y)
    | .loPair x y => (2,join (u x) (u y))
    | .hiPair x y => (3,join (v x) (v y))
    | .loRel x => (4,r x)
    | .hiRel y => (5,t y)
    | .s => (6,natCode 0)
    | .p => (7,natCode 0)
  have hi : Function.Injective f := by
    intro x y e
    cases x <;> cases y <;> simp [f] at e ⊢
    · exact hu e
    · exact hv e
    · exact ⟨hu (join_inj e).1,hu (join_inj e).2⟩
    · exact ⟨hv (join_inj e).1,hv (join_inj e).2⟩
    · exact hr e
    · exact ht e
  refine ⟨fun x => join (natCode (f x).1) (f x).2,?_⟩
  intro x y e
  exact hi (Prod.ext (natCode_inj (join_inj e).1) (join_inj e).2)

/-- The bound covers every point, pair and graph sort at both levels. -/
theorem carrier_bound (a b c d : Nat) (ab : a < b) (bc : b < c) (cd : c < d)
    (cap : d ≤ T.top) :
    ∃ f : D a (highCut b c d) → I T.top, Function.Injective f := by
  let h := highCut b c d
  let k := fun i => h i - 1
  have single (i : Nat) : k i = 0 ↔ i ≤ c := by
    change (fun i => highCut b c d i - 1) i = 0 ↔ _
    rw [cut_next (d := d) bc]
    unfold low
    (repeat' split) <;> omega
  obtain ⟨u,hu⟩ := point_bound a h (by omega)
  obtain ⟨v,hv⟩ := point_bound b k (by omega)
  obtain ⟨z,hz⟩ := point_bound c (fun i => k i - 1) (by omega)
  obtain ⟨f,hf,onto,move⟩ := powerBijection a b h ab (by omega) (cut_zero b c d)
  obtain ⟨g,hg,_,_⟩ := powerBijection b c k bc (by omega) single
  obtain ⟨r,hr⟩ := graph_injection (action a h).point (fun x : X a h => x)
    (fun _ _ e => e) (fun x => ⟨x,rfl⟩) (fun _ _ => rfl)
  obtain ⟨t,ht⟩ := graph_injection (action a h).moveSubset f hf onto move
  exact assemble u hu (v ∘ f) (hv.comp hf) (v ∘ f ∘ r) (hv.comp (hf.comp hr))
    (z ∘ g ∘ t) (hz.comp (hg.comp ht))


end ZFF.Capped

namespace ZFF.Small
open Capped Tagged

/-- For each prescribed finite game depth, the carrier of a winning
tagged structure fits in the indicated finite iterate of the power set
of Nat. In particular, this proof has no input family of large factors. -/
theorem cappedBoundedFactor (n : Nat) :
    ∃ l : List (EF.Color n), (∀ x, x ∈ l) ∧
      ∃ (A : Type) (F : Finite n), FinitePower (2 ^ (2 ^ l.length)) A ∧
        (∃ f : F.M → A, Function.Injective f) := by
  obtain ⟨l,cover⟩ := EF.finiteColor n
  obtain ⟨T,ht,powers⟩ := Tower.exists_levels (2 ^ (2 ^ l.length))
  letI : Tower := T
  obtain ⟨a,b,c,d,ab,bc,cd,cap,w,win⟩ := cappedFactorFrom n l cover (by rw [ht]; exact Nat.le_refl _)
  let h := highCut b c d
  refine ⟨l,cover,I T.top,⟨D a h,base a h,.s,.p,w,win⟩,?_,carrier_bound a b c d ab bc cd cap⟩
  have step := powers (atIndex T.top)
  have height : (atIndex T.top).val = 2 ^ (2 ^ l.length) :=
    (Nat.min_self T.top).trans ht
  rw [height] at step
  exact step

end ZFF.Small

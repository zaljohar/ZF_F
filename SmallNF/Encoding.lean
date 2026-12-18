import ZFF.Palette
import ZFF.Records

/-!
## Finite data over the ray palette

A word can carry two words by recording the length of its first component.
All record tags are themselves letters at the next finite ray. Even though
a record uses an arbitrary predicate as its family of names, a finite
listing suffices, so the code needs no power set of the vertex type.
-/
namespace ZFF.Small
open Ray

private def pack (u v : List Color) : List Color :=
  .high 0 u.length :: (u ++ v)

private theorem unpack {u v x y : List Color} (e : pack u v = pack x y) :
    u = x ∧ v = y := by
  have h := List.cons.inj e
  exact List.append_inj h.2 (Color.high.inj h.1).2

theorem pair_code {X Y : Type} (f : X → List Color) (hi : Function.Injective f)
    (g : Y → List Color) (hj : Function.Injective g) :
    ∃ k : X × Y → List Color, Function.Injective k := by
  refine ⟨fun p => pack (f p.1) (g p.2), ?_⟩
  intro p q e
  exact Prod.ext (hi (unpack e).1) (hj (unpack e).2)

private def row {X : Type} (f : X → List Color) : List X → List Color
  | [] => []
  | x :: xs => pack (f x) (row f xs)

theorem lists_code {X : Type} (f : X → List Color) (hi : Function.Injective f) :
    ∃ g : List X → List Color, Function.Injective g := by
  refine ⟨row f, ?_⟩
  intro l r h
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => simp [row,pack] at h
  | cons x xs ih =>
    cases r with
    | nil => simp [row,pack] at h
    | cons y ys =>
      rw [row,row] at h
      rw [hi (unpack h).1, ih (unpack h).2]

private theorem exact_listing {W J : Type} (r : Graph.Record W J) :
    ∃ es : List (List W), ∀ e, r.names e ↔ e ∈ es := by
  classical
  obtain ⟨es,h⟩ := r.finite
  refine ⟨es.filter (fun e => decide (r.names e)),fun e => ?_⟩
  rw [List.mem_filter,decide_eq_true_iff]
  exact ⟨fun he => ⟨h e he,he⟩, fun he => he.2⟩

theorem records_code {W : Type} (f : W → List Color) (hi : Function.Injective f)
    (a : Nat) : ∃ g : Graph.Record W (I a) → List Color, Function.Injective g := by
  obtain ⟨u,hu⟩ := lists_code f hi
  obtain ⟨v,hv⟩ := lists_code u hu
  obtain ⟨ls,hl⟩ := Classical.axiomOfChoice (exact_listing (W := W) (J := I a))
  refine ⟨fun r => Color.tip (a+1) r.tag :: v (ls r), ?_⟩
  intro r s he
  have h := List.cons.inj he
  have ht : r.tag = s.tag := eq_of_heq (Color.tip.inj h.1).2
  apply Graph.Record.ext ht
  intro e
  rw [hl r e,hl s e,hv h.2]

private def topRay : List Color → Nat
  | [] => 0
  | x :: xs => max (ray x) (topRay xs)

private theorem finite_bound (xs : List Color) : ∀ x ∈ xs, ray x ≤ topRay xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rw [topRay]
    rcases List.mem_cons.mp hy with rfl|t
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih y t) (Nat.le_max_right _ _)

private theorem read_letters (b : Nat) (xs ys : List Color)
    (hx : ∀ x ∈ xs, ray x ≤ b) (hy : ∀ y ∈ ys, ray y ≤ b)
    (h : xs.map (colorCode (b := b)) = ys.map (colorCode (b := b))) : xs = ys := by
  have vis {z : Color} (hz : ray z ≤ b) : Bound b z :=
    fun l => False.elim (Nat.not_lt.mpr hz l)
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hxy := List.cons.inj h
      have e := colorCode_inj (vis (hx x (.head _))) (vis (hy y (.head _))) hxy.1
      have t := ih ys (fun z hz => hx z (.tail _ hz)) (fun z hz => hy z (.tail _ hz)) hxy.2
      rw [e,t]

/-- A finite list of letters can be recoded as one letter in the original
palette. Each list admits its own finite bound on ray numbers. -/
theorem color_compress : ∃ f : List Color → Color, Function.Injective f := by
  let enc (b : Nat) (xs : List Color) := Color.tip b (word (xs.map (colorCode (b := b))))
  refine ⟨fun xs => enc (topRay xs) xs, ?_⟩
  intro xs ys h
  have e := (Color.tip.inj h).1
  change enc (topRay xs) xs = enc (topRay ys) ys at h
  rw [← e] at h
  apply read_letters (topRay xs) xs ys (finite_bound xs)
  · rw [e]
    exact finite_bound ys
  · exact word_inj (eq_of_heq (Color.tip.inj h).2)

open Graph

/-!
## Equivariant pairing without increasing the ray alphabet

Left names are doubled, while a nonempty right name is encoded by
preserving its head and doubling its tail. The two classes have opposite
parities. The tag contains both original tags and the bit for the empty
name on the right. Every operation commutes with moving vertices.
-/
namespace RecPair
variable {a : Nat} {W : Type}
private def emptyBit (a : Nat) (p : Prop) : I (a+1) := fun _ => p
private def dup (l : List W) := l ++ l

private theorem dup_eq {u v : List W} (h : dup u = dup v) : u = v := by
  have h' := congrArg List.length h
  simp only [dup, List.length_append] at h'
  exact List.append_inj_left h (by omega)

private theorem disjoint {u v : List W} {x : W} : dup u ≠ x :: dup v := by
  intro h
  have h' := congrArg List.length h
  simp only [dup, List.length_append, List.length_cons] at h'
  omega

private def odd : List W → List W
  | [] => []
  | x :: l => x :: dup l

def pair (r s : Record W (I a)) : Record W (I a) where
  tag := join (b := a+1) r.tag (join (b := a+1) s.tag (emptyBit a (s.names [])))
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
  have e := join_inj (b := a+1) (congrArg Record.tag eq)
  have k := join_inj (b := a+1) e.2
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
end ZFF.Small

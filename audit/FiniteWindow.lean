import ZFF.Types
import ZFF.Pigeonhole

/-!
A finite interval suffices for the two overlapping triples test.
For an m-entry cover of the colours, both rows are restricted to
[0, 2^(2^m) + 1). No value of the colouring outside that interval
is used. Duplicate colours in the cover are allowed.
-/

namespace ZFF

universe u
variable {α : Type u}

private def tables : List α → List (α → Prop)
  | [] => [fun _ => False]
  | a :: l => tables l ++ (tables l).map (fun q x => x = a ∨ q x)

private theorem tables_length (l : List α) : (tables l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tables, ih, Nat.pow_succ, Nat.mul_two]

private theorem tables_restrict (l : List α) (p : α → Prop) :
    ∃ q ∈ tables l, ∀ x, q x ↔ x ∈ l ∧ p x := by
  induction l with
  | nil => exact ⟨fun _ => False, by simp [tables], by simp⟩
  | cons a l ih =>
    obtain ⟨q,hq,eq⟩ := ih
    by_cases ha : p a
    · refine ⟨fun x => x = a ∨ q x, List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨q,hq,rfl⟩)), ?_⟩
      intro x
      by_cases e : x = a
      · simp [e, ha]
      · simp [e, eq]
    · refine ⟨q,List.mem_append.mpr (.inl hq),?_⟩
      intro x
      by_cases e : x = a
      · simp [e, eq, ha]
      · simp [e, eq]

private theorem tables_cover {l : List α} (h : ∀ x, x ∈ l) (p : α → Prop) :
    p ∈ tables l := by
  obtain ⟨q,hq,eq⟩ := tables_restrict l p
  have e : q = p := funext fun x => propext (by simpa [h x] using eq x)
  exact e ▸ hq

private theorem repeatBefore (l : List α) (h : ∀ x, x ∈ l) (f : Nat → α)
    {N : Nat} (hn : l.length < N) :
    ∃ a b, a < b ∧ b < N ∧ f a = f b := by
  apply Classical.byContradiction
  intro bad
  have nd : ((List.range N).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun {a b} _ hb hab e => bad ⟨a,b,hab,List.mem_range.mp hb,e⟩
  have le := nd.length_le_of_subset (l₂ := l) (fun {_} _ => h _)
  exact (Nat.not_le.mpr hn) (by simpa using le)

/-- A computable finite window bound from the length of a covering list. -/
def windowBound (m : Nat) : Nat := 2 ^ (2 ^ m) + 1

theorem adjacentTriplesBound (l : List α) (h : ∀ x, x ∈ l)
    (f : Nat → Nat → Nat → α) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < windowBound l.length ∧
      f a b c = f b c d := by
  let N := windowBound l.length
  let row (a b : Nat) (v : α) := ∃ c, b < c ∧ c < N ∧ f a b c = v
  let outer (a : Nat) (q : α → Prop) := ∃ b, a < b ∧ b < N ∧ row a b = q
  have hn : (tables (tables l)).length < N := by
    rw [tables_length, tables_length]
    exact Nat.lt_succ_self _
  obtain ⟨a,b,hab,hb,e⟩ :=
    repeatBefore _ (tables_cover (tables_cover h)) outer hn
  have w : outer a (row a b) := ⟨b,hab,hb,rfl⟩
  obtain ⟨c,hbc,hc,ec⟩ := (congrFun e _).mp w
  have v : row a b (f a b c) := ⟨c,hbc,hc,rfl⟩
  obtain ⟨d,hcd,hd,ed⟩ := (congrFun ec _).mpr v
  exact ⟨a,b,c,d,hab,hbc,hcd,hd,ed.symm⟩

theorem finiteWindow (h : FiniteCover α) :
    ∃ N : Nat, ∀ f : Nat → Nat → Nat → α,
      ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < N ∧ f a b c = f b c d := by
  obtain ⟨l,hl⟩ := h
  exact ⟨windowBound l.length, adjacentTriplesBound l hl⟩

end ZFF

/-- Choose the horizon before constructing the coloured graph. -/
theorem ZFF.gameWindow (n : Nat) :
    ∃ N : Nat, ∀ f : Nat → Nat → Nat → ZFF.EF.Color n,
      ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < N ∧ f a b c = f b c d :=
  ZFF.finiteWindow (ZFF.EF.finiteColor n)

#print axioms ZFF.adjacentTriplesBound
#print axioms ZFF.gameWindow

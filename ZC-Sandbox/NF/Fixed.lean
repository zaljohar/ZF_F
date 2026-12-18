import NF.Bounds
import ZF.CodeSound

/-!
# A single finite fragment for all externally bounded certificates

The set of ZC axioms used below does not depend on the external depth.
Its existence follows from finite support applied only to statements
about coding and the elementary operations. A local restriction on a
standard finite tree can then be constructed by adjoining finitely many
elements. This still gives a family of conclusions, one for each depth.
-/

namespace ZF.Code.Finite
open SetAx Compile
variable {M : Type} {s : Str M}

/-- A first-order description of the exact operations used in local
restriction, together with the existence of a least domain of trees. -/
def Elementary (r : Str M) :=
  (∀ a b c d, r.pair a b = r.pair c d ↔ a = c ∧ b = d) ∧
  (∀ a b, ¬ r.pair a b = r.zero) ∧
  (∀ x, ¬ r.mem x r.zero) ∧
  (∀ x y, ∃ z, ∀ t, r.mem t z ↔ r.mem t x ∨ r.mem t y) ∧
  (∀ x a, ∃ z, ∀ t, r.mem t z ↔ r.mem t x ∨ t = a) ∧
  ∃ D, Domain r D

theorem elementary_local (e : Elementary s) : LocalSpace s :=
  ⟨⟨fun {_ _ _ _} => e.1 _ _ _ _,e.2.1⟩,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1⟩

def elementaryQ : Sentence (fun r => ¬ Elementary r) := by reify_fo
theorem elementary_closed : elementaryQ.form.Closed := by check_fo_closed

def AllElementary := purify (neg (existsCoding elementaryQ.form))
theorem elem_pure : PureForm AllElementary ∧ AllElementary.Closed :=
  ⟨purify_pure _,purify_closed ⟨existsCoding_closed elementary_closed,trivial⟩⟩

theorem elem_iff (d : Erase.Defined s) (v : Nat → M) :
    AllElementary.eval s v ↔
      ∀ H G t, Admissible s H G → Interprets s H G t → Elementary t := by
  rw [AllElementary,eval_purify d,evNeg,existsCoding_iff elementaryQ]
  constructor
  · intro e H G t a it
    exact Classical.byContradiction fun no => e ⟨H,G,t,a,it,no⟩
  · rintro all ⟨H,G,t,a,it,no⟩
    exact no (all H G t a it)

theorem zc_all_elementary : Proves PureZC AllElementary := by
  apply complete
  intro X _ u hu v
  obtain ⟨r,eq,h⟩ := PureModels.expand hu
  apply (Erase.pure_eval eq elem_pure.1).mpr
  apply (elem_iff h.defined v).mpr
  intro H G t a it
  have c := codeSpace h a it
  exact ⟨fun _ _ _ _ => c.free.inj, c.free.ne, c.empty,c.binUnion,c.adjoin,domain_exists c⟩

theorem fragment_bound (hn : ¬ Direct.DB.Derives [] .bot)
    {T : Form → Prop} (he : T extensionality) (hz : T emptySet) (hp : T pairing)
    (p : Proves T AllElementary) (n : Nat) : Proves T (NoDepth n) := by
  apply complete
  intro X _ u hu v
  obtain ⟨r,eq,d⟩ := expand_basic (s:=u) (hu _ he _) (hu _ hz _) (hu _ hp _)
  have e := (elem_iff d v).mp ((Erase.pure_eval eq elem_pure.1).mp (sound p X u hu v))
  apply (Erase.pure_eval eq (depth_sentence n).1).mpr
  rw [NoDepth,eval_purify d,evNeg,existsCoding_iff (denied n)]
  rintro ⟨H,G,t,a,it,bad⟩
  apply bad
  rintro z dep ⟨_,_,_,g⟩
  exact hn (local_derivation (elementary_local (e H G t a it))
    (generated_iff_depth.mpr ⟨n,dep⟩) g)

/-- The same finite list proves existence of a coding, adequacy of the
elementary operations for all codings, and every standard-depth cutoff.
The fragment is obtained by a proof of existence in Prop. -/
theorem fixed_fragment (hn : ¬ Direct.DB.Derives [] .bot) :
    ∃ A : List Form, (∀ q ∈ A, PureZC q) ∧
      Proves (fun q => q ∈ A) CodingExists ∧ Proves (fun q => q ∈ A) AllElementary ∧
      ∀ n : Nat, Proves (fun q => q ∈ A) (NoDepth n) := by
  obtain ⟨B,bb,b⟩ := zc_coding.finite_support
  obtain ⟨C,cc,c⟩ := zc_all_elementary.finite_support
  let A := extensionality :: emptySet :: pairing :: (B ++ C)
  have op : Proves (fun q => q ∈ A) AllElementary :=
    c.mono (fun _ m => .tail _ (.tail _ (.tail _ (List.mem_append.mpr (.inr m)))))
  refine ⟨A,?_,b.mono (fun _ m => .tail _ (.tail _ (.tail _ (List.mem_append.mpr (.inl m))))),
    op,fragment_bound hn (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) op⟩
  intro q hq
  simp only [A,List.mem_cons,List.mem_append] at hq
  rcases hq with rfl|rfl|rfl|m|m
  · exact .base .ext
  · exact .base .empty
  · exact .base .pair
  · exact bb _ m
  · exact cc _ m

end ZF.Code.Finite

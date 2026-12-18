import ZCNF

/-! Seven checks on the original reductions, followed by seven on the uniform conclusion. -/
namespace ZF.CheckZC
open Code Code.Finite Stage
set_option maxHeartbeats 15000000
set_option maxRecDepth 35000

/-- 1. Exact inventory of object axioms, in both directions. -/
theorem axiom_inventory (p : Form) :
    PureZC p ↔
    (p = SetAx.extensionality ∨ p = SetAx.emptySet ∨ p = SetAx.pairing ∨
     p = SetAx.unionAx ∨ p = SetAx.power ∨ p = SetAx.infinityAx ∨
     p = SetAx.foundation ∨ p = SetAx.choice) ∨
    (∃ q, PureForm q ∧ p = SetAx.sep q) := by
  constructor
  · intro hp
    cases hp with
    | base h =>
      left
      cases h
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
    | sep q h => exact .inr ⟨q,h,rfl⟩
  · rintro ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|⟨q,h,rfl⟩)
    · exact .base .ext
    · exact .base .empty
    · exact .base .pair
    · exact .base .union
    · exact .base .power
    · exact .base .inf
    · exact .base .foundation
    · exact .base .choice
    · exact .sep q h

variable {M : Type} {s t : Str M}

/-- 2. Auxiliary symbols may be changed arbitrarily. -/
theorem membership_only (hm : s.mem = t.mem) (v : Nat → M) (n : Nat) :
    (PureModels s ↔ PureModels t) ∧
    (NFConsistency.eval s v ↔ NFConsistency.eval t v) ∧
    ((NoDepth n).eval s v ↔ (NoDepth n).eval t v) ∧
    (HeightInduction.eval s v ↔ HeightInduction.eval t v) ∧
    (Arena.Horizon.eval s v ↔ Arena.Horizon.eval t v) ∧
    (LinkExistence.eval s v ↔ LinkExistence.eval t v) :=
  ⟨⟨fun h => h.transfer hm,fun h => h.transfer hm.symm⟩,
   Erase.pure_eval hm consistency_pure, Erase.pure_eval hm (depth_sentence n).1,
   Erase.pure_eval hm induction_pure.1, Erase.pure_eval hm Arena.horizon_pure.1,
   Erase.pure_eval hm links_is_sentence.1⟩

/-- 3. A single horizon works for two independently supplied arena inputs. -/
theorem same_horizon (h : Models s) :
    ∃ N, Omega s N ∧ ∀ d, s.mem d N → ∃ n, s.mem n N ∧ Ray.WithPalette s N n ∧
      ∀ P A P' A', (∃ X, Arena.Positions s d n P A X) ∧
        (∃ Y, Arena.Positions s d n P' A' Y) := by
  obtain ⟨N,oN,g⟩ := Arena.horizon h
  refine ⟨N,oN,?_⟩
  intro d hd
  obtain ⟨n,hn,p,play⟩ := g d hd
  refine ⟨n,hn,p,?_⟩
  intro P A Q B
  obtain ⟨X,_,_,_,_,_,hx,_⟩ := play P A s.zero
  obtain ⟨Y,_,_,_,_,_,hy,_⟩ := play Q B s.zero
  exact ⟨⟨X,hx⟩,⟨Y,hy⟩⟩

/-- 4. The simultaneous shift has one image for an element across all
rank pairs. The existence of a witness is explicitly conditional. -/
theorem common_images (w : LinkWitnesses s) :
    ∃ b u E f, (∃ x, s.mem x u) ∧ Iter.Permutation s u f ∧
      ∀ x y, s.mem x u → s.mem y u →
        ∃ z a, s.mem z u ∧ s.mem a u ∧ Iter.graph s f x z ∧ Iter.graph s f y a ∧
          ∀ i j, (store s b).num i → (store s b).num j →
            (Iter.edge s E i j x y ↔ Iter.edge s E (su s i) (su s j) z a) := by
  obtain ⟨_,b,u,E,f,_,_,_,_,_,ne,perm,shift,_⟩ := w
  refine ⟨b,u,E,f,ne,perm,?_⟩
  intro x y hx hy
  obtain ⟨z,hz,xz⟩ := perm.1 x hx
  obtain ⟨a,ha,ya⟩ := perm.1 y hy
  exact ⟨z,a,hz,ha,xz,ya,fun i j hi hj => (shift i j x y z a hi hj hx hy hz ha xz ya).symm⟩

/-- 5. Admissible codings exist, and the cutoff theorem applies to
every such coding and its actual least domain. -/
theorem every_coding (h : Models s) :
    (∃ H G, Admissible s H G) ∧ ∀ H G u, Admissible s H G → Interprets s H G u →
      (∃ D, Domain u D) ∧ ∀ n z, Depth u n z → ¬ Refutes u z := by
  letI : Nonempty M := ⟨s.zero⟩
  refine ⟨exists_admissible h,?_⟩
  intro H G u a it
  refine ⟨domain_exists (codeSpace h a it),?_⟩
  intro n
  exact (depth_iff h n _).mp (sound (ZCNF.zc_each_bound n) M s h.reduct (fun _ => s.zero))
    H G u a it

/-- 6. In a countermodel the successor clause must fail at a
nonstandard predecessor, for every admissible coding and ranking. -/
theorem bad_successor (h : Models s) (v : Nat → M) (bad : ¬ NFConsistency.eval s v)
    {H G N A B : M} (a : Admissible s H G) (it : Interprets s H G t)
    (oN : Omega s N) (r : Ranked s N H G B) (e : BadSet s t H A) :
    ∃ k l, s.mem k N ∧ ¬ Numeral s k ∧ Succ s k l ∧ Safe s A B k ∧ ¬ Safe s A B l := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply (height_equiv ZCNF.graphDB h v).mpr
  apply (check_iff h v).mpr
  refine ⟨A,H,G,t,⟨a,N,B,oN,r,?_⟩,it,e⟩
  intro k l nk step safe
  apply Classical.byContradiction
  intro fail
  exact no ⟨k,l,nk,fun nu => fail (safe_numeral ZCNF.graphDB h a it r e (.next nu step)),
    step,safe,fail⟩

/-- 7. A concrete refutation would refute the coded sentence already
in a finite fragment of ZC. This step alone uses no NF consistency result. -/
theorem finite_denial (proof : Direct.DB.Derives [] .bot) :
    ∃ A : List Form, (∀ q ∈ A, PureZC q) ∧
      Proves (fun q => q ∈ A) (.imp NFConsistency .bot) :=
  (refutation_negation proof).finite_support

#print axioms axiom_inventory
#print axioms membership_only
#print axioms same_horizon
#print axioms common_images
#print axioms every_coding
#print axioms bad_successor
#print axioms finite_denial
end ZF.CheckZC

namespace ZF.CheckZC
open Code Code.Finite Stage Bridge
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
variable {M : Type} {s : Str M}

/-- 8. The final goal is one closed pure sentence and has no premise. -/
theorem exact_conclusion : PureForm NFConsistency ∧ NFConsistency.Closed ∧
    Proves PureZC NFConsistency :=
  ⟨consistency_pure,consistency_closed,ZCNF.zc_con_nf⟩

/-- 9. Quantification over rounds is inside the object sentence. -/
theorem all_rounds (h : Models s) :
    ∀ m, Num s m → ∃ D E S P W, s.mem S D ∧ s.mem P D ∧ Inc.Weak s D E S P ∧
      Play.Finite s D E S P m W := by
  letI : Nonempty M := ⟨s.zero⟩
  exact (Compare.gamesSentence.correct s (fun _ => s.zero)).mp
    (sound ((pure_iff _).mp ZCNF.zc_internal_games) M s h _)

/-- 10. A single first-order statement covers every coded refutation,
including trees without an externally finite depth. -/
theorem every_internal_tree (h : Models s) (v : Nat → M) :
    (∃ H G, Admissible s H G) ∧
    (AllCodings.eval s v ↔ ∀ H G t, Admissible s H G → Interprets s H G t →
      ∀ u, ¬ Refutes t u) ∧ AllCodings.eval s v := by
  letI : Nonempty M := ⟨s.zero⟩
  exact ⟨exists_admissible h,all_iff h v,sound ZCNF.zc_all_codings M s h.reduct v⟩

/-- 11. For every admissible coding there is a genuine internal model
and a least domain of tree codes with no certificate for contradiction. -/
theorem models_and_domains (h : Models s) :
    ∀ H G t, Admissible s H G → Interprets s H G t →
      InternalModel t ∧ ∃ D, Domain t D ∧ ¬ Reach t D (bad t) := by
  intro H G t a i
  have b := basis_in ZCNF.zc_internal_basis h
  obtain ⟨D,d⟩ := domain_exists (codeSpace h a i)
  have f := modelsEverywhere h b a i
  exact ⟨f,D,d,(con_iff (codeSpace h a i) d).mp (interpreted_consistency h a i f)⟩

/-- 12. Successor safety holds without a standardness premise. -/
theorem unconditional_successor (h : Models s) {H G A : M} {t : Str M} (a : Admissible s H G)
    (i : Interprets s H G t) (e : BadSet s t H A) :
    ∀ B k l, Succ s k l → Safe s A B k → Safe s A B l :=
  fun B _ l _ _ => ZCNF.zc_safe_all h a i e B l

/-- 13. The old nonstandard obstruction and both object-language
reformulations are now discharged. -/
theorem no_obstruction : NoNonstandardTrace ∧ Proves PureZC HeightInduction ∧
    Proves PureZC NoRefutation :=
  ⟨ZCNF.zc_nonstandard,ZCNF.zc_successor,ZCNF.zc_no_refutation⟩

/-- 14. One finite subset suffices for the sentence covering all codings. -/
theorem fixed_uniform :
    ∃ A : List Form, (∀ p ∈ A, PureZC p) ∧ Proves (fun p => p ∈ A) AllCodings :=
  ZCNF.zc_all_codings.finite_support

#print axioms exact_conclusion
#print axioms all_rounds
#print axioms every_internal_tree
#print axioms models_and_domains
#print axioms unconditional_successor
#print axioms no_obstruction
#print axioms fixed_uniform

end ZF.CheckZC

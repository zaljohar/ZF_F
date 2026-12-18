import ZCNF

/-! Seven direct-route audits of ZC. -/
namespace ZF.CheckDirect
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

open Bridge
/-- S2. The auxiliary symbols do not affect the six sentences. -/
theorem membership (hm : s.mem = t.mem) (v : Nat → M) :
    (PureModels s ↔ PureModels t) ∧
    (Factor.PowerComparison.eval s v ↔ Factor.PowerComparison.eval t v) ∧
    (Compare.Games.eval s v ↔ Compare.Games.eval t v) ∧
    (Basis.eval s v ↔ Basis.eval t v) ∧
    (BoundedModel.eval s v ↔ BoundedModel.eval t v) ∧
    (AllCodings.eval s v ↔ AllCodings.eval t v) ∧
    (NFConsistency.eval s v ↔ NFConsistency.eval t v) :=
  ⟨⟨fun h => h.transfer hm,fun h => h.transfer hm.symm⟩,
    Erase.pure_eval hm Factor.powerComparison_pure.1,
    Erase.pure_eval hm Compare.games_pure.1, Erase.pure_eval hm basis_pure.1,
    Erase.pure_eval hm bounded_pure, Erase.pure_eval hm all_pure.1,
    Erase.pure_eval hm consistency_pure⟩

/-- S3. The carrier, edge relation and action tables precede both
choices of a quadruple. This also supplies both adjacent comparisons. -/
theorem simultaneous (h : Models s) :
    ∀ N n, Omega s N → s.mem n N → Ray.WithPalette s N n →
    ∃ J K W C E P Q, Ray.Table s N J K W C ∧
      ∀ a b c d a' b' c' d',
        s.mem a b → s.mem b c → s.mem c d → s.mem d n →
        s.mem a' b' → s.mem b' c' → s.mem c' d' → s.mem d' n →
        Factor.Adjacent s W C E P Q (Arena.key s a b c) (Arena.key s b c d) ∧
        Factor.Adjacent s W C E P Q (Arena.key s a' b' c') (Arena.key s b' c' d') := by
  intro N n o hn pal
  obtain ⟨J,K,W,C,E,P,Q,f,g⟩ := Factor.recordProfiles h (Record.bothDirections h) N n o hn pal
  refine ⟨J,K,W,C,E,P,Q,f,?_⟩
  intro a b c d i j k l ab bc cd dn ij jk kl ln
  exact ⟨g _ _ _ _ ab bc cd dn,g _ _ _ _ ij jk kl ln⟩

private theorem games (h : Models s) : Compare.AllGames s := by
  letI : Nonempty M := ⟨s.zero⟩
  exact (Compare.gamesSentence.correct s (fun _ => s.zero)).mp
    (sound ((pure_iff _).mp ZCNF.zc_internal_games) M s h _)

/-- S4. One link supplies simultaneous images and tracks all represented
relations in both directions. Its existence has no link premise. -/
theorem common_link (h : Models s) :
    ∃ D E S P f, Inc.Weak s D E S P ∧ Inc.Link s D E S P f ∧
     ∀ x y, Inc.On s D E S x → Inc.On s D E S y →
       ∃ u v, Inc.Match s D E S P f x u ∧ Inc.Match s D E S P f y v ∧
       (x = y ↔ u = v) ∧
       (∀ R, s.mem R D → ∃ Q, s.mem Q D ∧ Inc.Tracks s D E S P f R Q ∧
         (Inc.Edge s D E R x y ↔ Inc.Edge s D E Q u v)) ∧
       (∀ Q, s.mem Q D → ∃ R, s.mem R D ∧ Inc.Tracks s D E S P f R Q ∧
         (Inc.Edge s D E R x y ↔ Inc.Edge s D E Q u v)) := by
  obtain ⟨D,E,S,P,W,_,_,w,f⟩ := fromGames h (games h)
  obtain ⟨A,g,_,wa,l⟩ := Skolem.hull h w f
  refine ⟨A,E,S,P,g,wa,l,?_⟩
  intro x y hx hy
  obtain ⟨u,hu,xu⟩ := l.1 _ hx
  obtain ⟨v,hv,yv⟩ := l.1 _ hy
  have a : Inc.Match s A E S P g x u := ⟨hx,hu,xu⟩
  have b : Inc.Match s A E S P g y v := ⟨hy,hv,yv⟩
  refine ⟨u,v,a,b,l.2.2.1 _ _ _ _ a b,?_,?_⟩
  · intro R hr
    obtain ⟨Q,hq,e⟩ := l.2.2.2.1 _ hr
    exact ⟨Q,hq,e,e _ _ _ _ a b⟩
  · intro Q hq
    obtain ⟨R,hr,e⟩ := l.2.2.2.2 _ hq
    exact ⟨R,hr,e,e _ _ _ _ a b⟩

/-- S5. One set of possible game codes works at every depth. For each
admissible pairing the canonical syntax and the least proof database
use the same tree domain. The actual NF model supplies full assignments. -/
theorem bounded_data (h : Models s) :
    (∀ N, Omega s N → ∃ C, ∀ n, s.mem n N → ∃ x, s.mem x C ∧ Relabel.Wins s n x) ∧
    ∀ H G t, Admissible s H G → Interprets s H G t →
    ∃ K b u r a l m d, Domain t K ∧ Canonical t K b ∧
      Syntax t (store t b) K ∧ FullAssignments t b u a ∧
      Assignments t (store t b) (tables t u r a l m) ∧
      Truth t (store t b) (tables t u r a l m) ∧
      NFconditions (store t b) (tables t u r a l m) ∧
      Code.Closed t (store t d) ∧ ¬ t.mem (bad t) d ∧
      (∀ z, Code.Closed t (store t z) → ∀ x, t.mem x d → t.mem x z) ∧
      (∀ x, t.mem x d ↔ t.mem x K ∧ Reach t K x) := by
  constructor
  · intro N hn
    obtain ⟨C,bd⟩ := Relabel.bounded h hn
    refine ⟨C,fun n nn => bd n nn ?_⟩
    obtain ⟨D,E,S,P,W,hs,hp,w,f⟩ := games h n ((hn _).mp nn)
    obtain ⟨A,e,V,_,em,sa,pa,weak,fin⟩ := Skolem.shrinkFinite h hn hs hp w f
    exact ⟨A,E,S,P,V,e,sa,pa,weak,fin,em⟩
  · intro H G t ad it
    have z := it.core h ad
    obtain ⟨K,b,hk,can,sy,ni,si,_⟩ := canonicalCodes z
    have dom : Domain t K :=
      ⟨hk.1,fun x y => ⟨hk.2.2.1 _ _,fun m => hk.2.1 _ _ m.1 m.2⟩,hk.2.2.2⟩
    obtain ⟨u,r,w⟩ := basis_in ZCNF.zc_internal_basis h
    obtain ⟨r',w'⟩ := Lift.recode h ad it w
    obtain ⟨a,l,m,full,assign,tr⟩ := allTruth z K b u r' hk can w'.2.1
    have nf := Norm.nf_of_basis z sy ni si w' full tr
    have model : InternalModel t := ⟨K,b,u,r',a,l,m,sy,assign,tr,nf⟩
    have cs := codeSpace h ad it
    obtain ⟨d,cl,least',reach⟩ := least cs dom
    have safe := (con_iff cs dom).mp (interpreted_consistency h ad it model)
    exact ⟨K,b,u,r',a,l,m,d,dom,can,sy,full,assign,tr,nf,cl,
      fun bad' => safe ((reach _).mp bad').2,least',reach⟩

def Level (s : Str M) (H B k X : M) :=
  ∀ z, s.mem z X ↔ s.mem z H ∧ ∃ i, Up s k i ∧ Graph s B i z

/-- S6. No internal depth or tree is skipped. Each cumulative level is
unique for the chosen ranking, contains zero, and excludes refutations. -/
theorem total_safe_levels (h : Models s) :
    ∀ N H G t, Omega s N → Admissible s H G → Interprets s H G t →
      ∃ B D, Ranked s N H G B ∧ Domain t D ∧
        (∀ z, t.mem z D → ∃ k, s.mem k N ∧ Graph s B k z) ∧
        ∀ k, s.mem k N → ∃ X, Level s H B k X ∧ s.mem s.zero X ∧
          (∀ z, s.mem z X → ¬ Refutes t z) ∧ (∀ Y, Level s H B k Y → Y = X) := by
  intro N H G t hn ad it
  obtain ⟨B,r⟩ := ranked h hn ad
  obtain ⟨D,d⟩ := domain_exists (codeSpace h ad it)
  refine ⟨B,D,r,d,coverTrees h hn ad it d r,?_⟩
  intro k hk
  obtain ⟨X,x⟩ : ∃ X, ∀ z, s.mem z X ↔ s.mem z H ∧
      ∃ i, Up s k i ∧ Graph s B i z := by separate_fo h
  exact ⟨X,x,(x _).mpr ⟨ad.1,s.zero,(numGood h ((hn _).mp hk)).2.1,r.1.1⟩,
    fun z _ => ZCNF.zc_every_certificate h H G t ad it z,
    fun _ y => h.ext fun z => (y z).trans (x z).symm⟩

/-- S7. A refutation in the external NF calculus would yield a finite
contradiction over pure ZC. Use the unrestricted consistency theorem. -/
theorem finite_transfer (bad : Direct.DB.Derives [] .bot) :
    ∃ A : List Form, (∀ q ∈ A, PureZC q ∧ PureForm q) ∧
      Proves (fun q => q ∈ A) .bot := by
  obtain ⟨A,p,e⟩ := (refutation_transfer ZCNF.zc_con_nf bad).finite_support
  exact ⟨A,fun q h => ⟨p q h,(p q h).pure⟩,e⟩

#print axioms axiom_inventory
#print axioms membership
#print axioms simultaneous
#print axioms common_link
#print axioms bounded_data
#print axioms total_safe_levels
#print axioms finite_transfer
end ZF.CheckDirect

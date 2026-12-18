import NF.Omega

/-!
# The internal successor condition, discharged by ZCNF.zc_successor

Separate the refuting trees into a set A using the interpreted pairing.
In the ambient membership structure the relation B pairs each tree with
its possible natural height bounds. Safety to height k can now be tested
by a single first-order formula with parameters A and B.

ZC proves the equivalence between NFConsistency and the existence, for
one coding, of a verification of the successor clause. This
equivalence by itself does not supply the successor clause.
-/
namespace ZF.Code.Finite
open Stage SetAx Function Compile
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
variable {M : Type} (s : Str M)

def Safe (A B k : M) :=
  ∀ i z, Up s k i → Graph s B i z → ¬ s.mem z A

def CheckHeights (A H G : M) :=
  Admissible s H G ∧ ∃ N B, Omega s N ∧ Ranked s N H G B ∧
    (∀ k l, s.mem k N → Succ s k l → Safe s A B k → Safe s A B l)

def heightQ : Relation 3 (fun r v => CheckHeights r (v 0) (v 1) (v 2)) := by reify_fo

/-- Slot 0 holds the set of refuting trees, slots 1 and 2 the carrier and
its pairing graph. The compiled predicate reads the tree in slot 3. -/
def InductionForm : Form := .ex 0 (.ex 1 (.ex 2 (both heightQ.form
  (allV 3 (bic (m 3 0) (both (m 3 1) (translate refutesQ.form)))))))
def HeightInduction : Form := purify InductionForm

theorem induction_closed : InductionForm.Closed := by
  let w := fun i : Nat => i = 2 ∨ i = 1 ∨ i = 0 ∨ False
  have hw : heightQ.form.scoped w := by
    unfold heightQ Quote.relation
    exact Quote.Tree.compile_scoped (by rfl) (by intro i hi; unfold w; omega)
  have ht := translate_scoped (w:=fun i => i = 3 ∨ w i) refutes_scoped
    (by rintro j (rfl|h); exact .inl rfl; contradiction)
    (.inr (.inr (.inl rfl))) (.inr (.inl rfl))
  have hu : (m 3 0).scoped (fun i => i = 3 ∨ w i) :=
    ⟨.inl rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have hv : (m 3 1).scoped (fun i => i = 3 ∨ w i) :=
    ⟨.inl rfl,.inr (.inr (.inl rfl))⟩
  have hp : (both (m 3 1) (translate refutesQ.form)).scoped (fun i => i = 3 ∨ w i) :=
    ⟨⟨hv,ht,trivial⟩,trivial⟩
  have hb : (bic (m 3 0) (both (m 3 1) (translate refutesQ.form))).scoped
      (fun i => i = 3 ∨ w i) := ⟨⟨⟨hu,hp⟩,⟨hp,hu⟩,trivial⟩,trivial⟩
  exact ⟨⟨hw,⟨⟨⟨hb,trivial⟩,trivial⟩,trivial⟩⟩,trivial⟩

theorem induction_pure : PureForm HeightInduction ∧ HeightInduction.Closed :=
  ⟨purify_pure _,purify_closed induction_closed⟩

variable {s} {t : Str M} {H G A B N : M}

def BadSet (s t : Str M) (H A : M) := ∀ z, s.mem z A ↔ s.mem z H ∧ Refutes t z

theorem badSet (h : Models s) (it : Interprets s H G t) : ∃ A, BadSet s t H A := by
  obtain ⟨V,e⟩ := Compile.sep it h H refutesQ.form (fun _ => s.zero)
  refine ⟨V,?_⟩
  intro z
  specialize e z
  rw [it.1,refutesQ.correct,update_self] at e
  exact e

theorem test_eq (it : Interprets s H G t) (v : Nat → M)
    (va : v 0 = A) (vh : v 1 = H) (vg : v 2 = G) :
    (allV 3 (bic (m 3 0) (both (m 3 1) (translate refutesQ.form)))).eval s v ↔
      BadSet s t H A := by
  rw [evAll]
  apply forall_congr'
  intro z
  rw [evBic,evBoth,Compile.eval it _ (by simp [vh]) (by simp [vg]),refutesQ.correct]
  simp [m,Term.eval,Form.eval,va,vh,dropV]

theorem check_iff (h : Models s) (v : Nat → M) :
    HeightInduction.eval s v ↔
    ∃ A H G t, CheckHeights s A H G ∧ Interprets s H G t ∧ BadSet s t H A := by
  rw [HeightInduction,eval_purify h.defined]
  simp only [InductionForm,Form.eval,evBoth,heightQ.correct,update_self,
    update_of_ne (show 0 ≠ 2 by decide),update_of_ne (show 0 ≠ 1 by decide),
    update_of_ne (show 1 ≠ 2 by decide)]
  constructor
  · rintro ⟨a,k,g,p,e⟩
    obtain ⟨u,it⟩ := p.1.interpret
    exact ⟨a,k,g,u,p,it,(test_eq it _ (by simp) (by simp) (by simp)).mp e⟩
  · rintro ⟨a,k,g,u,p,it,e⟩
    exact ⟨a,k,g,p,(test_eq it _ (by simp) (by simp) (by simp)).mpr e⟩

theorem safe_numeral (hn : ¬ Direct.DB.Derives [] .bot) (h : Models s)
    (a : Admissible s H G) (it : Interprets s H G t)
    (r : Ranked s N H G B) (e : BadSet s t H A) {k} (nu : Numeral s k) :
    Safe s A B k := by
  intro i z up m hz
  obtain ⟨_,_,_,g⟩ := ((e z).mp hz).2
  exact hn (certificate_derivation (codeSpace h a it) (numeral_tree h it r nu i z up m) g)

theorem safe_all (h : Models s) (oN : Omega s N) (zero : Safe s A B s.zero)
    (step : ∀ k l, s.mem k N → Succ s k l → Safe s A B k → Safe s A B l) :
    ∀ i, s.mem i N → Safe s A B i := by
  obtain ⟨C,e⟩ : ∃ C, ∀ i, s.mem i C ↔ s.mem i N ∧ Safe s A B i := by separate_fo h
  have ind : Ind s C := by
    refine ⟨(e _).mpr ⟨(oN _).mpr (numZero s),zero⟩,?_⟩
    intro i m
    obtain ⟨ni,si⟩ := (e _).mp m
    obtain ⟨l,d⟩ := h.adjoin i i
    exact ⟨l,(e _).mpr ⟨(oN _).mpr (succNum h ((oN _).mp ni) d),step i l ni d si⟩,d⟩
  exact fun i ni => ((e i).mp (((oN i).mp ni) C ind)).2

theorem height_equiv (hn : ¬ Direct.DB.Derives [] .bot) (h : Models s) (v : Nat → M) :
    NFConsistency.eval s v ↔ HeightInduction.eval s v := by
  rw [nf_consistency_iff h,check_iff h]
  constructor
  · rintro ⟨K,g,u,a,it,c⟩
    obtain ⟨U,oU⟩ := numbers h
    obtain ⟨V,r⟩ := ranked h oU a
    obtain ⟨W,e⟩ := badSet h it
    refine ⟨W,K,g,u,⟨a,U,V,oU,r,?_⟩,it,e⟩
    intro k l _ _ _ i z _ _ hz
    obtain ⟨D,d,zd,p⟩ := ((e z).mp hz).2
    exact (trace_iff (codeSpace h a it)).mp c ⟨D,d,z,zd,p⟩
  · rintro ⟨W,K,g,u,⟨a,U,V,oU,r,step⟩,it,e⟩
    have safe := safe_all h oU (safe_numeral hn h a it r e .zero) step
    refine ⟨K,g,u,a,it,(trace_iff (codeSpace h a it)).mpr ?_⟩
    rintro ⟨D,d,z,hz,p⟩
    obtain ⟨i,ni,m⟩ := coverTrees h oU a it d r z hz
    have zh := d.2.2 K (it.closed a).1 (it.closed a).2 z hz
    rw [it.1] at zh
    exact safe i ni i z (.inl rfl) m ((e z).mpr ⟨zh,D,d,hz,p⟩)

theorem zc_step_iff (hn : ¬ Direct.DB.Derives [] .bot) :
    Proves PureZC (bic NFConsistency HeightInduction) := by
  apply complete
  intro L _ u hu v
  obtain ⟨r,e,hr⟩ := PureModels.expand hu
  apply (evBic _ _).mpr
  exact (Erase.pure_eval e consistency_pure).trans
    ((height_equiv hn hr v).trans (Erase.pure_eval e induction_pure.1).symm)

end ZF.Code.Finite

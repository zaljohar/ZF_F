import NF.Embed

/-!
This separate audit concerns ordinary external finite sequents. It does not
alter the imported calculus, the encoding, or the internal consistency proof.
-/
namespace Direct.DB.FiniteWitness

open ZF.Code.Closed (width widths)

/-- A finite prefix extended by zero. Values beyond the prefix play no role. -/
def read (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

def tab (f : Nat → Nat) (n : Nat) := List.ofFn (fun i : Fin n => f i.val)

theorem read_tab (f : Nat → Nat) (n i : Nat) (h : i < n) : read (tab f n) i = f i := by
  simp [read, tab, h]

theorem rename_agree (p : Formula) (f g : Nat → Nat)
    (h : ∀ i, i < width p → f i = g i) : p.rename f = p.rename g := by
  induction p generalizing f g with
  | bot => rfl
  | eq i j | mem i j =>
    simp only [Formula.rename, h i (Nat.lt_succ_of_le (Nat.le_max_left i j)),
      h j (Nat.lt_succ_of_le (Nat.le_max_right i j))]
  | imp p q ih jh =>
    exact congrArg₂ Formula.imp
      (ih f g (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (jh f g (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))
  | ex p ih =>
    apply congrArg Formula.ex
    apply ih
    rintro (_|i) hi
    · rfl
    · exact congrArg Nat.succ (h i (Nat.lt_of_succ_lt hi))

theorem ctx_agree (Γ : List Formula) (f g : Nat → Nat)
    (h : ∀ i, i < widths Γ → f i = g i) :
    Γ.map (Formula.rename f) = Γ.map (Formula.rename g) := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    exact congrArg₂ List.cons
      (rename_agree p f g (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (ih (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))

/-- One prefix suffices simultaneously for the context and conclusion. -/
theorem finite_subst (Γ : List Formula) (p : Formula) (f : Nat → Nat) :
    ∃ xs : List Nat, xs.length = widths (p :: Γ) ∧
      Γ.map (Formula.rename (read xs)) = Γ.map (Formula.rename f) ∧
      p.rename (read xs) = p.rename f := by
  let n := widths (p :: Γ)
  refine ⟨tab f n, List.length_ofFn, ctx_agree _ _ _ ?_, rename_agree _ _ _ ?_⟩
  · exact fun i hi => read_tab f n i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))
  · exact fun i hi => read_tab f n i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))

/-- Number of existential occurrences, counted separately on the two branches. -/
def binders : Formula → Nat
  | .imp p q => binders p + binders q
  | .ex p => binders p + 1
  | _ => 0

/-- The annotation list has one type per binder in preorder. -/
def check : Formula → List Nat → List Nat → Bool
  | .bot, _, _ => true
  | .eq i j, t, _ => decide (read t i = read t j)
  | .mem i j, t, _ => decide (read t j = read t i + 1)
  | .imp p q, t, bs => check p t (bs.take (binders p)) && check q t (bs.drop (binders p))
  | .ex _, _, [] => false
  | .ex p, t, k :: bs => check p (k :: t) bs

theorem annotation_iff (p : Formula) (t : List Nat) (f : Nat → Nat)
    (ht : ∀ i, i < width p → read t i = f i) :
    p.Strat f ↔ ∃ bs, bs.length = binders p ∧ check p t bs = true := by
  induction p generalizing t f with
  | bot => exact ⟨fun _ => ⟨[], rfl, rfl⟩, fun _ => trivial⟩
  | eq i j | mem i j =>
    have hi := ht i (Nat.lt_succ_of_le (Nat.le_max_left i j))
    have hj := ht j (Nat.lt_succ_of_le (Nat.le_max_right i j))
    simp [Formula.Strat, check, binders, hi, hj]
  | imp p q ih jh =>
    rw [Formula.Strat, ih t f (fun i hi => ht i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      jh t f (fun i hi => ht i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
    constructor
    · rintro ⟨⟨as,ha,ca⟩,⟨bs,hb,cb⟩⟩
      refine ⟨as ++ bs, by simp [binders, ha, hb], ?_⟩
      simp only [check, ← ha, List.take_left, List.drop_left, ca, cb, Bool.and_self]
    · rintro ⟨bs,hb,h⟩
      rw [binders] at hb
      rw [check, Bool.and_eq_true] at h
      exact ⟨⟨_, by rw [List.length_take, hb]; omega, h.1⟩,
             ⟨_, by rw [List.length_drop, hb]; omega, h.2⟩⟩
  | ex p ih =>
    have step (k : Nat) : ∀ i, i < width p → read (k :: t) i = push k f i := by
      rintro (_|i) hi
      · rfl
      · exact ht i (Nat.lt_of_succ_lt hi)
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨bs,hb,h⟩ := (ih _ _ (step k)).mp hk
      exact ⟨k :: bs, congrArg Nat.succ hb, h⟩
    · rintro ⟨_|⟨k,bs⟩,hl,h⟩
      · contradiction
      · exact ⟨k, (ih _ _ (step k)).mpr ⟨bs, Nat.succ.inj hl, h⟩⟩

theorem finite_strat (p : Formula) :
    (∃ f, p.Strat f) ↔
    ∃ t bs : List Nat, t.length = width p ∧ bs.length = binders p ∧ check p t bs = true := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨bs,hb,c⟩ := (annotation_iff p _ f (read_tab f _)).mp h
    exact ⟨_,bs,List.length_ofFn,hb,c⟩
  · rintro ⟨t,bs,_,hb,c⟩
    exact ⟨read t, (annotation_iff p t _ (fun _ _ => rfl)).mpr ⟨bs,hb,c⟩⟩

/-- Count distinct labels in the list smaller than the supplied label. -/
def rank : List Nat → Nat → Nat
  | [], _ => 0
  | a :: xs, i => rank xs i + if a ∈ xs ∨ i ≤ a then 0 else 1

theorem rank_le (xs : List Nat) (i : Nat) : rank xs i ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [rank, List.length_cons]
    split <;> omega

theorem rank_step (xs : List Nat) (i : Nat) :
    rank xs (i+1) = rank xs i + if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [rank]
  | cons a xs ih =>
    simp only [rank, ih, List.mem_cons]
    by_cases h : i = a
    · subst a
      by_cases e : i ∈ xs <;> simp [e]
    · simp only [h, false_or]
      have e : i+1 ≤ a ↔ i ≤ a := by omega
      simp only [e]
      omega

theorem read_map (t : List Nat) (f : Nat → Nat) (i : Nat) (h : i < t.length) :
    read (t.map f) i = f (read t i) := by
  simp only [read, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem read_mem (t : List Nat) (i : Nat) (h : i < t.length) : read t i ∈ t := by
  simp only [read, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- Applying a common rank function to free and bound types preserves checking.
Only successor equations with a lower endpoint present in the list matter. -/
theorem check_map (p : Formula) (t bs : List Nat) (f : Nat → Nat)
    (ht : width p ≤ t.length) (hf : ∀ i ∈ t, f (i+1) = f i+1)
    (hb : ∀ i ∈ bs, f (i+1) = f i+1) (c : check p t bs = true) :
    check p (t.map f) (bs.map f) = true := by
  induction p generalizing t bs with
  | bot => rfl
  | eq i j | mem i j =>
    have hi := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left i j)) ht
    have hj := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_right i j)) ht
    simp only [check, decide_eq_true_eq] at c ⊢
    rw [read_map t f i hi, read_map t f j hj, c]
    try exact hf _ (read_mem t i hi)
  | imp p q ih jh =>
    rw [check, Bool.and_eq_true] at c
    rw [check, Bool.and_eq_true, ← List.map_take, ← List.map_drop]
    exact ⟨ih _ _ (Nat.le_trans (Nat.le_max_left _ _) ht) hf
              (fun i h => hb i (List.mem_of_mem_take h)) c.1,
           jh _ _ (Nat.le_trans (Nat.le_max_right _ _) ht) hf
              (fun i h => hb i (List.mem_of_mem_drop h)) c.2⟩
  | ex p ih =>
    cases bs with
    | nil => contradiction
    | cons k bs =>
      apply ih (k :: t) bs (Nat.le.step ht) _ _ c
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | e
        · exact hb _ List.mem_cons_self
        · exact hf i e
      · exact fun i h => hb _ (List.mem_cons_of_mem _ h)

/-- All lists of length n with entries strictly below b. -/
def tables (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range b).flatMap (fun i => (tables b n).map (i :: ·))

theorem tables_iff (b n : Nat) (xs : List Nat) :
    xs ∈ tables b n ↔ xs.length = n ∧ ∀ i ∈ xs, i < b := by
  induction n generalizing xs with
  | zero =>
    cases xs <;> simp [tables]
  | succ n ih =>
    cases xs with
    | nil => simp [tables]
    | cons i xs =>
      simp only [tables, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨_,hi,_,h,rfl,rfl⟩
        exact ⟨((ih _).mp h).1, hi, ((ih _).mp h).2⟩
      · rintro ⟨l,hi,h⟩
        exact ⟨i,hi,xs,(ih _).mpr ⟨l,h⟩,rfl,rfl⟩

/-- A finite exhaustive test. The bound is deliberately coarse. -/
def stratified (p : Formula) : Bool :=
  let b := width p + binders p + 1
  (tables b (width p)).any fun t => (tables b (binders p)).any fun bs => check p t bs

theorem stratified_iff (p : Formula) : stratified p = true ↔ ∃ f, p.Strat f := by
  rw [finite_strat]
  simp only [stratified, List.any_eq_true, tables_iff]
  constructor
  · rintro ⟨t,⟨ht,_⟩,bs,⟨hb,_⟩,h⟩
    exact ⟨t,bs,ht,hb,h⟩
  · rintro ⟨t,bs,ht,hb,c⟩
    let f := rank (t ++ bs)
    have small (ys : List Nat) : ∀ i ∈ ys.map f, i < width p + binders p + 1 := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      have hj := Nat.lt_succ_of_le (rank_le (t ++ bs) j)
      rwa [List.length_append, ht, hb] at hj
    have step (i : Nat) (h : i ∈ t ++ bs) : f (i+1) = f i + 1 := by
      simp only [f, rank_step _ i, ite_eq_left h]
    exact ⟨t.map f, ⟨by simp [ht],small _⟩, bs.map f, ⟨by simp [hb],small _⟩,
      check_map p t bs f (Nat.le_of_eq ht.symm)
        (fun i h => step i (List.mem_append_left _ h))
        (fun i h => step i (List.mem_append_right _ h)) c⟩


deriving instance DecidableEq for Formula

/-- Plain finite proof trees. The comprehension rule carries explicit lists
to avoid running an exhaustive type search when verifying a certificate. -/
inductive Tree where
  | hyp
  | weak (src : List Formula) (d : Tree)
  | subst (src : List Formula) (q : Formula) (xs : List Nat) (d : Tree)
  | cut (a : Formula) (d e : Tree)
  | absurd (d : Tree)
  | raa (d : Tree)
  | impI (a b : Formula) (d : Tree)
  | impE (a : Formula) (d e : Tree)
  | exI (a : Formula) (i : Nat) (d : Tree)
  | exE (a : Formula) (d e : Tree)
  | refl (i : Nat)
  | replace (i j : Nat) (a : Formula) (d e : Tree)
  | ext
  | comp (a : Formula) (i : Nat) (t bs : List Nat)

def Tree.accepts : Tree → List Formula → Formula → Bool
  | .hyp, Γ, p => decide (p ∈ Γ)
  | .weak src d, Γ, p => (src.all fun a => decide (a ∈ Γ)) && d.accepts src p
  | .subst src q xs d, Γ, p =>
    decide (xs.length = widths (q :: src)) &&
    (decide (Γ = src.map (Formula.rename (read xs))) &&
    (decide (p = q.rename (read xs)) && d.accepts src q))
  | .cut a d e, Γ, p => d.accepts Γ a && e.accepts (a :: Γ) p
  | .absurd d, Γ, _ => d.accepts Γ .bot
  | .raa d, Γ, p => d.accepts (p.neg :: Γ) .bot
  | .impI a b d, Γ, p => decide (p = .imp a b) && d.accepts (a :: Γ) b
  | .impE a d e, Γ, p => d.accepts Γ (.imp a p) && e.accepts Γ a
  | .exI a i d, Γ, p => decide (p = .ex a) && d.accepts Γ (a.inst i)
  | .exE a d e, Γ, p => d.accepts Γ (.ex a) && e.accepts (a :: Γ.map Formula.raise) p.raise
  | .refl i, _, p => decide (p = .eq i i)
  | .replace i j a d e, Γ, p =>
    decide (p = a.inst j) && (d.accepts Γ (.eq i j) && e.accepts Γ (a.inst i))
  | .ext, _, p => decide (p = Formula.extAxiom)
  | .comp a i t bs, _, p =>
    decide (p = a.compAxiom i) &&
    (decide (t.length = width a) && (decide (bs.length = binders a) && check a t bs))

theorem Tree.sound (d : Tree) {Γ : List Formula} {p : Formula} (h : d.accepts Γ p = true) :
    Derives Γ p := by
  induction d generalizing Γ p <;>
    simp only [accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  case hyp => exact .hyp h
  case weak src d ih => exact .weak h.1 (ih h.2)
  case subst src q xs d ih =>
    obtain ⟨_,rfl,rfl,h⟩ := h
    exact .subst (read xs) (ih h)
  case cut a d e ih jh => exact .cut (ih h.1) (jh h.2)
  case absurd d ih => exact .absurd (ih h)
  case raa d ih => exact .raa (ih h)
  case impI a b d ih =>
    obtain ⟨rfl,h⟩ := h
    exact .impI (ih h)
  case impE a d e ih jh => exact .impE (ih h.1) (jh h.2)
  case exI a i d ih =>
    obtain ⟨rfl,h⟩ := h
    exact .exI i (ih h)
  case exE a d e ih jh => exact .exE (ih h.1) (jh h.2)
  case refl i => subst p; exact .refl i
  case replace i j a d e ih jh =>
    obtain ⟨rfl,h,k⟩ := h
    exact .replace a (ih h) (jh k)
  case ext => subst p; exact .ext
  case comp a i t bs =>
    obtain ⟨rfl,c⟩ := h
    exact .comp a i ((finite_strat a).mpr ⟨t,bs,c⟩)

theorem completeness {Γ : List Formula} {p : Formula} (h : Derives Γ p) :
    ∃ d : Tree, d.accepts Γ p = true := by
  induction h with
  | hyp h => exact ⟨.hyp, decide_eq_true h⟩
  | @weak src _ _ h _ ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨.weak src d, ?_⟩
    simp only [Tree.accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨h,hd⟩
  | @subst src q f _ ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨xs,l,g,r⟩ := finite_subst src q f
    exact ⟨.subst src q xs d, by simp [Tree.accepts,l,g,r,hd]⟩
  | @cut _ a _ _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    exact ⟨.cut a d e, by simp [Tree.accepts,hd,he]⟩
  | absurd _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.absurd d,hd⟩
  | raa _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.raa d,hd⟩
  | @impI _ a b _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.impI a b d, by simp [Tree.accepts,hd]⟩
  | @impE _ a _ _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    exact ⟨.impE a d e, by simp [Tree.accepts,hd,he]⟩
  | @exI _ a i _ ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨.exI a i d, by simp [Tree.accepts,hd]⟩
  | @exE _ a _ _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    exact ⟨.exE a d e, by simp [Tree.accepts,hd,he]⟩
  | refl i => exact ⟨.refl i, by simp [Tree.accepts]⟩
  | @replace _ i j a _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    exact ⟨.replace i j a d e, by simp [Tree.accepts,hd,he]⟩
  | ext => exact ⟨.ext, by simp [Tree.accepts]⟩
  | comp a i h =>
    obtain ⟨t,bs,l,m,c⟩ := (finite_strat a).mp h
    exact ⟨.comp a i t bs, by simp [Tree.accepts,l,m,c]⟩

/-- Exact external equivalence, including open sequents and arbitrary contexts. -/
theorem derives_iff (Γ : List Formula) (p : Formula) :
    Derives Γ p ↔ ∃ d : Tree, d.accepts Γ p = true :=
  ⟨completeness, fun ⟨d,h⟩ => d.sound h⟩

/- Kernel reduction examples. The binder in each branch can require a
different type, and the innermost binder has index zero. -/
example : check (.imp (.ex (.mem 0 1)) (.ex (.mem 1 0))) [1,0] [0,2] = true := by decide
example : check (.ex (.ex (.mem 1 0))) [0,0] [0,1] = true := by decide
example : check (.ex (.ex (.mem 1 0))) [0,0] [1,0] = false := by decide
example : stratified (.ex (.mem 0 0)) = false := by decide
example : (Tree.comp (.eq 0 0) 0 [0] []).accepts [] ((Formula.eq 0 0).compAxiom 0) = true := by
  decide
example : (Tree.subst [.eq 0 2] (.eq 0 2) [5,0,7] .hyp).accepts [.eq 5 7] (.eq 5 7) = true := by
  decide

#print axioms finite_subst
#print axioms finite_strat
#print axioms stratified
#print axioms stratified_iff
#print axioms Tree.accepts
#print axioms derives_iff

end Direct.DB.FiniteWitness

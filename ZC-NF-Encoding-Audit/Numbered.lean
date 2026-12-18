import Ranked

/-! A second, explicit description. An n-term sequence enumerates the
lines. Each line consists of a natural-number level and a fact. Only
levels strictly below the current level are available as premises.
The enumeration can repeat lines, and need not itself be sorted. -/
namespace ZF.Code.Finite.Numbered
open Ranked Compile SetAx
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
variable {M : Type} (s : Str M)

def Listed (P : M) :=
  ∃ n f, Stage.Num s n ∧
    (∀ u, s.mem u f → ∃ j z, u = s.pair j z ∧ s.mem j n) ∧
    (∀ j, s.mem j n → ∃ z, Entry s f j z ∧ ∀ w, Entry s f j w → w = z) ∧
    (∀ z, s.mem z P ↔ ∃ j, s.mem j n ∧ Entry s f j z)

def Proof (x : M) :=
  ∃ P L i, Listed s P ∧ Stage.Num s L ∧
    (∀ y, s.mem y P → ∃ j z, y = s.pair j z) ∧
    (∀ j z, Entry s P j z → s.mem j L ∧ Fires s P j z) ∧
    Entry s P i x

def NoProofs := ¬ Proof s (bad s)

variable {s} {P Q x H G : M} {t : Str M}

theorem empty_list (h : CodeModels s) : Listed s s.zero :=
  ⟨s.zero,s.zero,Stage.numZero s,fun _ hz => (h.empty _ hz).elim,
    fun _ hz => (h.empty _ hz).elim,fun _ => ⟨fun hz => (h.empty _ hz).elim,
      fun ⟨_,hj,_⟩ => (h.empty _ hj).elim⟩⟩

theorem insert_list (h : Frame s) (ir : ∀ j, ¬ s.mem j j)
    (lp : Listed s P) (ins : Insert s P x Q) : Listed s Q := by
  obtain ⟨n,f,hn,dom,tot,ran⟩ := lp
  obtain ⟨k,nk⟩ := h.adjoin n n
  obtain ⟨g,gg⟩ := h.adjoin f (s.pair n x)
  have eg (j z) : Entry s g j z ↔ Entry s f j z ∨ j = n ∧ z = x :=
    (gg _).trans (or_congr Iff.rfl h.pair_inj)
  have valid {j z} (t : Entry s f j z) : s.mem j n := by
    obtain ⟨i,_,e,d⟩ := dom _ t
    exact (h.pair_inj.mp e).1.symm ▸ d
  refine ⟨k,g,h.next _ _ hn nk,?_,?_,?_⟩
  · intro u gu
    rcases (gg _).mp gu with fu|rfl
    · obtain ⟨j,z,e,jm⟩ := dom _ fu
      exact ⟨j,z,e,(nk _).mpr (.inl jm)⟩
    · exact ⟨n,x,rfl,(nk _).mpr (.inr rfl)⟩
  · intro j jk
    rcases (nk _).mp jk with jn|rfl
    · obtain ⟨z,jz,un⟩ := tot _ jn
      refine ⟨z,(eg _ _).mpr (.inl jz),?_⟩
      intro w jw
      rcases (eg _ _).mp jw with fw|⟨rfl,_⟩
      · exact un _ fw
      · exact (ir _ jn).elim
    · refine ⟨x,(eg _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro w nw
      exact ((eg _ _).mp nw).elim (fun fw => (ir _ (valid fw)).elim) And.right
  · intro z
    rw [ins,ran]
    constructor
    · rintro (⟨j,jn,jz⟩|rfl)
      · exact ⟨j,(nk _).mpr (.inl jn),(eg _ _).mpr (.inl jz)⟩
      · exact ⟨n,(nk _).mpr (.inr rfl),(eg _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    · rintro ⟨j,_,jz⟩
      exact ((eg _ _).mp jz).elim (fun fz => .inl ⟨j,valid fz,fz⟩) (fun d => .inr d.2)

/-- The enumeration is a set in the model, including for internally
finite sets with no enumeration by any external finite sequence. -/
theorem enumerate (h : Frame s) (ir : ∀ j, ¬ s.mem j j)
    (fin : KFin s P) : Listed s P := by
  obtain ⟨W,pw⟩ := h.power P
  have sep : ∃ A, ∀ z, s.mem z A ↔ s.mem z W ∧ Listed s z := by
    code_sep h.toCodeModels
  obtain ⟨A,hA⟩ := sep
  refine ((hA P).mp (fin P A (fun _ b => b) ?_ ?_)).2
  · exact (hA _).mpr ⟨(pw _).mpr (fun _ z => (h.empty _ z).elim),empty_list h.toCodeModels⟩
  · intro b x z ba xp add
    obtain ⟨bw,lb⟩ := (hA _).mp ba
    refine (hA _).mpr ⟨(pw _).mpr ?_,insert_list h ir lb add⟩
    intro u uz
    rcases (add _).mp uz with ub|rfl
    · exact (pw _).mp bw _ ub
    · exact xp

theorem each_coding (m : Models s) (a : Admissible s H G) (it : Interprets s H G t) :
    ConNF t ↔ NoProofs t := by
  have reg : Regular t := by unfold Regular; rw [it.1]; exact m.foundation
  have ir : ∀ j, ¬ t.mem j j := by rw [it.1]; exact m.mem_irrefl
  constructor
  · rintro ⟨b,hb,no⟩ ⟨P,L,i,_,_,_,g,e⟩
    exact no (sound_any (it.core m a) reg hb g e)
  · intro no
    apply (Ranked.each_coding m a it).mpr
    rintro ⟨P,L,i,g,e⟩
    exact no ⟨P,L,i,enumerate (frame m a it) ir g.1,g.2.1,g.2.2.1,g.2.2.2,e⟩

def sentence : Sentence NoProofs := by reify_fo
theorem sentence_closed : sentence.form.Closed := by check_fo_closed
def NoNumberedProof := purify (existsCoding sentence.form)
theorem no_pure : PureForm NoNumberedProof ∧ NoNumberedProof.Closed :=
  ⟨purify_pure _,purify_closed (existsCoding_closed sentence_closed)⟩

theorem internal_iff (m : Models s) (v : Nat → M) :
    NFConsistency.eval s v ↔ NoNumberedProof.eval s v := by
  rw [nf_consistency_iff m,NoNumberedProof,eval_purify m.defined,existsCoding_iff sentence]
  constructor
  · rintro ⟨K,g,r,a,i,d⟩
    exact ⟨K,g,r,a,i,(each_coding m a i).mp d⟩
  · rintro ⟨K,g,r,a,i,d⟩
    exact ⟨K,g,r,a,i,(each_coding m a i).mpr d⟩

theorem zc_numbered_iff : Proves PureZC (bic NFConsistency NoNumberedProof) := by
  apply complete
  intro N _ r hr v
  apply (evBic _ _).mpr
  obtain ⟨u,e,m⟩ := PureModels.expand hr
  exact (Erase.pure_eval e consistency_pure).trans
    ((internal_iff m v).trans (Erase.pure_eval e no_pure.1).symm)

#print axioms enumerate
#print axioms each_coding
#print axioms zc_numbered_iff
end ZF.Code.Finite.Numbered

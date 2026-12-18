import ZF.EmbedBase
import NF.Calculus

/-! Every ordinary NF proof forces a judgment in every set closed under
    the first-order rules. The argument is syntactic and does not assume
    that the ambient structure has standard natural numbers. -/
namespace ZF.Code
open Direct.DB

variable {M : Type} {s : Str M} {d : Data M}

section
variable (s)

def fmCode : Formula → M
  | .bot => o s
  | .eq i j => eqF s (numCode s i) (numCode s j)
  | .mem i j => memF s (numCode s i) (numCode s j)
  | .imp p q => impF s (fmCode p) (fmCode q)
  | .ex p => exF s (fmCode p)

def ctxCode : List Formula → M
  | [] => o s
  | p :: Γ => c s (fmCode s p) (ctxCode Γ)

end

namespace Closed
variable (h : Closed s d)

include h in
theorem num (i : Nat) : d.num (numCode s i) := by
  induction i with
  | zero => exact h.1.1
  | succ i ih => exact h.1.2.1 _ ih

include h in
theorem fm (p : Formula) : d.fm (fmCode s p) := by
  obtain ⟨_,_,hb,he,hm,hi,hx,_⟩ := h.1
  induction p with
  | bot => exact hb
  | eq i j => exact he _ _ (h.num i) (h.num j)
  | mem i j => exact hm _ _ (h.num i) (h.num j)
  | imp p q ih jh => exact hi _ _ ih jh
  | ex p ih => exact hx _ ih

include h in
theorem ctx (g : List Formula) : d.ctx (ctxCode s g) := by
  obtain ⟨_,_,_,_,_,_,_,hn,hc,_⟩ := h.1
  induction g with
  | nil => exact hn
  | cons p g ih => exact hc _ _ (h.fm p) ih

include h in
theorem has {p : Formula} {g : List Formula} (hp : p ∈ g) :
    d.has (fmCode s p) (ctxCode s g) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,hb,_⟩ := h.1
  induction g with
  | nil => cases hp
  | cons q g ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ha _ _ (h.fm _) (h.ctx g)
    · exact hb _ _ _ (h.fm q) (ih hm)

include h in
theorem sub {g a : List Formula} (hg : ∀ p ∈ g, p ∈ a) :
    d.sub (ctxCode s g) (ctxCode s a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hn,hc⟩ := h.1
  induction g with
  | nil => exact hn _ (h.ctx _)
  | cons p g ih =>
    exact hc _ _ _ (h.has (hg p List.mem_cons_self))
      (ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)))

/-- A coarse bound suffices. Even names bound by existentials are counted. -/
def width : Formula → Nat
  | .bot => 0
  | .eq i j | .mem i j => max i j + 1
  | .imp p q => max (width p) (width q)
  | .ex p => width p

def widths : List Formula → Nat
  | [] => 0
  | p :: g => max (width p) (widths g)

/-- Only the values on a finite initial segment need witnesses. -/
def Covers (s : Str M) (d : Data M) (m : M) (ρ : Nat → Nat) (n : Nat) : Prop :=
  d.env m ∧ ∀ j, j < n → d.ap m (numCode s j) (numCode s (ρ j))

theorem Covers.mono {m : M} {ρ : Nat → Nat} {n k : Nat} (a : Covers s d m ρ n)
    (le : k ≤ n) : Covers s d m ρ k :=
  ⟨a.1, fun j hj => a.2 j (Nat.lt_of_lt_of_le hj le)⟩

include h in
theorem put_covers {m : M} {ρ : Nat → Nat} {n : Nat} (a : Covers s d m ρ n) (k : Nat) :
    Covers s d (put s (numCode s k) m) (push k ρ) (n+1) := by
  refine ⟨h.2.1.2.1 _ _ (h.num k) a.1, ?_⟩
  obtain ⟨_,hz,hs,_⟩ := h.2.2.1
  rintro (_|j) hj
  · exact hz _ _ (h.num k) a.1
  · exact hs _ _ _ _ (h.num k) (a.2 j (Nat.lt_of_succ_lt_succ hj))

include h in
theorem lift_covers {m : M} {ρ : Nat → Nat} {n : Nat} (a : Covers s d m ρ n) :
    Covers s d (lift s m) (Formula.up ρ) (n+1) := by
  refine ⟨h.2.1.2.2.1 _ a.1, ?_⟩
  obtain ⟨_,_,_,hz,hs,_⟩ := h.2.2.1
  rintro (_|j) hj
  · exact hz _ a.1
  · exact hs _ _ _ (a.2 j (Nat.lt_of_succ_lt_succ hj))

include h in
theorem finite_env (ρ : Nat → Nat) (n : Nat) : ∃ m, Covers s d m ρ n := by
  induction n generalizing ρ with
  | zero => exact ⟨o s, h.2.1.1, fun i hi => False.elim ((Nat.not_lt_zero i) hi)⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih (fun j => ρ (j+1))
    have e : push (ρ 0) (fun j => ρ (j+1)) = ρ := by
      funext j
      cases j <;> rfl
    exact ⟨_, e ▸ h.put_covers hm (ρ 0)⟩

include h in
theorem inst_covers (i n : Nat) : Covers s d (inst s (numCode s i)) (push i id) n := by
  refine ⟨h.2.1.2.2.2.1 _ (h.num i), ?_⟩
  obtain ⟨_,_,_,_,_,hz,hs,_⟩ := h.2.2.1
  rintro (_|j) _
  · exact hz _ (h.num i)
  · exact hs _ _ (h.num i) (h.num j)

include h in
theorem rais_covers (n : Nat) : Covers s d (rais s) Nat.succ n := by
  refine ⟨h.2.1.2.2.2.2.2, ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,hs⟩ := h.2.2.1
  exact fun j _ => hs _ (h.num j)

include h in
theorem delt_covers (f : Free s) (i n : Nat) :
    Covers s d (delt s (numCode s i)) (fun j => if j = i then 0 else j + 2) n := by
  refine ⟨h.2.1.2.2.2.2.1 _ (h.num i), ?_⟩
  obtain ⟨_,_,_,_,_,_,_,hz,hs,_⟩ := h.2.2.1
  intro j _
  by_cases he : j = i
  · subst j
    simp only
    exact hz _ (h.num i)
  · simp only [ite_eq_right he]
    exact hs _ _ (h.num i) (h.num j) (fun e => he (f.num_inj e))

include h in
theorem ren {m : M} {ρ : Nat → Nat} (p : Formula) (a : Covers s d m ρ (width p)) :
    d.ren m (fmCode s p) (fmCode s (p.rename ρ)) := by
  obtain ⟨hb,he,hm,hi,hx,_⟩ := h.2.2.2.1
  induction p generalizing m ρ with
  | bot => exact hb _ a.1
  | eq i j =>
    exact he _ _ _ _ _ (a.2 i (Nat.lt_succ_of_le (Nat.le_max_left i j)))
      (a.2 j (Nat.lt_succ_of_le (Nat.le_max_right i j)))
  | mem i j =>
    exact hm _ _ _ _ _ (a.2 i (Nat.lt_succ_of_le (Nat.le_max_left i j)))
      (a.2 j (Nat.lt_succ_of_le (Nat.le_max_right i j)))
  | imp p q ih jh =>
    exact hi _ _ _ _ _ (ih (a.mono (Nat.le_max_left _ _))) (jh (a.mono (Nat.le_max_right _ _)))
  | ex p ih =>
    exact hx _ _ _ (ih ((h.lift_covers a).mono (Nat.le_succ _)))

include h in
theorem rcs {m : M} {ρ : Nat → Nat} (g : List Formula) (a : Covers s d m ρ (widths g)) :
    d.rcs m (ctxCode s g) (ctxCode s (g.map (Formula.rename ρ))) := by
  obtain ⟨_,_,_,_,_,hn,hc,_⟩ := h.2.2.2.1
  induction g with
  | nil => exact hn _ a.1
  | cons p g ih =>
    exact hc _ _ _ _ _ (h.ren p (a.mono (Nat.le_max_left _ _))) (ih (a.mono (Nat.le_max_right _ _)))

include h in
theorem strat {m : M} {t : Nat → Nat} (p : Formula) (a : Covers s d m t (width p))
    (hp : p.Strat t) : d.strat m (fmCode s p) := by
  obtain ⟨_,_,_,_,_,_,_,hb,he,hm,hi,hx⟩ := h.2.2.2.1
  induction p generalizing m t with
  | bot => exact hb _ a.1
  | eq i j =>
    have ei := a.2 i (Nat.lt_succ_of_le (Nat.le_max_left i j))
    change t i = t j at hp
    rw [hp] at ei
    exact he _ _ _ _ ei (a.2 j (Nat.lt_succ_of_le (Nat.le_max_right i j)))
  | mem i j =>
    have ej := a.2 j (Nat.lt_succ_of_le (Nat.le_max_right i j))
    change t j = t i + 1 at hp
    rw [hp] at ej
    exact hm _ _ _ _ (a.2 i (Nat.lt_succ_of_le (Nat.le_max_left i j))) ej
  | imp p q ih jh =>
    change p.Strat t ∧ q.Strat t at hp
    exact hi _ _ _ (ih (a.mono (Nat.le_max_left _ _)) hp.1) (jh (a.mono (Nat.le_max_right _ _)) hp.2)
  | ex p ih =>
    obtain ⟨k,hk⟩ := hp
    exact hx _ _ _ (h.num k) (ih ((h.put_covers a k).mono (Nat.le_succ _)) hk)

/- An induction on actual derivations, including arbitrary simultaneous
    substitutions (which need not preserve the type of an occurrence). -/
include h in
theorem proof (f : Free s) {g : List Formula} {p : Formula} (u : Derives g p) :
    d.pr (ctxCode s g) (fmCode s p) := by
  obtain ⟨hh,hw,hs,hc,ha,hr,hI,hE,hX,hY,he,hR,hx,hC⟩ := h.2.2.2.2
  induction u with
  | hyp hp => exact hh _ _ (h.has hp)
  | weak hg _ ih => exact hw _ _ _ (h.sub hg) ih
  | @subst g p ρ _ ih =>
    obtain ⟨m,hm⟩ := h.finite_env ρ (max (widths g) (width p))
    exact hs _ _ _ _ _ ih (h.rcs g (hm.mono (Nat.le_max_left _ _)))
      (h.ren p (hm.mono (Nat.le_max_right _ _)))
  | cut _ _ ih jh => exact hc _ _ _ ih jh
  | @absurd _ p _ ih => exact ha _ _ (h.fm p) ih
  | @raa g p _ ih => exact hr (ctxCode s g) (fmCode s p) ih
  | @impI g p q _ ih => exact hI (ctxCode s g) (fmCode s p) (fmCode s q) ih
  | @impE g p q _ _ ih jh => exact hE (ctxCode s g) (fmCode s p) (fmCode s q) ih jh
  | @exI g p i _ ih =>
    exact hX _ _ _ _ (h.num i) (h.ren p (h.inst_covers i _)) ih
  | @exE g p q _ _ ih jh =>
    exact hY _ _ (fmCode s p) _ _ ih (h.rcs g (h.rais_covers _)) (h.ren q (h.rais_covers _)) jh
  | @refl g i => exact he _ _ (h.ctx g) (h.num i)
  | @replace g i j p _ _ ih jh =>
    exact hR _ (numCode s i) (numCode s j) _ _ _ ih
      (h.ren p (h.inst_covers i _)) (h.ren p (h.inst_covers j _)) jh
  | @ext g => exact hx _ (h.ctx g)
  | @comp g p i hp =>
    obtain ⟨t,ht⟩ := hp
    obtain ⟨m,hm⟩ := h.finite_env t (width p)
    exact hC _ _ _ _ _ (h.ctx g) (h.num i) (h.strat p hm ht) (h.ren p (h.delt_covers f i _))

end Closed

/-- Excluding the empty refutation in a closed internal database excludes
    every ordinary external refutation. This implication does not assume
    the model of NF or any ambient consistency theorem. -/
theorem ConNF.external (h : ConNF s) (f : Free s) : ¬ Derives [] .bot := by
  obtain ⟨_,hc,hn⟩ := h
  exact fun u => hn (hc.proof f u)

end ZF.Code

import ZF.EmbedBase

/-! The relation coding uses one set of tagged tuples.  The witnesses for
Separation in this file are formulas built from the given data predicates.
There is no assumption that arbitrary predicates on the ambient type are
available as subsets in a model of ZC. -/

namespace ZF.Code
variable {M : Type}

/-- All arguments to the eleven judgments live in a common coding set. -/
def Bounded (s : Str M) (H : M) (d : Data M) : Prop :=
  (∀ x, d.num x → s.mem x H) ∧
  (∀ x, d.fm x → s.mem x H) ∧
  (∀ x, d.ctx x → s.mem x H) ∧
  (∀ x, d.env x → s.mem x H) ∧
  (∀ x y, d.has x y → s.mem x H ∧ s.mem y H) ∧
  (∀ x y, d.sub x y → s.mem x H ∧ s.mem y H) ∧
  (∀ x y z, d.ap x y z → s.mem x H ∧ s.mem y H ∧ s.mem z H) ∧
  (∀ x y z, d.ren x y z → s.mem x H ∧ s.mem y H ∧ s.mem z H) ∧
  (∀ x y z, d.rcs x y z → s.mem x H ∧ s.mem y H ∧ s.mem z H) ∧
  (∀ x y, d.strat x y → s.mem x H ∧ s.mem y H) ∧
  (∀ x y, d.pr x y → s.mem x H ∧ s.mem y H)

/-- A tagged fact. Each tag is a fixed finite pair term. -/
def Fact (s : Str M) (d : Data M) (t : M) : Prop :=
  (∃ a, t = c s (numCode s 0) a ∧ d.num a) ∨
  (∃ a, t = c s (numCode s 1) a ∧ d.fm a) ∨
  (∃ a, t = c s (numCode s 2) a ∧ d.ctx a) ∨
  (∃ a b, t = c s (numCode s 3) (c s a b) ∧ d.has a b) ∨
  (∃ a b, t = c s (numCode s 4) (c s a b) ∧ d.sub a b) ∨
  (∃ a b z, t = c s (numCode s 5) (c s a (c s b z)) ∧ d.ap a b z) ∨
  (∃ a b z, t = c s (numCode s 6) (c s a (c s b z)) ∧ d.ren a b z) ∨
  (∃ a b z, t = c s (numCode s 7) (c s a (c s b z)) ∧ d.rcs a b z) ∨
  (∃ a b, t = c s (numCode s 8) (c s a b) ∧ d.strat a b) ∨
  (∃ a b, t = c s (numCode s 9) (c s a b) ∧ d.pr a b) ∨
  (∃ a, t = c s (numCode s 10) a ∧ d.env a)

theorem Bounded.fact_mem {s : Str M} {H : M} {d : Data M}
    (bounded : Bounded s H d)
    (h0 : s.mem (o s) H) (hc : ∀ a b, s.mem a H → s.mem b H → s.mem (c s a b) H)
    {t : M} (ft : Fact s d t) : s.mem t H := by
  have hn : ∀ i, s.mem (numCode s i) H := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => exact hc _ _ ih h0
  have bin {x y} (h : s.mem x H ∧ s.mem y H) := hc _ _ h.1 h.2
  have tri {x y z} (h : s.mem x H ∧ s.mem y H ∧ s.mem z H) := hc _ _ h.1 (bin h.2)
  obtain ⟨n,f,g,m,u,v,w,r,l,k,p⟩ := bounded
  rcases ft with ⟨a,rfl,e⟩ | ⟨a,rfl,e⟩ | ⟨a,rfl,e⟩ | ⟨a,b,rfl,e⟩ |
    ⟨a,b,rfl,e⟩ | ⟨a,b,z,rfl,e⟩ | ⟨a,b,z,rfl,e⟩ | ⟨a,b,z,rfl,e⟩ |
    ⟨a,b,rfl,e⟩ | ⟨a,b,rfl,e⟩ | ⟨a,rfl,e⟩
  · exact hc _ _ (hn 0) (n _ e)
  · exact hc _ _ (hn 1) (f _ e)
  · exact hc _ _ (hn 2) (g _ e)
  · exact hc _ _ (hn 3) (bin (u _ _ e))
  · exact hc _ _ (hn 4) (bin (v _ _ e))
  · exact hc _ _ (hn 5) (tri (w _ _ _ e))
  · exact hc _ _ (hn 6) (tri (r _ _ _ e))
  · exact hc _ _ (hn 7) (tri (l _ _ _ e))
  · exact hc _ _ (hn 8) (bin (k _ _ e))
  · exact hc _ _ (hn 9) (bin (p _ _ e))
  · exact hc _ _ (hn 10) (m _ e)

private theorem data_ext {a b : Data M}
    (e0 : ∀ x, a.num x ↔ b.num x)
    (e1 : ∀ x, a.fm x ↔ b.fm x)
    (e2 : ∀ x, a.ctx x ↔ b.ctx x)
    (e3 : ∀ x y, a.has x y ↔ b.has x y)
    (e4 : ∀ x y, a.sub x y ↔ b.sub x y)
    (e5 : ∀ x y z, a.ap x y z ↔ b.ap x y z)
    (e6 : ∀ x y z, a.ren x y z ↔ b.ren x y z)
    (e7 : ∀ x y z, a.rcs x y z ↔ b.rcs x y z)
    (e8 : ∀ x y, a.strat x y ↔ b.strat x y)
    (e9 : ∀ x y, a.pr x y ↔ b.pr x y)
    (e10 : ∀ x, a.env x ↔ b.env x) : a = b := by
  cases a
  cases b
  congr 1 <;> funext _ <;>
    first | exact propext (by first | apply e0 | apply e1 | apply e2 | apply e10)
          | (funext _; exact propext (by first | apply e3 | apply e4 | apply e8 | apply e9))
          | (funext _ _; exact propext (by first | apply e5 | apply e6 | apply e7))

set_option maxHeartbeats 1500000 in
/-- Separation of the tagged facts realises all the predicates at once. -/
theorem pack {s : Str M} (h : Free s) {H : M} (h0 : s.mem (o s) H)
    (hc : ∀ a b, s.mem a H → s.mem b H → s.mem (c s a b) H)
    {d : Data M} (bounded : Bounded s H d) {b : M}
    (hb : ∀ t, s.mem t b ↔ s.mem t H ∧ Fact s d t) :
    store s b = d := by
  have hfact (t : M) : s.mem t b ↔ Fact s d t :=
    (hb t).trans ⟨And.right, fun ht => ⟨bounded.fact_mem h0 hc ht, ht⟩⟩
  apply data_ext
  case' e0 => intro x; change s.mem (c s (numCode s 0) x) b ↔ d.num x
  case' e1 => intro x; change s.mem (c s (numCode s 1) x) b ↔ d.fm x
  case' e2 => intro x; change s.mem (c s (numCode s 2) x) b ↔ d.ctx x
  case' e3 => intro x y; change s.mem (c s (numCode s 3) (c s x y)) b ↔ d.has x y
  case' e4 => intro x y; change s.mem (c s (numCode s 4) (c s x y)) b ↔ d.sub x y
  case' e5 => intro x y z; change s.mem (c s (numCode s 5) (c s x (c s y z))) b ↔ d.ap x y z
  case' e6 => intro x y z; change s.mem (c s (numCode s 6) (c s x (c s y z))) b ↔ d.ren x y z
  case' e7 => intro x y z; change s.mem (c s (numCode s 7) (c s x (c s y z))) b ↔ d.rcs x y z
  case' e8 => intro x y; change s.mem (c s (numCode s 8) (c s x y)) b ↔ d.strat x y
  case' e9 => intro x y; change s.mem (c s (numCode s 9) (c s x y)) b ↔ d.pr x y
  case' e10 => intro x; change s.mem (c s (numCode s 10) x) b ↔ d.env x
  all_goals
    rw [hfact]
    simp [Fact, c, h.inj, h.num_inj.eq_iff, and_assoc]
end ZF.Code

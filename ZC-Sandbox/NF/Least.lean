import NF.LeastCore

/-! In a bounded pair algebra, the least internal database is exactly
the set of judgments with internally finite certificates. -/
namespace ZF.Code.Finite
variable {M : Type} {s : Str M} {H : M}

theorem reach_min {t b : M} (ht : Reach s H t) (hb : Closed s (store s b)) :
    s.mem t b := by
  obtain ⟨u,_,hu⟩ := ht
  apply hu b
  let P := fun a => s.mem a b
  exact step_mono (s := s) (P := P) (Q := P) (R := P)
    (S := fun a => Below s a u → s.mem a b) (fun _ e => e) (fun _ e _ => e) hb

/-- A least internally represented set closed under all 55 clauses. The
    last equivalence characterizes its elements by finite witnesses. -/
theorem least (h : CodeSpace s) (a : Domain s H) :
    ∃ b, Closed s (store s b) ∧ (∀ z, Closed s (store s z) →
      ∀ t, s.mem t b → s.mem t z) ∧ (∀ t, s.mem t b ↔ s.mem t H ∧ Reach s H t) := by
  obtain ⟨b,hb⟩ := exists_reach h H
  exact ⟨b,reach_closed a.1 a.2.1 hb,
    fun _ hz _ ht => reach_min ((hb _).mp ht).2 hz, hb⟩

def bad (s : Str M) : M := c s (nine s) (c s (o s) (o s))

theorem bad_in_domain (a : Domain s H) : s.mem (bad s) H := by
  simp only [bad,nine,eight,seven,six,five,four,three,two,one,su,a.2.1,a.1,and_self]

theorem con_iff (h : CodeSpace s) (a : Domain s H) : ConNF s ↔ ¬ Reach s H (bad s) := by
  constructor
  · rintro ⟨b,bc,nb⟩ r
    exact nb (reach_min r bc)
  · intro n
    obtain ⟨b,bc,_,hb⟩ := least h a
    exact ⟨b,bc,fun hm => n ((hb _).mp hm).2⟩

def NoTrace (s : Str M) : Prop :=
  ¬ ∃ H, Domain s H ∧ Reach s H (bad s)

theorem trace_iff (h : CodeSpace s) : ConNF s ↔ NoTrace s := by
  constructor
  · rintro hc ⟨H,a,r⟩
    exact (con_iff h a).mp hc r
  · intro n
    obtain ⟨A,ha⟩ := domain_exists h
    exact (con_iff h ha).mpr fun r => n ⟨A,ha,r⟩

def HasLeast (s : Str M) : Prop :=
  ∃ H b, Domain s H ∧ Closed s (store s b) ∧ (∀ z, Closed s (store s z) →
    ∀ t, s.mem t b → s.mem t z) ∧ (∀ t, s.mem t b ↔ s.mem t H ∧ Reach s H t)

end ZF.Code.Finite

import ZF.ProdTools

/-! Large events on the model's own natural numbers. The event may be
presented by an external function. The ultrafilter is used to decide it
only when its restriction has been obtained by internal Separation. -/
namespace ZF.Prod
open Stage Codes Ultra Function
variable {M : Type} {s : Str M} {N U A B : M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def Large (s : Str M) (U : M) (p : M → Prop) :=
  ∃ A, s.mem A U ∧ ∀ i, s.mem i A → p i

variable {p q : M → Prop}
theorem all (u : IsUltra s N U) (a : ∀ i, s.mem i N → p i) :
    Large s U p := ⟨N,u.1.1,a⟩

theorem Large.mp (x : Large s U p) (f : ∀ i, p i → q i) : Large s U q := by
  obtain ⟨A,a,r⟩ := x
  exact ⟨A,a,fun i hi => f _ (r i hi)⟩

theorem Large.map (x : Large s U p) (u : IsUltra s N U)
    (f : ∀ i, s.mem i N → p i → q i) : Large s U q := by
  obtain ⟨A,a,r⟩ := x
  exact ⟨A,a,fun i hi => f i (u.1.2.1 _ a i hi) (r i hi)⟩

theorem Large.and (x : Large s U p) (u : IsUltra s N U) (y : Large s U q) :
    Large s U (fun i => p i ∧ q i) := by
  obtain ⟨A,a,r⟩ := x
  obtain ⟨B,b,t⟩ := y
  obtain ⟨C,c,ca,cb⟩ := u.1.2.2.2.2 _ _ a b
  exact ⟨C,c,fun i hi => ⟨r i (ca _ hi),t i (cb _ hi)⟩⟩

theorem Large.some (x : Large s U p) (u : IsUltra s N U) :
    ∃ i, s.mem i N ∧ p i := by
  obtain ⟨A,a,r⟩ := x
  obtain ⟨i,hi⟩ := u.1.2.2.1 _ a
  exact ⟨i,u.1.2.1 _ a i hi,r i hi⟩

theorem Large.absurd (x : Large s U p) (u : IsUltra s N U)
    (y : Large s U (fun i => ¬ p i)) : False := by
  obtain ⟨_,_,a,b⟩ := (x.and u y).some u
  exact b a

theorem Large.iff {r : M → Prop} (x : Large s U p) (u : IsUltra s N U)
    (f : ∀ i, s.mem i N → p i → (q i ↔ r i)) : Large s U q ↔ Large s U r :=
  ⟨fun t => (x.and u t).map u (fun i hi z => (f i hi z.1).mp z.2),
   fun t => (x.and u t).map u (fun i hi z => (f i hi z.1).mpr z.2)⟩

theorem large_iff (u : IsUltra s N U) (f : ∀ i, s.mem i N → (p i ↔ q i)) :
    Large s U p ↔ Large s U q :=
  ⟨fun x => x.map u (fun i hi => (f i hi).mp),fun x => x.map u (fun i hi => (f i hi).mpr)⟩

theorem decide_event (h : Models s) (u : IsUltra s N U)
    (d : Def s (fun i _ => p i)) : Large s U p ∨ Large s U (fun i => ¬ p i) := by
  obtain ⟨q,v,e⟩ := d
  obtain ⟨Z,z⟩ := h.sep N q (update v 1 (v 1))
  have test (i : M) : s.mem i Z ↔ s.mem i N ∧ p i := by
    rw [z]
    have eq : update (update v 1 (v 1)) 0 i = update (update v 0 i) 1 (v 1) := by
      funext j; by_cases a : j = 0 <;> by_cases b : j = 1 <;> simp [update,a,b]
    rw [eq]; exact and_congr_right fun _ => (e i (v 1))
  rcases u.2 Z (fun _ m => ((test _).mp m).1) with a|⟨B,b,k⟩
  · exact .inl ⟨Z,a,fun _ m => ((test _).mp m).2⟩
  · exact .inr ⟨B,b,fun i m y => ((k i).mp m).2 ((test _).mpr ⟨((k i).mp m).1,y⟩)⟩

theorem choose_large (h : Models s) (u : IsUltra s N U)
    {C : M} {a q : M → M → Prop}
    (da : Def s a) (dq : Def s q)
    (base : ∀ i, s.mem i N → ∃ x, s.mem x C ∧ a i x)
    (want : Large s U (fun i => ∃ x, s.mem x C ∧ a i x ∧ q i x)) :
    ∃ f, Map s N C f ∧ (∀ i, s.mem i N → a i (rd s f i)) ∧
      Large s U (fun i => q i (rd s f i)) := by
  obtain ⟨A,ma,req⟩ := want
  obtain ⟨R,r⟩ := da.relation h N C
  obtain ⟨L,l⟩ := dq.relation h N C
  obtain ⟨f,m,e⟩ := choose (N:=N) (C:=C)
    (p:=fun i x => Graph s R i x ∧ (s.mem i A → Graph s L i x)) h (by product_def) (by
      intro i hi
      by_cases ia : s.mem i A
      · obtain ⟨x,hx,a',q'⟩ := req _ ia
        exact ⟨x,hx,(r _ _).mpr ⟨hi,hx,a'⟩,fun _ => (l _ _).mpr ⟨hi,hx,q'⟩⟩
      · obtain ⟨x,hx,a'⟩ := base i hi
        exact ⟨x,hx,(r _ _).mpr ⟨hi,hx,a'⟩,fun z => (ia z).elim⟩)
  exact ⟨f,m,fun i hi => ((r _ _).mp (e i hi).1).2.2,A,ma,
    fun i ia => ((l _ _).mp ((e i (u.1.2.1 _ ma _ ia)).2 ia)).2.2⟩

end ZF.Prod

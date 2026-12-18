import ZF.MatchLocal
import ZF.HomPower
namespace ZF.Factor
open Stage Hom Window Ray
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000
variable {M : Type} (s : Str M)

open Arena Codes

/-! The only data needed at a finite horizon are a table of point actions
and the local comparison of two overlapping entries with a single action
and its supported power. No strategies or formulas occur in this premise. -/

def Entry (P Q n X A : M) :=
  (∀ V, Graph s P n V ↔ V = X) ∧ (∀ B, Graph s Q n B ↔ B = A)

def Adjacent (W C E P Q n m : M) :=
  ∃ V B V' B' X A Y D, Entry s P Q n V B ∧ Entry s P Q m V' B' ∧
    Action s W C E V B ∧ Action s W C E V' B' ∧
    (∃ x, s.mem x X) ∧ Action s W C E X A ∧ Covered s W C E X A W ∧
    PowerStep s W C E X A Y D ∧
    Local s W C E X A V B ∧ Local s W C E Y D V' B'

def Profiles :=
  ∀ N n, Omega s N → s.mem n N → Ray.WithPalette s N n →
    ∃ J K W C E P Q, Table s N J K W C ∧
      ∀ a b c e, s.mem a b → s.mem b c → s.mem c e → s.mem e n →
        Adjacent s W C E P Q (key s a b c) (key s b c e)

variable {s} {W C E X Y A B L T H D F R Q g x y z u v w m n p q N J K : M}

variable {U Z I P : M}
theorem graphSet (h : Models s) (W C E X A Y : M) : ∃ L, Graphs s W C E X A Y L := by
  obtain ⟨D,d⟩ := h.power Y
  obtain ⟨L,l⟩ : ∃ L, ∀ R, s.mem R L ↔ s.mem R D ∧
      ∃ H, Small s W H ∧ Stable s W C E X A H (Test s X Y R) := by separate_fo h
  exact ⟨L,fun _ => (l _).trans (and_congr (d _) Iff.rfl)⟩

theorem tables (h : Models s) (W C E P Q : M) :
    ∃ U Z I, ∀ n X A, Entry s P Q n X A → At s W C E X A U Z I n := by
  obtain ⟨D,d⟩ := rangeBox h P
  obtain ⟨V,v⟩ := h.union D
  obtain ⟨R,r⟩ := pairBox h V V
  obtain ⟨G,g⟩ := h.power R
  obtain ⟨B,b⟩ := h.union P
  obtain ⟨N,o⟩ := h.union B
  have keys {n X A} (e : Entry s P Q n X A) : s.mem n N := by
    obtain ⟨p,hp⟩ := h.pairing n X
    have pm := (h.kap n X p).mpr (.inr hp)
    -- Kuratowski first projection belongs to the double union.
    exact (o _).mpr ⟨p,(b _).mpr ⟨_,(e.1 _).mpr rfl,pm⟩,(hp _).mpr (.inl rfl)⟩
  have dom {n X A x} (e : Entry s P Q n X A) (hx : s.mem x X) : s.mem x V :=
    (v _).mpr ⟨X,d _ _ ((e.1 _).mpr rfl),hx⟩
  have graph {n X A z} (e : Entry s P Q n X A) (hz : Good s W C E X A z) : s.mem z G := by
    apply (g _).mpr
    intro t ht
    obtain ⟨x,y,rfl,hx,hy⟩ := hz.1 _ ht
    exact r _ _ (dom e hx) (dom e hy)
  obtain ⟨UV,uv⟩ := pairBox h N V
  obtain ⟨ZG,zg⟩ := pairBox h N G
  obtain ⟨S,ss⟩ := pairBox h G R
  obtain ⟨M',mm⟩ := pairBox h N S
  obtain ⟨U,u⟩ : ∃ U, ∀ t, s.mem t U ↔ s.mem t UV ∧
      ∃ n x X, t = s.pair n x ∧ Graph s P n X ∧ s.mem x X := by separate_fo h
  obtain ⟨Z,zs⟩ : ∃ Z, ∀ t, s.mem t Z ↔ s.mem t ZG ∧
      ∃ n z X A, t = s.pair n z ∧ Graph s P n X ∧ Graph s Q n A ∧ Good s W C E X A z :=
    by separate_fo h
  obtain ⟨I,ii⟩ : ∃ I, ∀ t, s.mem t I ↔ s.mem t M' ∧
      ∃ n z x y, t = s.pair n (s.pair z (s.pair x y)) ∧ Graph s z x y := by separate_fo h
  refine ⟨U,Z,I,?_⟩
  intro n X A e
  have code (z) : Graph s Z n z ↔ Good s W C E X A z := by
    refine (zs _).trans ⟨?_,fun hz => ⟨zg _ _ (keys e) (graph e hz),n,z,X,A,rfl,
      (e.1 _).mpr rfl,(e.2 _).mpr rfl,hz⟩⟩
    rintro ⟨_,_,_,_,_,eq,px,qa,w⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain rfl := (e.1 _).mp px
    obtain rfl := (e.2 _).mp qa
    exact w
  refine ⟨?_,code,?_⟩
  · intro x
    refine (u _).trans ⟨?_,fun hx => ⟨uv _ _ (keys e) (dom e hx),n,x,X,rfl,(e.1 _).mpr rfl,hx⟩⟩
    rintro ⟨_,_,_,_,eq,px,hx⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain rfl := (e.1 _).mp px
    exact hx
  · intro z x y hz hx hy
    refine (ii _).trans ⟨?_,fun w => ⟨mm _ _ (keys e) (ss _ _ (graph e ((code _).mp hz))
      (r _ _ (dom e hx) (dom e hy))),n,z,x,y,rfl,w⟩⟩
    rintro ⟨_,_,_,_,_,eq,w⟩
    obtain ⟨rfl,e'⟩ := h.pair_inj.mp eq
    obtain ⟨rfl,e''⟩ := h.pair_inj.mp e'
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e''
    exact w

end ZF.Factor

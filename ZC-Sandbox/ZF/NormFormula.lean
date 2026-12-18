import ZF.NormVal

/-!
# From an algebra of relations to comprehension of every internal formula

The algebra has no syntax or satisfaction predicate among its generators.
A formula is represented on converted assignments. The height requirement
is eventual so that two representations can share a single chart in the
implication case. Existential projection is restricted to the image of the
height injection at the bound variable.
-/
namespace ZF.Code.Norm
open Shift Lift
variable {M : Type} (s : Str M) (b u r a : M)
local notation "D" => (store s b)
local notation "J₀" => (tables s u r a (o s) (o s))

def Algebra (Z C : M) : Prop :=
  (∃ P, s.mem P C ∧ ∀ v, s.mem v a → ¬ s.mem v P) ∧
  (∀ i j, (D).num i → (D).num j → ∃ P, s.mem P C ∧
    ∀ v x y, s.mem v a → s.mem (c s i x) v → s.mem (c s j y) v → (s.mem v P ↔ x = y)) ∧
  (∀ i j R, (D).num i → (D).num j → s.mem R Z → ∃ P, s.mem P C ∧
    ∀ v x y, s.mem v a → s.mem (c s i x) v → s.mem (c s j y) v →
      (s.mem v P ↔ s.mem (c s x y) R)) ∧
  (∀ P Q, s.mem P C → s.mem Q C → ∃ V, s.mem V C ∧
    ∀ v, s.mem v a → (s.mem v V ↔ (s.mem v P → s.mem v Q))) ∧
  (∀ P, s.mem P C → ∃ V, s.mem V C ∧
    ∀ v, s.mem v a → (s.mem v V ↔ ∃ x w, s.mem x u ∧ Push s D J₀ v x w ∧ s.mem w P)) ∧
  (∀ P v i, s.mem P C → s.mem v a → (D).num i → ∃ y, s.mem y u ∧
    ∀ x w, s.mem x u → Upd D J₀ v i x w → (s.mem (c s x y) r ↔ s.mem w P))

def Rep (t F C m p f : M) :=
  ∃ P, s.mem P C ∧ ∀ v w, s.mem v a → Converted s b u a F f m v w →
    (s.mem w P ↔ s.mem (c s v p) t)

def Eventual (t F C m p : M) :=
  ∃ n, (D).num n ∧ ∀ f, Chart s b n f → Rep s b u a t F C m p f

variable {s b u r a} {H t l Z F C P Q m p q i j k : M}
local notation "J" => (tables s u r a t l)

theorem Algebra.conj (alg : Algebra s b u r a Z C) (ph : s.mem P C) (qh : s.mem Q C) :
    ∃ V, s.mem V C ∧ ∀ v, s.mem v a → (s.mem v V ↔ s.mem v P ∧ s.mem v Q) := by
  obtain ⟨B,hB,bot⟩ := alg.1
  have impl := alg.2.2.2.1
  obtain ⟨N,hN,neg⟩ := impl _ _ qh hB
  obtain ⟨I,hI,imp⟩ := impl _ _ ph hN
  obtain ⟨V,hV,res⟩ := impl _ _ hI hB
  refine ⟨V,hV,fun v hv => ?_⟩
  rw [res _ hv,imp _ hv,neg _ hv]
  constructor
  · intro e
    exact ⟨Classical.byContradiction (fun np => bot v hv (e fun p => (np p).elim)),
      Classical.byContradiction (fun nq => bot v hv (e fun _ q => (nq q).elim))⟩
  · exact fun h f => f h.1 h.2

theorem ev_bot (hs : Syntax s D H) (ht : Truth s D J)
    (alg : Algebra s b u r a Z C) (m F : M) : Eventual s b u a t F C m (o s) := by
  obtain ⟨B,hB,bot⟩ := alg.1
  exact ⟨_,nz hs,fun _ _ => ⟨B,hB,fun _ _ hv hw =>
    ⟨fun h => (bot _ hw.1 h).elim,fun h => (ht.1 _ hv h).elim⟩⟩⟩

theorem ev_eq (hs : Syntax s D H) (ha : Assignments s D J)
    (ht : Truth s D J) (hp : Levels s b u r Z F) (alg : Algebra s b u r a Z C)
    (hi : (D).ap m i k) (hj : (D).ap m j k) : Eventual s b u a t F C m (eqF s i j) := by
  have ni := (app hs hi).2.1
  have nj := (app hs hj).2.1
  obtain ⟨P,hP,test⟩ := alg.2.1 _ _ ni nj
  refine ⟨_,nz hs,?_⟩
  intro f ch
  obtain ⟨g,hg⟩ := ap_total hs ch.1 (app hs hi).2.2
  refine ⟨P,hP,?_⟩
  intro v w hv hw
  obtain ⟨x,d,hx,hd,hix,hid,qd⟩ := read_pair hs ha hp hi hg hv hw
  obtain ⟨y,e,hy,he,hjy,hje,qe⟩ := read_pair hs ha hp hj hg hv hw
  apply (test _ _ _ hw.1 hid hje).trans
  apply Iff.trans _ (ht.2.1 _ _ _ _ _ hv ni nj hix hjy).symm
  have inj := (hp g (app hs hg).2.2).1
  constructor
  · rintro rfl
    exact inj.2.2 _ _ _ hx hy hd qd qe
  · rintro rfl
    exact inj.2.1 _ _ _ hx hd he qd qe

theorem ev_mem (hs : Syntax s D H) (ha : Assignments s D J)
    (ht : Truth s D J) (hp : Levels s b u r Z F) (alg : Algebra s b u r a Z C)
    (hi : (D).ap m i k) (hj : (D).ap m j (su s k)) :
    Eventual s b u a t F C m (memF s i j) := by
  have ni := (app hs hi).2.1
  have nj := (app hs hj).2.1
  have nk := (app hs hi).2.2
  refine ⟨k,nk,?_⟩
  intro f ch
  obtain ⟨g,gl,gr⟩ := ch.2 _ nk (refl k)
  obtain ⟨R,hR,edge⟩ := (hp g (app hs gr).2.2).2.1
  obtain ⟨P,hP,test⟩ := alg.2.2.1 _ _ _ ni nj hR
  refine ⟨P,hP,?_⟩
  intro v w hv hw
  obtain ⟨x,d,hx,hd,hix,hid,qd⟩ := read_pair hs ha hp hi gl hv hw
  obtain ⟨y,e,hy,he,hjy,hje,qe⟩ := read_pair hs ha hp hj gr hv hw
  exact (test _ _ _ hw.1 hid hje).trans ((edge x y d e hx hy hd he qd qe).trans
    (ht.2.2.1 _ _ _ _ _ hv ni nj hix hjy).symm)

theorem ev_imp (z : CodeModels s) (hs : Syntax s D H) (ind : NumInd s D)
    (ht : Truth s D J) (alg : Algebra s b u r a Z C)
    (ip : (D).strat m p) (iq : (D).strat m q)
    (ep : Eventual s b u a t F C m p) (eq : Eventual s b u a t F C m q) :
    Eventual s b u a t F C m (impF s p q) := by
  obtain ⟨i,ni,pi⟩ := ep
  obtain ⟨j,nj,qj⟩ := eq
  obtain ⟨n,nn,g,h⟩ : ∃ n, (D).num n ∧ Le s b i n ∧ Le s b j n := by
    rcases linear z hs ind ni nj with e|e
    · exact ⟨j,nj,e,refl _⟩
    · exact ⟨i,ni,refl _,e⟩
  refine ⟨n,nn,?_⟩
  intro f ch
  obtain ⟨P,hP,pt⟩ := pi f (restrict g ch)
  obtain ⟨Q,hQ,qt⟩ := qj f (restrict h ch)
  obtain ⟨V,hV,impl⟩ := alg.2.2.2.1 _ _ hP hQ
  refine ⟨V,hV,?_⟩
  intro v w hv hw
  apply (impl _ hw.1).trans
  apply Iff.trans _ (ht.2.2.2.1 _ _ _ hv (type_ok hs ip).2 (type_ok hs iq).2).symm
  exact imp_congr (pt _ _ hv hw) (qt _ _ hv hw)

theorem ev_ex (hs : Syntax s D H) (ha : Assignments s D J)
    (ht : Truth s D J) (hp : Levels s b u r Z F) (alg : Algebra s b u r a Z C)
    (hm : (D).env m) (nk : (D).num k) (ip : (D).strat (put s k m) p)
    (ep : Eventual s b u a t F C (put s k m) p) :
    Eventual s b u a t F C m (exF s p) := by
  obtain ⟨n,nn,ih⟩ := ep
  refine ⟨n,nn,?_⟩
  intro f ch
  obtain ⟨g,hg⟩ := ap_total hs ch.1 nk
  have level := hp g (app hs hg).2.2
  obtain ⟨R,hR,dom⟩ := level.2.2.1
  obtain ⟨I,hI,test⟩ := alg.2.2.1 _ _ _ (nz hs) (nz hs) hR
  obtain ⟨P,hP,pt⟩ := ih f ch
  obtain ⟨W,hW,both⟩ := alg.conj hI hP
  obtain ⟨V,hV,proj⟩ := alg.2.2.2.2.1 _ hW
  refine ⟨V,hV,?_⟩
  intro v w hv hw
  apply (proj _ hw.1).trans
  apply Iff.trans _ (ht.2.2.2.2.1 _ _ hv (type_ok hs ip).2).symm
  have push := ha.2.2.2.2.2.1
  constructor
  · rintro ⟨y,e,hy,he,hwe⟩
    obtain ⟨hie,hpe⟩ := (both _ he.1).mp hwe
    obtain ⟨x,hx,q⟩ := (dom _ hy).mp ((test _ _ _ he.1 he.2.1 he.2.1).mp hie)
    obtain ⟨d,hd⟩ := push _ _ hv hx
    have cv := converted_push hs ha hp hm hg hw hx hy q hd he
    exact ⟨x,d,hx,hd,(pt _ _ hd.1 cv).mp hpe⟩
  · rintro ⟨x,d,hx,hd,htd⟩
    obtain ⟨y,hy,q⟩ := level.1.1 _ hx
    obtain ⟨e,he⟩ := push _ _ hw.1 hy
    have cv := converted_push hs ha hp hm hg hw hx hy q hd he
    have hie := (test _ _ _ he.1 he.2.1 he.2.1).mpr ((dom _ hy).mpr ⟨x,hx,q⟩)
    exact ⟨y,e,hy,he,(both _ he.1).mpr ⟨hie,(pt _ _ hd.1 cv).mpr htd⟩⟩

set_option maxHeartbeats 3000000 in
/-- Induction takes place *inside* the code model. Separation forms the
set of pairs for which the chart bound exists. No recursion on an external
formula, rank, variable number or type occurs in this proof. -/
theorem ev_all (z : CodeModels s) (hs : Syntax s D H) (ind : NumInd s D)
    (si : StratInd s D) (ha : Assignments s D J) (ht : Truth s D J)
    (hp : Levels s b u r Z F) (alg : Algebra s b u r a Z C) :
    ∀ m p, (D).strat m p → Eventual s b u a t F C m p := by
  obtain ⟨X,hX⟩ : ∃ X, ∀ e, s.mem e X ↔ s.mem e H ∧
      ∃ m p, e = c s m p ∧ Eventual s b u a t F C m p := by code_sep z
  obtain ⟨hH,_,_,_,_,hfm,_,henv,_,_,_,_,_,_,_,_,_,sb,se,sm,simp',sx⟩ :=
    (show Syntax s D H from hs)
  have putX : ∀ {m p}, (D).strat m p → Eventual s b u a t F C m p → s.mem (c s m p) X := by
    intro m p sp good
    obtain ⟨hm,fp⟩ := type_ok hs sp
    exact (hX _).mpr ⟨hH.2 _ _ (henv _ hm) (hfm _ fp),m,p,rfl,good⟩
  have getX : ∀ {m p}, s.mem (c s m p) X → Eventual s b u a t F C m p := by
    intro m p hx
    obtain ⟨_,m',p',eq,h⟩ := (hX _).mp hx
    obtain ⟨rfl,rfl⟩ := z.pair_inj.mp eq
    exact h
  intro m p sp
  apply getX
  refine si X ?_ ?_ ?_ ?_ ?_ m p sp
  · exact fun m hm => putX (sb _ hm) (ev_bot hs ht alg m F)
  · exact fun _ _ _ _ qi qj => putX (se _ _ _ _ qi qj) (ev_eq hs ha ht hp alg qi qj)
  · exact fun _ _ _ _ qi qj => putX (sm _ _ _ _ qi qj) (ev_mem hs ha ht hp alg qi qj)
  · exact fun _ _ _ ip iq xp xq =>
      putX (simp' _ _ _ ip iq) (ev_imp z hs ind ht alg ip iq (getX xp) (getX xq))
  · exact fun _ _ _ hm hk ip xp =>
      putX (sx _ _ _ hk ip) (ev_ex hs ha ht hp alg hm hk ip (getX xp))

def Extensional (s : Str M) (u r : M) :=
  ∀ x y, s.mem x u → s.mem y u →
    (∀ d, s.mem d u → (s.mem (c s d x) r ↔ s.mem (c s d y) r)) → x = y

/-- A single unary section and a single level preimage suffice, even when
the formula has externally nonstandard depth. -/
theorem normalize (z : CodeModels s) (hs : Syntax s D H) (ind : NumInd s D)
    (si : StratInd s D) (full : FullAssignments s b u a) (inh : ∃ x, s.mem x u)
    (ht : Truth s D J) (ext : Extensional s u r)
    (hp : Levels s b u r Z F) (alg : Algebra s b u r a Z C) : NFconditions D J := by
  have ha : Assignments s D J := full_assign z hs full inh
  refine ⟨ext,?_⟩
  intro v m p i hv sp ni
  obtain ⟨n,nn,ev⟩ := ev_all z hs ind si ha ht hp alg m p sp
  obtain ⟨f,ch⟩ := charts z hs ind nn
  obtain ⟨P,hP,pt⟩ := ev f ch
  have hm := (type_ok hs sp).1
  obtain ⟨k,hk⟩ := ap_total hs hm ni
  obtain ⟨j,hj⟩ := ap_total hs ch.1 (app hs hk).2.2
  obtain ⟨w,hw⟩ := convert z hs full hp hm ch.1 hv
  obtain ⟨y,hy,sec⟩ := alg.2.2.2.2.2 _ _ _ hP hw.1 ni
  have level := hp _ (app hs hj).2.2
  obtain ⟨d,hd,pre⟩ := level.2.2.2 _ hy
  refine ⟨d,hd,?_⟩
  intro x e hx upd
  obtain ⟨g,hg,powg⟩ := level.1.1 _ hx
  obtain ⟨e',he'⟩ := convert z hs full hp hm ch.1 upd.1
  have upd' := converted_upd hs ha hp hk hj hv hw hg powg upd he'
  exact (pre _ _ hx hg powg).trans ((sec _ _ hg upd').trans (pt _ _ upd.1 he'))

end ZF.Code.Norm

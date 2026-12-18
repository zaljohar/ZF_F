import ZF.Frame

/-!
# The finite extensional basis inside pure first-order ZC

Starting with a set-coded linked frame, construct a set of points A and
a membership table B contained in A × A. Quantifiers in the resulting
basis range over A. The proof needs only the finite trace properties in
Frame.lean. The comparison f is used in the external interpretation,
never as a parameter of a trace requirement.
-/

namespace ZF.Inc
open Stage
variable {M : Type} (s : Str M)

/-- An actual set and a binary table satisfying extensionality and the
five existence principles, with repetitions permitted in unordered pairs. -/
def Basis (A B : M) :=
  (∀ t, s.mem t B → Codes.InProduct s A A t) ∧
  (∃ x, s.mem x A) ∧
  (∀ a b, s.mem a A → s.mem b A →
    (∀ x, s.mem x A → (Graph s B x a ↔ Graph s B x b)) → a = b) ∧
  (∀ a b, s.mem a A → s.mem b A → ∃ d, s.mem d A ∧
    ∀ x, s.mem x A → (Graph s B x d ↔ ¬Graph s B x a ∨ ¬Graph s B x b)) ∧
  (∀ a, s.mem a A → ∃ d, s.mem d A ∧ ∀ x, s.mem x A → (Graph s B x d ↔ x = a)) ∧
  (∀ a, s.mem a A → ∃ d, s.mem d A ∧ ∀ x, s.mem x A →
    (Graph s B x d ↔ ∃ y, s.mem y A ∧ Graph s B y a ∧ Graph s B x y)) ∧
  (∀ a b, s.mem a A → s.mem b A → ∃ d, s.mem d A ∧ ∀ p, s.mem p A →
    (Graph s B p d ↔ ∃ x y z, s.mem x A ∧ s.mem y A ∧ s.mem z A ∧
      Pair s A B x z p ∧ Edge s A B a x y ∧ Edge s A B b y z)) ∧
  (∃ d, s.mem d A ∧ ∀ p, s.mem p A →
    (Graph s B p d ↔ ∃ x y, s.mem x A ∧ s.mem y A ∧
      Pair s A B x y p ∧ Overlap s A B x y))

def Interpretation (D E S P f A B : M) :=
  (∀ x, s.mem x A ↔ On s D E S x) ∧
  (∀ t, s.mem t B → Codes.InProduct s A A t) ∧
  ∀ x a u, s.mem x A → Match s D E S P f a u → (Graph s B x a ↔ Graph s E x u)

def Interprets :=
  ∀ D E S P f, Weak s D E S P → Link s D E S P f →
    ∃ A B, Interpretation s D E S P f A B ∧ Basis s A B

variable {s} {D E S P f A B : M}

/-- Separate the table of the new relation from A × A. -/
theorem interpretation (h : Models s) (l : Link s D E S P f) :
    ∃ A B, Interpretation s D E S P f A B := by
  obtain ⟨A,hA⟩ : ∃ A, ∀ x, s.mem x A ↔ s.mem x D ∧ Graph s E x S := by separate_fo h
  obtain ⟨X,hX⟩ := Codes.product h A A
  obtain ⟨B,hB⟩ : ∃ B, ∀ t, s.mem t B ↔ s.mem t X ∧
    ∃ x a u, t = s.pair x a ∧ Match s D E S P f a u ∧ Graph s E x u := by separate_fo h
  refine ⟨A,B,hA,fun t ht => (hX _).mp ((hB t).mp ht).1,?_⟩
  intro x a u hx hu
  constructor
  · intro e
    obtain ⟨y,b,v,eq,hv,hy⟩ := ((hB _).mp e).2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    obtain rfl := (l.2.2.1 _ _ _ _ hu hv).mp rfl
    exact hy
  · intro e
    exact (hB _).mpr ⟨(hX _).mpr ⟨x,a,hx,(hA _).mpr hu.1,rfl⟩,x,a,u,rfl,hu,e⟩

namespace Interpretation

variable (w : Weak s D E S P) (l : Link s D E S P f) (b : Interpretation s D E S P f A B)

private theorem within {u x : M} (hu : On s D E P u) (hx : s.mem x D) (e : Graph s E x u)
    (w : Weak s D E S P) (b : Interpretation s D E S P f A B) : s.mem x A :=
  (b.1 x).mpr ⟨hx,w.2.2.1 _ hu _ hx e⟩

private theorem reach {u : M} (hu : On s D E P u) (l : Link s D E S P f) :
    ∃ a, Match s D E S P f a u := by
  obtain ⟨a,ha,e⟩ := l.2.1 _ hu
  exact ⟨a,ha,hu,e⟩

private theorem image {a : M} (ha : s.mem a A) (l : Link s D E S P f)
    (b : Interpretation s D E S P f A B) : ∃ u, Match s D E S P f a u := by
  have h := (b.1 _).mp ha
  obtain ⟨u,hu,e⟩ := l.1 _ h
  exact ⟨u,h,hu,e⟩

include l b in
private theorem collect {φ : M → Prop} (hp : Collect s D E S P φ) :
    ∃ d, s.mem d A ∧ ∀ x, s.mem x A → (Graph s B x d ↔ φ x) := by
  obtain ⟨u,hu,h⟩ := hp
  obtain ⟨d,hd⟩ := reach hu l
  exact ⟨d,(b.1 _).mpr hd.1,fun x hx =>
    (b.2.2 _ _ _ hx hd).trans (h x ((b.1 _).mp hx))⟩

include w l b in
private theorem pull {φ : M → Prop} (hp : Loops s D E P φ) :
    ∃ d, s.mem d A ∧ ∀ x u, Match s D E S P f x u → (Graph s B x d ↔ φ u) := by
  obtain ⟨Q,hQ,h⟩ := hp
  obtain ⟨R,hR,tr⟩ := l.2.2.2.2 _ hQ
  obtain ⟨d,hd,e⟩ := collect l b (w.2.2.2.2.2.1 _ hR)
  exact ⟨d,hd,fun x u hm => (e x ((b.1 _).mpr hm.1)).trans
    ((tr _ _ _ _ hm hm).trans (h u hm.2.1))⟩

include w l b in
private theorem loops {a : M} (ha : s.mem a A) :
    ∃ Q, s.mem Q D ∧ ∀ x u, Match s D E S P f x u → (Edge s D E Q u u ↔ Graph s B x a) := by
  obtain ⟨v,hv⟩ := image ha l b
  obtain ⟨R,hR,e⟩ := w.2.2.2.2.2.2.2.1 _ hv.2.1
  obtain ⟨Q,hQ,tr⟩ := l.2.2.2.1 _ hR
  refine ⟨Q,hQ,fun x u hm => ?_⟩
  exact (tr _ _ _ _ hm hm).symm.trans ((e x hm.1).trans
    (b.2.2 x _ _ ((b.1 _).mpr hm.1) hv).symm)

include w b in
private theorem pair_eq {x y p u : M} (hx : s.mem x A) (hy : s.mem y A)
    (hm : Match s D E S P f p u) :
    Pair s A B x y p ↔ Pair s D E x y u := by
  constructor
  · intro hp z hz
    constructor
    · intro e
      have h := within hm.2.1 hz e w b
      exact (hp z h).mp ((b.2.2 _ _ _ h hm).mpr e)
    · rintro (rfl|rfl)
      · exact (b.2.2 _ _ _ hx hm).mp ((hp _ hx).mpr (.inl rfl))
      · exact (b.2.2 _ _ _ hy hm).mp ((hp _ hy).mpr (.inr rfl))
  · intro hu z hz
    exact (b.2.2 _ _ _ hz hm).trans (hu z ((b.1 _).mp hz).1)

include w l b in
private theorem pair_trace {a : M} (ha : s.mem a A) :
    ∃ Q, s.mem Q D ∧ ∀ x y, s.mem x A → s.mem y A →
      (Edge s A B a x y ↔ ReadPair s D E P Q x y) := by
  obtain ⟨Q,hQ,h⟩ := loops w l b ha
  refine ⟨Q,hQ,fun x y hx hy => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,e,t⟩
    obtain ⟨u,hm⟩ := image hp l b
    exact ⟨u,hm.2.1,(h _ _ hm).mpr e,(pair_eq w b hx hy hm).mp t⟩
  · rintro ⟨u,hu,e,t⟩
    obtain ⟨p,hm⟩ := reach hu l
    exact ⟨p,(b.1 _).mpr hm.1,(h _ _ hm).mp e,(pair_eq w b hx hy hm).mpr t⟩

include w l b in
private theorem unions {a : M} (ha : s.mem a A) :
    ∃ d, s.mem d A ∧ ∀ x, s.mem x A →
      (Graph s B x d ↔ ∃ y, s.mem y A ∧ Graph s B y a ∧ Graph s B x y) := by
  obtain ⟨Q,hQ,h⟩ := loops w l b ha
  obtain ⟨d,hd,e⟩ := collect l b (w.2.2.2.2.2.2.1 _ hQ)
  refine ⟨d,hd,fun x hx => (e _ hx).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,t,xu⟩
    obtain ⟨y,hm⟩ := reach hu l
    exact ⟨y,(b.1 _).mpr hm.1,(h _ _ hm).mp t,(b.2.2 _ _ _ hx hm).mpr xu⟩
  · rintro ⟨y,hy,t,xy⟩
    obtain ⟨u,hm⟩ := image hy l b
    exact ⟨u,hm.2.1,(h _ _ hm).mpr t,(b.2.2 _ _ _ hx hm).mp xy⟩

include w l b in
private theorem compose {a c : M} (ha : s.mem a A) (hc : s.mem c A) :
    ∃ d, s.mem d A ∧ ∀ p, s.mem p A →
      (Graph s B p d ↔ ∃ x y z, s.mem x A ∧ s.mem y A ∧ s.mem z A ∧
        Pair s A B x z p ∧ Edge s A B a x y ∧ Edge s A B c y z) := by
  obtain ⟨Q,hQ,q⟩ := pair_trace w l b ha
  obtain ⟨R,hR,r⟩ := pair_trace w l b hc
  obtain ⟨d,hd,e⟩ := pull w l b (w.2.2.2.2.2.2.2.2.1 _ _ hQ hR)
  refine ⟨d,hd,fun p hp => ?_⟩
  obtain ⟨u,hm⟩ := image hp l b
  refine (e p u hm).trans ⟨?_,?_⟩
  · rintro ⟨x,y,z,hx,hy,hz,t,xy,yz⟩
    have ax := (b.1 _).mpr hx
    have ay := (b.1 _).mpr hy
    have az := (b.1 _).mpr hz
    exact ⟨x,y,z,ax,ay,az,(pair_eq w b ax az hm).mpr t,
      (q _ _ ax ay).mpr xy,(r _ _ ay az).mpr yz⟩
  · rintro ⟨x,y,z,hx,hy,hz,t,xy,yz⟩
    exact ⟨x,y,z,(b.1 _).mp hx,(b.1 _).mp hy,(b.1 _).mp hz,
      (pair_eq w b hx hz hm).mp t,(q _ _ hx hy).mp xy,(r _ _ hy hz).mp yz⟩

include w b in
private theorem overlap_eq {x y u v : M} (hu : Match s D E S P f x u) (hv : Match s D E S P f y v) :
    Overlap s D E u v ↔ Overlap s A B x y := by
  constructor
  · rintro ⟨z,hz,e,d⟩
    have az := within hu.2.1 hz e w b
    exact ⟨z,az,(b.2.2 _ _ _ az hu).mpr e,(b.2.2 _ _ _ az hv).mpr d⟩
  · rintro ⟨z,hz,e,d⟩
    exact ⟨z,((b.1 _).mp hz).1,(b.2.2 _ _ _ hz hu).mp e,(b.2.2 _ _ _ hz hv).mp d⟩

include w l b in
private theorem intersection :
    ∃ d, s.mem d A ∧ ∀ p, s.mem p A →
      (Graph s B p d ↔ ∃ x y, s.mem x A ∧ s.mem y A ∧
        Pair s A B x y p ∧ Overlap s A B x y) := by
  obtain ⟨Q,hQ,q⟩ := w.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R,hR,tr⟩ := l.2.2.2.2 _ hQ
  have read (x y) (hx : s.mem x A) (hy : s.mem y A) :
      Edge s D E R x y ↔ Overlap s A B x y := by
    obtain ⟨u,hu⟩ := image hx l b
    obtain ⟨v,hv⟩ := image hy l b
    exact (tr _ _ _ _ hu hv).trans ((q _ _ hu.2.1 hv.2.1).trans (overlap_eq w b hu hv))
  obtain ⟨d,hd,e⟩ := pull w l b (w.2.2.2.2.2.2.2.2.2.1 _ hR)
  refine ⟨d,hd,fun p hp => ?_⟩
  obtain ⟨u,hm⟩ := image hp l b
  refine (e p u hm).trans ⟨?_,?_⟩
  · rintro ⟨x,y,hx,hy,t,r⟩
    have ax := (b.1 _).mpr hx
    have ay := (b.1 _).mpr hy
    exact ⟨x,y,ax,ay,(pair_eq w b ax ay hm).mpr t,(read _ _ ax ay).mp r⟩
  · rintro ⟨x,y,hx,hy,t,r⟩
    exact ⟨x,y,(b.1 _).mp hx,(b.1 _).mp hy,
      (pair_eq w b hx hy hm).mp t,(read _ _ hx hy).mpr r⟩

include w l b in
theorem basis : Basis s A B := by
  refine ⟨b.2.1,?_,?_,?_,?_,fun _ => unions w l b,
    fun _ _ => compose w l b,intersection w l b⟩
  · obtain ⟨x,hx⟩ := w.1
    exact ⟨x,(b.1 _).mpr hx⟩
  · intro a c ha hc e
    obtain ⟨u,hu⟩ := image ha l b
    obtain ⟨v,hv⟩ := image hc l b
    apply (l.2.2.1 _ _ _ _ hu hv).mpr
    apply w.2.1 _ _ hu.2.1 hv.2.1
    intro x hx
    constructor
    · intro h
      have ax := within hu.2.1 hx h w b
      exact (b.2.2 _ _ _ ax hv).mp ((e x ax).mp ((b.2.2 _ _ _ ax hu).mpr h))
    · intro h
      have ax := within hv.2.1 hx h w b
      exact (b.2.2 _ _ _ ax hu).mp ((e x ax).mpr ((b.2.2 _ _ _ ax hv).mpr h))
  · intro a c ha hc
    obtain ⟨u,hu⟩ := image ha l b
    obtain ⟨v,hv⟩ := image hc l b
    obtain ⟨d,hd,e⟩ := collect l b (w.2.2.2.1 _ _ hu.2.1 hv.2.1)
    exact ⟨d,hd,fun x hx => (e x hx).trans
      (or_congr (not_congr (b.2.2 _ _ _ hx hu).symm) (not_congr (b.2.2 _ _ _ hx hv).symm))⟩
  · exact fun _ ha => collect l b (w.2.2.2.2.1 _ ((b.1 _).mp ha))

end Interpretation

theorem interprets (h : Models s) : Interprets s := by
  intro D E S P f w l
  obtain ⟨A,B,b⟩ := interpretation h l
  exact ⟨A,B,b,Interpretation.basis w l b⟩

theorem interpret (h : Models s) {D E S P f : M} (w : Weak s D E S P)
    (l : Link s D E S P f) : ∃ A B, Basis s A B := by
  obtain ⟨A,B,_,e⟩ := interprets h D E S P f w l
  exact ⟨A,B,e⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

def interpretSentence : Sentence Interprets := by reify_fo

theorem interpret_closed : interpretSentence.form.Closed := by check_fo_closed

def InterpretStatement := purify interpretSentence.form

theorem interpret_is_sentence : PureForm InterpretStatement ∧ InterpretStatement.Closed :=
  ⟨purify_pure _,purify_closed interpret_closed⟩

theorem zc_interpret : Proves PureZC InterpretStatement := by
  apply (pure_iff interpretSentence.form).mpr
  apply complete
  intro T _ r hr v
  exact (interpretSentence.correct r v).mpr (interprets hr)

end ZF.Inc

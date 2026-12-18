import ZF.RecordList
import ZF.HomPower
import ZF.HomInj
import ZF.RecordAction

namespace ZF.Record
open Stage Window Codes Hom
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
variable {M : Type} (s : Str M)

/-- O indexes a possibly nonunique collection of orbit descriptions.
Indices for one enumeration e separate all of its stabilizer orbits. -/
def Options (N W T E U X A J O : M) :=
  (∀ e x, (∃ D L, Small s N D ∧ Small s U L ∧ Word s D L e) → s.mem x X →
    ∃ j, s.mem j J ∧ Graph s O (s.pair e x) j) ∧
  (∀ g e d x y, Auto s W T E g → Word s N U e → Word s N U d →
    WordMove s g e d → s.mem x X → Acts s A g x y → ∀ j,
    Graph s O (s.pair e x) j → Graph s O (s.pair d y) j) ∧
  ∀ e x y j, (∃ D L, Small s N D ∧ Small s U L ∧ Word s D L e) →
    s.mem x X → s.mem y X → Graph s O (s.pair e x) j → Graph s O (s.pair e y) j →
    ∃ g, Auto s W T E g ∧ WordMove s g e e ∧ Acts s A g x y

def Mark (J O y e t : M) :=
  ∀ i, s.mem i t ↔ s.mem i J ∧ ∃ x, s.mem x y ∧ Graph s O (s.pair e x) i

def Offered (R J O y H : M) :=
  ∀ t, s.mem t H ↔ ∃ e, Graph s R y e ∧ Mark s J O y e t

def Select (R J O p y t : M) := ∃ H, Offered s R J O y H ∧ Graph s p H t

def Code (R J O p y z : M) :=
  ∃ t D, z = s.pair t D ∧ Select s R J O p y t ∧
    ∀ e, s.mem e D ↔ Graph s R y e ∧ Mark s J O y e t

def Choice (R J O Y p : M) :=
  ∀ y, s.mem y Y → ∃ t, (∃ e, Graph s R y e ∧ Mark s J O y e t) ∧
    ∀ u, Select s R J O p y u ↔ u = t

variable {s} {N W T E V U D L B A I J X Y H R F f g k p e d c t x y z a b i
    C K O Z Q w u v j r l q m n S : M}

theorem Enums.word (r : Enums s N W T E U X A Y B R) (hy : s.mem y Y)
    (e' : Graph s R y e) : Word s N U e := by
  obtain ⟨_,d,_,a⟩ := r.1 _ hy
  exact d.word ((a _).mp e')

theorem Enums.small (r : Enums s N W T E U X A Y B R) (hy : s.mem y Y)
    (e' : Graph s R y e) : ∃ D L, Small s N D ∧ Small s U L ∧ Word s D L e := by
  obtain ⟨_,⟨D,L,d,l,w⟩,_,a⟩ := r.1 _ hy
  exact ⟨D,L,d,l,w _ ((a _).mp e')⟩

theorem Mark.sub (m : Mark s J O y e t) : Sub s t J :=
  fun _ h => ((m _).mp h).1

theorem choice (h : Models s) (r : Enums s N W T E U X A Y B R) (J O : M) :
    ∃ p, Choice s R J O Y p := by
  obtain ⟨P,a⟩ := h.power J
  obtain ⟨Q,b⟩ := h.power P
  obtain ⟨p,d⟩ := h.choice Q
  refine ⟨p,?_⟩
  intro y hy
  obtain ⟨H,c⟩ : ∃ H, ∀ t, s.mem t H ↔ s.mem t P ∧
      ∃ e, Graph s R y e ∧ Mark s J O y e t := by separate_fo h
  have off : Offered s R J O y H := fun t => (c _).trans ⟨And.right,fun u =>
    ⟨(a _).mpr (by obtain ⟨_,_,m⟩ := u; exact Mark.sub m),u⟩⟩
  obtain ⟨_,_,⟨e,he⟩,g⟩ := r.1 _ hy
  obtain ⟨v,m⟩ : ∃ v, Mark s J O y e v := by unfold Mark; separate_fo h
  obtain ⟨t,ht,f⟩ := d _ ((b H).mpr fun _ l => ((c _).mp l).1)
    ⟨_,(off _).mpr ⟨_,(g _).mpr he,m⟩⟩
  refine ⟨t,(off _).mp ht,fun u => Iff.trans ?_ (f u)⟩
  constructor
  · rintro ⟨G,q,l⟩
    obtain rfl : G = H := h.ext fun i => (q i).trans (off i).symm
    exact l
  · exact fun l => ⟨_,off,l⟩

theorem Choice.code (c : Choice s R J O Y p) (h : Models s)
    (r : Enums s N W T E U X A Y B R) (hy : s.mem y Y) :
    ∃ z, Valid s N U J z ∧ ∀ w, Code s R J O p y w ↔ w = z := by
  obtain ⟨t,⟨_,_,m⟩,a⟩ := c _ hy
  obtain ⟨H,⟨D,L,d,l,w⟩,_,b⟩ := r.1 _ hy
  obtain ⟨G,u⟩ : ∃ G, ∀ e, s.mem e G ↔ s.mem e H ∧ Mark s J O y e t := by separate_fo h
  have j (e) := (u e).trans (and_congr (b e).symm Iff.rfl)
  refine ⟨s.pair t G,⟨t,G,rfl,m.sub,D,L,d,l,fun _ v => w _ ((u _).mp v).1⟩,?_⟩
  intro z
  constructor
  · rintro ⟨t',F,rfl,p',q⟩
    obtain rfl := (a _).mp p'
    exact congrArg (s.pair _) (h.ext fun i => (q i).trans (j i).symm)
  · rintro rfl; exact ⟨_,_,rfl,(a _).mpr rfl,j⟩

end ZF.Record

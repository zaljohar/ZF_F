import ZF.MatchBase
import ZF.Run

/-!
# Four successive moves as one round

Room at (i,v) means that a counter at i can take v further steps
within the horizon d. A witness is an internally represented path,
so no external arithmetic on the model's naturals enters the argument.
-/
namespace ZF.Clock
open Stage Codes
variable {M : Type} (s : Str M)

def Room (d i v : M) :=
  ∃ f, Graph s f s.zero i ∧
    ∀ k l x, s.mem k v → Succ s k l → Graph s f k x →
      ∃ y, Graph s f l y ∧ Succ s x y ∧ Up s d y

def Four (x y : M) :=
  ∃ a b c, Succ s x a ∧ Succ s a b ∧ Succ s b c ∧ Succ s c y

def Clock (N f : M) :=
  Graph s f s.zero s.zero ∧
  (∀ i, s.mem i N → ∃ x, s.mem x N ∧ ∀ y, Graph s f i y ↔ y = x) ∧
  ∀ i j x y, s.mem i N → Succ s i j → Graph s f i x → Graph s f j y → Four s x y

variable {s} {N d i v u f : M}

theorem room_init (h : Models s) (hd : Num s d) : Room s d s.zero d := by
  obtain ⟨B,b⟩ := h.adjoin d d
  obtain ⟨C,c⟩ := pairBox h B B
  obtain ⟨F,g⟩ : ∃ F, ∀ z, s.mem z F ↔ s.mem z C ∧ ∃ t, z = s.pair t t := by
    separate_fo h
  have diag (t) (ht : Up s d t) : Graph s F t t :=
    (g _).mpr ⟨c t t (promote b ht) (promote b ht),t,rfl⟩
  refine ⟨F,diag s.zero (numGood h hd).2.1,?_⟩
  intro k l x kd kl kx
  obtain ⟨a,e⟩ := ((g _).mp kx).2
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  have ld := (numGood h hd).2.2 _ _ kd kl
  exact ⟨l,diag _ ld,kl,ld⟩

theorem Room.idle (r : Room s d i v) (step : Succ s u v) : Room s d i u := by
  obtain ⟨F,fi,r⟩ := r
  exact ⟨F,fi,fun k l x ku => r k l x (promote step (.inr ku))⟩

theorem Room.advance (h : Models s) (hd : Num s d) (r : Room s d i v)
    (nv : Num s v) (step : Succ s u v) :
    s.mem i d ∧ ∃ j, Succ s i j ∧ Room s d j u := by
  have nu := numLt h nv (succMem step)
  obtain ⟨F,fi,r⟩ := r
  obtain ⟨one,ho⟩ := h.adjoin s.zero s.zero
  obtain ⟨j,gj,ij,jd⟩ := r s.zero one i (promote step (numGood h nu).2.1) ho fi
  obtain ⟨B,b⟩ := h.adjoin d d
  obtain ⟨C,c⟩ := pairBox h v B
  obtain ⟨G,g⟩ : ∃ G, ∀ z, s.mem z G ↔ s.mem z C ∧
    ∃ k l x, z = s.pair k x ∧ Succ s k l ∧ Graph s F l x := by separate_fo h
  refine ⟨strip (numGood h hd).1 jd (succMem ij),j,ij,G,?_,?_⟩
  · exact (g _).mpr ⟨c _ _ (promote step (numGood h nu).2.1) (promote b jd),
      s.zero,one,j,rfl,ho,gj⟩
  intro k l x ku kl gx
  obtain ⟨k',m,x',e,sk,gx'⟩ := ((g _).mp gx).2
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  obtain rfl := succEq h kl sk
  obtain ⟨w,sw⟩ := h.adjoin l l
  have lv := promote step ((numGood h nu).2.2 _ _ ku kl)
  obtain ⟨y,wy,xy,yd⟩ := r l w x lv sw gx'
  exact ⟨y,(g _).mpr ⟨c _ _ lv (promote b yd),l,w,y,rfl,sw,wy⟩,xy,yd⟩

theorem clock (h : Models s) (hn : Omega s N) : ∃ f, Clock s N f := by
  obtain ⟨L,l⟩ := pairBox h N N
  obtain ⟨B,b⟩ := pairBox h L N
  obtain ⟨R,r⟩ : ∃ R, ∀ z, s.mem z R ↔ s.mem z B ∧
    ∃ i x y, z = s.pair (s.pair i x) y ∧ Four s x y := by separate_fo h
  have next : ∀ i x, s.mem i N → s.mem x N → ∃ y, s.mem y N ∧ Run.Step s R i x y := by
    intro i x hi hx
    obtain ⟨a,xa⟩ := h.adjoin x x
    obtain ⟨u,au⟩ := h.adjoin a a
    obtain ⟨v,uv⟩ := h.adjoin u u
    obtain ⟨y,vy⟩ := h.adjoin v v
    have ny := (hn _).mpr (succNum h (succNum h (succNum h (succNum h
      ((hn x).mp hx) xa) au) uv) vy)
    exact ⟨y,ny,(r _).mpr ⟨b _ _ (l _ _ hi hx) ny,i,x,y,rfl,a,u,v,xa,au,uv,vy⟩⟩
  obtain ⟨g,a,z,t,_⟩ := Run.dc h N N R s.zero hn ((hn _).mpr (numZero s)) next
  refine ⟨g,a,z,?_⟩
  intro i j x y ni ij gx gy
  obtain ⟨i',x',y',e,p⟩ := ((r _).mp (t i j x y ni ij gx gy)).2
  obtain ⟨eq,rfl⟩ := h.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact p

theorem Clock.prev (cl : Clock s N f) (hN : Omega s N)
    (nu : Num s u) (sc : Succ s u v) (gi : Graph s f v i) :
    ∃ j, Graph s f u j ∧ Four s j i := by
  have um := (hN _).mpr nu
  obtain ⟨j,_,fj⟩ := cl.2.1 _ um
  have g := (fj j).mpr rfl
  exact ⟨j,g,cl.2.2 _ _ _ _ um sc g gi⟩

end ZF.Clock

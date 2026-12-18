import ZF.MatchClosed
import ZF.HomPower
namespace ZF.Factor
open Stage Hom Window Ray
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000
variable {M : Type} (s : Str M)

def MovePair (W C E A H x y u v : M) :=
  ∃ g, Auto s W C E g ∧ Fixes s g H ∧ Acts s A g x u ∧ Acts s A g y v

def Related (X V F x u : M) := s.mem x X ∧ s.mem u V ∧ Graph s F x u

def Compared (X V F : M) (r : M → M → M → M → Prop) (t : M → M → M → M → Prop) :=
  ∀ x y x' y' u v u' v', Related s X V F x u → Related s X V F y v →
    Related s X V F x' u' → Related s X V F y' v' → r u v u' v' → t x y x' y'

def Local (W C E X A V B : M) :=
  ∃ F, (∀ x, s.mem x X → ∃ u, Related s X V F x u) ∧
    (∀ u, s.mem u V → ∃ x, Related s X V F x u) ∧
    (∀ x y u v, Related s X V F x u → Related s X V F y v → (x = y ↔ u = v)) ∧
    (∀ H, Small s W H → ∃ K, Small s W K ∧
      Compared s X V F (MovePair s W C E B K) (MovePair s W C E A H)) ∧
    (∀ K, Small s W K → ∃ H, Small s W H ∧
      ∀ x y x' y' u v u' v', Related s X V F x u → Related s X V F y v →
        Related s X V F x' u' → Related s X V F y' v' →
        MovePair s W C E A H x y x' y' → MovePair s W C E B K u v u' v')

def Good (W C E X A R : M) :=
  (∀ z, s.mem z R → ∃ x y, z = s.pair x y ∧ s.mem x X ∧ s.mem y X) ∧
  (∀ x y, s.mem x X → s.mem y X → (Graph s R x y ↔ Graph s R y x)) ∧
  ∃ H, BinarySupport s W C E X A R H

def At (W C E X A U Z I n : M) :=
  (∀ x, Graph s U n x ↔ s.mem x X) ∧ (∀ R, Graph s Z n R ↔ Good s W C E X A R) ∧
  ∀ R x y, Graph s Z n R → s.mem x X → s.mem y X → (Arena.Edge s I n R x y ↔ Graph s R x y)

def Push (X V F : M) (f : M → M → Prop) (u v : M) :=
  ∃ x y, Related s X V F x u ∧ Related s X V F y v ∧ f x y

def Pull (X V F R x y : M) :=
  ∃ u v, Related s X V F x u ∧ Related s X V F y v ∧ Graph s R u v

variable {s} {W C E X Y A B L T H D F R Q g x y z u v w m n p q N J K : M}

variable {V U Z I : M}

theorem localFits (h : Models s) (a : Action s W C E X A) (b : Action s W C E V B)
    (table : Table s N J K W C)
    (pi : PairsIn s X Y) (ls : Graphs s W C E X A Y L)
    (loc : Local s W C E X A V B) (atV : At s W C E V B U Z I n) :
    Fits s X Y L U Z I n := by
  obtain ⟨F,tx,tu,eq,fw,bw⟩ := loc
  obtain ⟨pts,codes,edges⟩ := atV
  have iff (x u) : Pt s X U n F x u ↔ Related s X V F x u :=
    and_congr Iff.rfl (and_congr (pts _) Iff.rfl)
  refine ⟨F,?_,?_,fun _ _ _ _ m n => eq _ _ _ _ ((iff _ _).mp m) ((iff _ _).mp n),?_,?_⟩
  · intro x hx
    obtain ⟨u,t⟩ := tx x hx
    exact ⟨u,(iff _ _).mpr t⟩
  · intro u hu
    obtain ⟨x,t⟩ := tu u ((pts _).mp hu)
    exact ⟨x,(iff _ _).mpr t⟩
  · intro R hr
    obtain ⟨H,sh,sr⟩ := ((ls _).mp hr).2
    obtain ⟨D,sd,d⟩ := fw H sh
    obtain ⟨P,box⟩ := pairBox h V V
    obtain ⟨r,m⟩ : ∃ r, ∀ z, s.mem z r ↔ s.mem z P ∧
        ∃ u v, z = s.pair u v ∧ Push s X V F (Test s X Y R) u v := by separate_fo h
    have ap {x y u v} (e : Related s X V F x u) (f : Related s X V F y v) :
        Graph s r u v ↔ Test s X Y R x y := by
      refine (m _).trans ⟨?_,fun t => ⟨box _ _ e.2.1 f.2.1,_,_,rfl,_,_,e,f,t⟩⟩
      rintro ⟨_,_,_,l,_,_,p,q,t⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp l
      obtain rfl := (eq _ _ _ _ e p).mpr rfl
      obtain rfl := (eq _ _ _ _ f q).mpr rfl
      exact t
    have code : Graph s Z n r := by
      apply (codes _).mpr
      refine ⟨?_,?_,D,sd,?_⟩
      · intro z hz
        obtain ⟨_,u,v,rfl,x,y,e,f,_⟩ := (m z).mp hz
        exact ⟨u,v,rfl,e.2.1,f.2.1⟩
      · intro u v hu hv
        obtain ⟨x,e⟩ := tu _ hu
        obtain ⟨y,f⟩ := tu _ hv
        rw [ap e f,ap f e]
        exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
          (forall_congr' fun _ => forall_congr' fun _ => iff_congr Iff.rfl or_comm))
      · intro g ag fg u u' v v' hu hv p q
        obtain ⟨x,e⟩ := tu _ hu
        obtain ⟨y,f⟩ := tu _ hv
        obtain ⟨x',e'⟩ := tu _ (b.mem ag hu p)
        obtain ⟨y',f'⟩ := tu _ (b.mem ag hv q)
        obtain ⟨k,ak,fk,i,j⟩ := d _ _ _ _ _ _ _ _ e f e' f' ⟨g,ag,fg,p,q⟩
        exact (ap e f).trans ((sr _ ak fk _ _ _ _ e.1 f.1 i j).trans (ap e' f').symm)
    refine ⟨r,code,?_⟩
    intro x u y v p q
    have e := (iff _ _).mp p
    have f := (iff _ _).mp q
    exact ((edges _ _ _ code e.2.1 f.2.1).trans (ap e f)).symm
  · intro r code
    obtain ⟨_,sy,D,sd,sr⟩ := (codes _).mp code
    obtain ⟨H,sh,d⟩ := bw D sd
    have ap {x y u v} (e : Related s X V F x u) (f : Related s X V F y v) :
        Pull s X V F r x y ↔ Graph s r u v := by
      refine ⟨?_,fun t => ⟨_,_,e,f,t⟩⟩
      rintro ⟨_,_,p,q,t⟩
      obtain rfl := (eq _ _ _ _ e p).mp rfl
      obtain rfl := (eq _ _ _ _ f q).mp rfl
      exact t
    have real : Realizes s X Y L (Pull s X V F r) := by
      refine ls.realize pi ?_ (by separate_fo h) sh ?_ fun _ ag => perm h table a ag
      · intro x y hx hy
        obtain ⟨u,e⟩ := tx _ hx
        obtain ⟨v,f⟩ := tx _ hy
        exact (ap e f).trans ((sy _ _ e.2.1 f.2.1).trans (ap f e).symm)
      · intro g ag fg x x' y y' hx hy p q
        obtain ⟨u,e⟩ := tx _ hx
        obtain ⟨v,f⟩ := tx _ hy
        obtain ⟨u',e'⟩ := tx _ (a.mem ag hx p)
        obtain ⟨v',f'⟩ := tx _ (a.mem ag hy q)
        obtain ⟨k,ak,fk,i,j⟩ := d _ _ _ _ _ _ _ _ e f e' f' ⟨g,ag,fg,p,q⟩
        exact (ap e f).trans ((sr _ ak fk _ _ _ _ e.2.1 f.2.1 i j).trans (ap e' f').symm)
    obtain ⟨R,hr,m⟩ := real
    refine ⟨R,hr,?_⟩
    intro x u y v p q
    have e := (iff _ _).mp p
    have f := (iff _ _).mp q
    exact (m _ _ e.1 f.1).trans ((ap e f).trans (edges _ _ _ code e.2.1 f.2.1).symm)

end ZF.Factor

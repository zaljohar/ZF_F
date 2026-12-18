import ZF.LiftStep
import ZF.LiftGraphs

/-!
# All internal singleton levels from the finite incidence basis

The graphs are obtained by Separation from bounded pair boxes. The
inductive invariant is Level. Applying internal induction to its
separation instance covers even nonstandard number codes.
-/
namespace ZF.Code.Lift
open Stage Inc Shift
variable {M : Type} {s : Str M} {u r Z H b F f k x y a d : M}

def Singletons (s : Str M) (u r f : M) :=
  ∀ x y, s.mem x u → s.mem y u → (Iter.graph s f x y ↔ Single s u r x y)

theorem singletons (h : CodeModels s) (u r : M) : ∃ f, Singletons s u r f := by
  obtain ⟨B,hB⟩ := TreeRec.pairBox h u u
  obtain ⟨f,e⟩ : ∃ f, ∀ z, s.mem z f ↔ s.mem z B ∧
      ∃ x y, s.mem x u ∧ s.mem y u ∧ z = c s x y ∧ Single s u r x y := by code_sep h
  refine ⟨f,?_⟩
  intro x y hx hy
  refine (e _).trans ⟨?_,fun t => ⟨hB _ _ hx hy,x,y,hx,hy,rfl,t⟩⟩
  rintro ⟨_,i,j,_,_,eq,t⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact t

theorem Graphs.raise (g : Graphs s u r Z) (h : CodeModels s) (w : Basis s u r)
    {R : M} (hR : s.mem R Z) :
    ∃ Q, s.mem Q Z ∧ ∀ a d, s.mem a u → s.mem d u → (s.mem (c s a d) Q ↔
      ∃ x y, s.mem x u ∧ s.mem y u ∧ Single s u r x a ∧ Single s u r y d ∧ s.mem (c s x y) R) :=
  g.pack h (liftBinary w ((g _).mp hR).2)

theorem level_zero (h : CodeModels s) (sy : Syntax s (store s b) H)
    (w : Basis s u r) (g : Graphs s u r Z) (e : Singletons s u r f)
    (gen : Iter.Generates s b u f F) : Level s u r Z F (o s) := by
  have zero : ∀ {x y}, s.mem x u → s.mem y u → (pow s F (o s) x y ↔ x = y) :=
    fun hx hy => gen.zero h sy hx hy
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun x hx => ⟨x,hx,(zero hx hx).mpr rfl⟩
  · exact fun _ _ _ hx hy hz a b => ((zero hx hy).mp a).symm.trans ((zero hx hz).mp b)
  · exact fun _ _ _ hx hy hz a b => ((zero hx hz).mp a).trans ((zero hy hz).mp b).symm
  · obtain ⟨R,hR,t⟩ := g.pack h (overlap w)
    refine ⟨R,hR,?_⟩
    intro x y a d hx hy ha hd pa pd
    obtain rfl := (zero hy hd).mp pd
    exact (t _ _ ha hy).trans (overlap_left hx
      ((e _ _ hx ha).mp ((gen.one_eq h sy hx ha).mp pa)))
  · obtain ⟨R,hR,t⟩ := g.pack h (diagonal w)
    exact ⟨R,hR,fun y hy => ⟨fun _ => ⟨y,hy,(zero hy hy).mpr rfl⟩,
      fun _ => (t _ _ hy hy).mpr rfl⟩⟩
  · intro a ha
    refine ⟨a,ha,?_⟩
    intro x y hx hy p
    obtain rfl := (zero hx hy).mp p
    exact Iff.rfl

def Peels (s : Str M) (u r F k : M) :=
  ∀ {x y}, s.mem x u → s.mem y u → (pow s F (su s k) x y ↔
    ∃ a, s.mem a u ∧ pow s F k x a ∧ Single s u r a y)

theorem peels (h : CodeModels s) (sy : Syntax s (store s b) H)
    (e : Singletons s u r f) (gen : Iter.Generates s b u f F)
    (nk : (store s b).num k) : Peels s u r F k := by
  intro x y hx hy
  refine (gen.next h nk (ns sy nk) hx hy).trans ?_
  exact exists_congr fun a => and_congr_right fun ha => and_congr Iff.rfl (e _ _ ha hy)

theorem injection_succ (w : Basis s u r) (n : Peels s u r F k)
    (i : Injection s u F k) : Injection s u F (su s k) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,f⟩ := i.1 _ hx
    obtain ⟨y,hy,q⟩ := single w ha
    exact ⟨y,hy,(n hx hy).mpr ⟨a,ha,f,q⟩⟩
  · intro x y z hx hy hz f g
    obtain ⟨a,ha,pa,sa⟩ := (n hx hy).mp f
    obtain ⟨d,hd,pd,sd⟩ := (n hx hz).mp g
    obtain rfl := i.2.1 _ _ _ hx ha hd pa pd
    exact uniqueSingle w hy hz sa sd
  · intro x y z hx hy hz f g
    obtain ⟨a,ha,pa,sa⟩ := (n hx hz).mp f
    obtain ⟨d,hd,pd,sd⟩ := (n hy hz).mp g
    obtain rfl := singleInj ha sa sd
    exact i.2.2 _ _ _ hx hy ha pa pd

theorem level_succ (h : CodeModels s) (w : Basis s u r) (g : Graphs s u r Z)
    (n : Peels s u r F k) (n' : Peels s u r F (su s k)) (v : Level s u r Z F k) :
    Level s u r Z F (su s k) := by
  obtain ⟨i,⟨R,hR,t⟩,⟨D,hD,d⟩,v⟩ := v
  refine ⟨injection_succ w n i,?_,?_,?_⟩
  · obtain ⟨Q,hQ,e⟩ := g.raise h w hR
    refine ⟨Q,hQ,?_⟩
    intro x y a b hx hy ha hb f g
    obtain ⟨z,hz,pz,sz⟩ := (n' hx ha).mp f
    obtain ⟨j,hj,pj,sj⟩ := (n hy hb).mp g
    refine (e _ _ ha hb).trans (Iff.trans ?_ (t _ _ _ _ hx hy hz hj pz pj))
    refine ⟨?_,fun m => ⟨z,j,hz,hj,sz,sj,m⟩⟩
    rintro ⟨x',y',_,_,sx,sy,m⟩
    obtain rfl := singleInj hz sz sx
    obtain rfl := singleInj hj sj sy
    exact m
  · obtain ⟨Q,hQ,e⟩ := g.raise h w hD
    refine ⟨Q,hQ,?_⟩
    intro b hb
    refine (e _ _ hb hb).trans ⟨?_,?_⟩
    · rintro ⟨x,y,hx,_,sx,sy,m⟩
      obtain rfl := singleInj hx sx sy
      obtain ⟨z,hz,pz⟩ := (d _ hx).mp m
      exact ⟨z,hz,(n hz hb).mpr ⟨x,hx,pz,sx⟩⟩
    · rintro ⟨z,hz,pz⟩
      obtain ⟨x,hx,px,sx⟩ := (n hz hb).mp pz
      exact ⟨x,x,hx,hx,sx,sx,(d _ hx).mpr ⟨z,hz,px⟩⟩
  · intro a ha
    obtain ⟨C,hC,p⟩ := singleton_preimage w (mem_unary ha)
    obtain ⟨B,hB,c⟩ := v C hC
    refine ⟨B,hB,?_⟩
    intro x y hx hy f
    obtain ⟨z,hz,pz,sz⟩ := (n hx hy).mp f
    refine (c _ _ hx hz pz).trans ((p _ hz).trans ⟨?_,fun m => ⟨y,hy,sz,m⟩⟩)
    rintro ⟨j,hj,sj,m⟩
    obtain rfl := uniqueSingle w hy hj sz sj
    exact m

set_option maxHeartbeats 4000000 in
theorem levels (h : CodeModels s) (sy : Syntax s (store s b) H)
    (ni : Shift.NumInd s (store s b)) (w : Basis s u r) :
    ∃ Z F, Graphs s u r Z ∧ Levels s b u r Z F := by
  obtain ⟨Z,g⟩ := graphs h u r
  obtain ⟨f,e⟩ := singletons h u r
  obtain ⟨F,gen⟩ := Iter.iteration h sy u f
  obtain ⟨T,v⟩ : ∃ T, ∀ k, s.mem k T ↔ s.mem k H ∧ Level s u r Z F k := by code_sep h
  have hH := sy.2.2.2.2.1
  have h0 := (v _).mpr ⟨hH _ (nz sy),level_zero h sy w g e gen⟩
  have suc : ∀ i, (store s b).num i → s.mem i T → s.mem (su s i) T := by
    intro i hn hm
    exact (v _).mpr ⟨hH _ (ns sy hn),level_succ h w g (peels h sy e gen hn)
      (peels h sy e gen (ns sy hn)) ((v i).mp hm).2⟩
  exact ⟨Z,F,g,fun k hk => ((v _).mp (ni T h0 suc k hk)).2⟩

end ZF.Code.Lift

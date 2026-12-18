import ZF.ShiftPowers
import ZF.RecursionBase

/-!
# Internal iteration of an arbitrary shift permutation

We separate the intersection of all relations containing each zero-step
and closed under one more step. A second Separation instance shows every
member of the intersection is produced by one of those two clauses.
This gives both directions of the recursion equations without appealing
to the ambient natural numbers. A final Separation constructs the erased
membership relation.
-/
namespace ZF.Code.Iter
open Shift
variable {M : Type} (s : Str M)

def graph (f x y : M) := s.mem (c s x y) f

def edge (E i j x y : M) := s.mem (c s (c s i j) (c s x y)) E

def atStep (F k x y : M) := s.mem (c s k (c s x y)) F

def Permutation (u f : M) : Prop :=
  (∀ x, s.mem x u → ∃ y, s.mem y u ∧ graph s f x y) ∧
  (∀ y, s.mem y u → ∃ x, s.mem x u ∧ graph s f x y) ∧
  (∀ x y z, s.mem x u → s.mem y u → s.mem z u → graph s f x y → graph s f x z → y = z) ∧
  (∀ x y z, s.mem x u → s.mem y u → s.mem z u → graph s f x z → graph s f y z → x = y)

def ShiftLaw (b u E f : M) : Prop :=
  ∀ i j x y a q, (store s b).num i → (store s b).num j →
    s.mem x u → s.mem y u → s.mem a u → s.mem q u →
    graph s f x a → graph s f y q →
    (edge s E (su s i) (su s j) a q ↔ edge s E i j x y)

def Stable (b u f G : M) : Prop :=
  (∀ x, s.mem x u → atStep s G (o s) x x) ∧
  (∀ i x a y, (store s b).num i → s.mem x u → s.mem a u → s.mem y u →
    atStep s G i x a → graph s f a y → atStep s G (su s i) x y)

def Makes (b u f F k x y : M) : Prop :=
  (k = o s ∧ x = y) ∨
  (∃ i a, k = su s i ∧ (store s b).num i ∧ s.mem a u ∧
    atStep s F i x a ∧ graph s f a y)

def Generates (b u f F : M) : Prop :=
  ∀ k x y, (store s b).num k → s.mem x u → s.mem y u →
    (atStep s F k x y ↔ Makes s b u f F k x y)

variable {s} {H b u E f F : M}

theorem triple_box (h : CodeModels s) (hs : Syntax s (store s b) H) (u : M) :
    ∃ A, ∀ k x y, (store s b).num k → s.mem x u → s.mem y u → atStep s A k x y := by
  obtain ⟨B,hB⟩ := TreeRec.pairBox h u u
  obtain ⟨A,hA⟩ := TreeRec.pairBox h H B
  exact ⟨A,fun k x y hk hx hy => hA k _ (hs.2.2.2.2.1 _ hk) (hB x y hx hy)⟩

theorem iteration (h : CodeModels s) (hs : Syntax s (store s b) H) (u f : M) :
    ∃ F, Generates s b u f F := by
  obtain ⟨A,hA⟩ := triple_box h hs u
  obtain ⟨F,hF⟩ : ∃ F, ∀ z, s.mem z F ↔ s.mem z A ∧
      ∀ G, Stable s b u f G → s.mem z G := by code_sep h
  have base : ∀ x, s.mem x u → atStep s F (o s) x x :=
    fun x hx => (hF _).mpr ⟨hA _ _ _ (nz hs) hx hx,fun _ hg => hg.1 _ hx⟩
  have succ : ∀ i x a y, (store s b).num i → s.mem x u → s.mem a u → s.mem y u →
      atStep s F i x a → graph s f a y → atStep s F (su s i) x y := by
    intro i x a y hi hx ha hy hi' hf
    exact (hF _).mpr ⟨hA _ _ _ (ns hs hi) hx hy,fun G hg =>
      hg.2 _ _ _ _ hi hx ha hy (((hF _).mp hi').2 G hg) hf⟩
  obtain ⟨D,hD⟩ : ∃ D, ∀ z, s.mem z D ↔ s.mem z A ∧
      ∃ k x y, z = c s k (c s x y) ∧ Makes s b u f F k x y := by code_sep h
  have Dstep : ∀ k x y, (store s b).num k → s.mem x u → s.mem y u →
      (atStep s D k x y ↔ Makes s b u f F k x y) := by
    intro k x y hk hx hy
    refine (hD _).trans ⟨?_,?_⟩
    · rintro ⟨_,i,v,w,eq,hm⟩
      obtain ⟨rfl,eq'⟩ := h.pair_inj.mp eq
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq'
      exact hm
    · exact fun hm => ⟨hA _ _ _ hk hx hy,k,x,y,rfl,hm⟩
  have buildF : ∀ k x y, s.mem x u → s.mem y u → Makes s b u f F k x y → atStep s F k x y := by
    rintro k x y hx hy (⟨rfl,rfl⟩|⟨i,a,rfl,hi,ha,hp,hf⟩)
    · exact base x hx
    · exact succ _ _ _ _ hi hx ha hy hp hf
  have stableD : Stable s b u f D := by
    refine ⟨fun x hx => (Dstep _ _ _ (nz hs) hx hx).mpr (.inl ⟨rfl,rfl⟩),?_⟩
    intro i x a y hi hx ha hy hp hf
    have hp' := buildF _ _ _ hx ha ((Dstep _ _ _ hi hx ha).mp hp)
    exact (Dstep _ _ _ (ns hs hi) hx hy).mpr (.inr ⟨i,a,rfl,hi,ha,hp',hf⟩)
  refine ⟨F,?_⟩
  intro k x y hk hx hy
  exact ⟨fun hk' => (Dstep _ _ _ hk hx hy).mp (((hF _).mp hk').2 D stableD),
    buildF _ _ _ hx hy⟩

theorem Generates.zero (gen : Generates s b u f F) (h : CodeModels s)
    (hs : Syntax s (store s b) H) {x y : M} (hx : s.mem x u) (hy : s.mem y u) :
    atStep s F (o s) x y ↔ x = y := by
  refine (gen _ _ _ (nz hs) hx hy).trans ⟨?_,fun xy => .inl ⟨rfl,xy⟩⟩
  rintro (⟨_,xy⟩|⟨_,_,hi,_⟩)
  · exact xy
  · exact (h.pair_ne_zero _ _ hi.symm).elim

theorem Generates.next (gen : Generates s b u f F) (h : CodeModels s)
    {k x y : M} (nk : (store s b).num k) (nsk : (store s b).num (su s k))
    (hx : s.mem x u) (hy : s.mem y u) :
    atStep s F (su s k) x y ↔ ∃ a, s.mem a u ∧ atStep s F k x a ∧ graph s f a y := by
  refine (gen _ _ _ nsk hx hy).trans ⟨?_,?_⟩
  · rintro (⟨he,_⟩|⟨i,a,he,_,ha,hp,hf⟩)
    · exact (h.pair_ne_zero _ _ he).elim
    · obtain rfl := (h.pair_inj.mp he).1
      exact ⟨a,ha,hp,hf⟩
  · rintro ⟨a,ha,hp,hf⟩
    exact .inr ⟨k,a,rfl,nk,ha,hp,hf⟩

theorem Generates.one_eq (gen : Generates s b u f F) (h : CodeModels s)
    (hs : Syntax s (store s b) H) {x y : M} (hx : s.mem x u) (hy : s.mem y u) :
    atStep s F (one s) x y ↔ graph s f x y := by
  refine (gen.next h (nz hs) (ns hs (nz hs)) hx hy).trans ⟨?_,?_⟩
  · rintro ⟨a,ha,hp,hf⟩
    obtain rfl := (gen.zero h hs hx ha).mp hp
    exact hf
  · exact fun hf => ⟨x,hx,(gen.zero h hs hx hx).mpr rfl,hf⟩

theorem erased_set (h : CodeModels s) (u E f : M) :
    ∃ r, ∀ x y, s.mem x u → s.mem y u →
      (graph s r x y ↔ ∃ z, s.mem z u ∧ graph s f y z ∧ edge s E (o s) (one s) x z) := by
  obtain ⟨B,hB⟩ := TreeRec.pairBox h u u
  obtain ⟨r,hr⟩ : ∃ r, ∀ w, s.mem w r ↔ s.mem w B ∧
      ∃ x y z, w = c s x y ∧ s.mem z u ∧ graph s f y z ∧ edge s E (o s) (one s) x z := by
    code_sep h
  refine ⟨r,?_⟩
  intro x y hx hy
  refine (hr _).trans ⟨?_,?_⟩
  · rintro ⟨_,i,j,z,eq,hz,hf,he⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨z,hz,hf,he⟩
  · rintro ⟨z,hz,hf,he⟩
    exact ⟨hB _ _ hx hy,x,y,z,rfl,hz,hf,he⟩

theorem build (h : CodeModels s) (hs : Syntax s (store s b) H)
    (hf : Permutation s u f) (he : ShiftLaw s b u E f) :
    ∃ F r, ∀ a t l L T,
      Powers s (store s b) (tables s u r a t l) (read s E F L T) ∧
      Links s (store s b) (tables s u r a t l) (read s E F L T) := by
  obtain ⟨F,gen⟩ := iteration h hs u f
  obtain ⟨r,hr⟩ := erased_set h u E f
  have oneEq := fun {x y} (hx : s.mem x u) (hy : s.mem y u) => gen.one_eq h hs hx hy
  refine ⟨F,r,?_⟩
  intro a t l L T
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,fr⟩ := hf.1 _ hx
    exact ⟨y,hy,(oneEq hx hy).mpr fr⟩
  · intro y hy
    obtain ⟨x,hx,fr⟩ := hf.2.1 _ hy
    exact ⟨x,hx,(oneEq hx hy).mpr fr⟩
  · intro x y z hx hy hz hy' hz'
    exact hf.2.2.1 _ _ _ hx hy hz ((oneEq hx hy).mp hy') ((oneEq hx hz).mp hz')
  · intro x y z hx hy hz hx' hy'
    exact hf.2.2.2 _ _ _ hx hy hz ((oneEq hx hz).mp hx') ((oneEq hy hz).mp hy')
  · exact fun _ _ hx hy => gen.zero h hs hx hy
  · intro k x y hk hx hy
    refine (gen.next h hk (ns hs hk) hx hy).trans ?_
    apply exists_congr
    intro w
    exact and_congr_right fun hw => and_congr_right fun _ => (oneEq hw hy).symm
  · intro i j x y z w hi hj hx hy hz hw hp hq
    exact he _ _ _ _ _ _ hi hj hx hy hz hw ((oneEq hx hz).mp hp) ((oneEq hy hw).mp hq)
  · intro x y z hx hy hz hp
    have hfz := (oneEq hy hz).mp hp
    refine (hr x y hx hy).trans ⟨?_,fun q => ⟨z,hz,hfz,q⟩⟩
    rintro ⟨w,hw,hfw,he'⟩
    obtain rfl := hf.2.2.1 _ _ _ hy hw hz hfw hfz
    exact he'

end ZF.Code.Iter

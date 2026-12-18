import ZF.BoundedTruth

/-!
# Reversing an internal stratification without an external type bound

A chart is itself a coded environment. It is decreasing by one on a
prescribed initial interval and may be arbitrary beyond that interval.
To increase the interval by one, push the successor of the current head.
Only the internal induction rule of the syntax table is used.
-/
namespace ZF.Code.Norm
open Shift
variable {M : Type} (s : Str M) (b : M)

def Upward (X : M) :=
  ∀ i, (store s b).num i → s.mem i X → s.mem (su s i) X

def Le (i j : M) := ∀ X, Upward s b X → s.mem i X → s.mem j X

def Chart (n f : M) :=
  (store s b).env f ∧ ∀ i, (store s b).num i → Le s b i n →
    ∃ k, (store s b).ap f i (su s k) ∧ (store s b).ap f (su s i) k

variable {s b} {H i j n f : M}
local notation "D" => (store s b)

theorem refl (i : M) : Le s b i i := fun _ _ h => h

theorem trans {k} (a : Le s b i j) (e : Le s b j k) : Le s b i k :=
  fun X q x => e X q (a X q x)

theorem nextLe (ni : (D).num i) : Le s b i (su s i) := fun _ q x => q i ni x

theorem advance (z : CodeModels s) (ij : Le s b i j) :
    j = i ∨ Le s b (su s i) j := by
  by_cases e : j = i
  · exact .inl e
  right
  intro X q x
  obtain ⟨Y,y⟩ := z.adjoin X i
  have up : Upward s b Y := by
    intro k nk hk
    apply (y _).mpr
    rcases (y k).mp hk with h|rfl
    · exact .inl (q k nk h)
    · exact .inl x
  exact ((y _).mp (ij Y up ((y _).mpr (.inr rfl)))).resolve_right e

theorem unsucc (z : CodeModels s) (hs : Syntax s D H)
    (ni : (D).num i) (ij : Le s b (su s i) (su s j)) : Le s b i j := by
  intro X q x
  obtain ⟨Y,y⟩ : ∃ Y, ∀ t, s.mem t Y ↔ s.mem t H ∧
    ∃ k, (D).num k ∧ t = su s k ∧ s.mem k X := by code_sep z
  have succ {a} (na : (D).num a) (xa : s.mem a X) : s.mem (su s a) Y :=
    (y _).mpr ⟨hs.2.2.2.2.1 _ (ns hs na),a,na,rfl,xa⟩
  have inv {a} (ya : s.mem (su s a) Y) : s.mem a X := by
    obtain ⟨_,k,_,e,hk⟩ := (y _).mp ya
    obtain rfl := (z.pair_inj.mp e).1
    exact hk
  apply inv
  apply ij Y _ (succ ni x)
  intro k nk hk
  obtain ⟨_,l,nl,rfl,xl⟩ := (y k).mp hk
  exact succ nk (q l nl xl)

theorem below_zero (z : CodeModels s) (hs : Syntax s D H)
    (ni : (D).num i) (le : Le s b i (o s)) : i = o s := by
  by_cases eq : i = o s
  · exact eq
  obtain ⟨X,x⟩ : ∃ X, ∀ a, s.mem a X ↔ s.mem a H ∧ a ≠ o s := by code_sep z
  have up : Upward s b X :=
    fun a na _ => (x _).mpr ⟨hs.2.2.2.2.1 _ (ns hs na),z.pair_ne_zero _ _⟩
  exact (((x _).mp (le X up ((x _).mpr ⟨hs.2.2.2.2.1 _ ni,eq⟩))).2 rfl).elim

theorem linear (z : CodeModels s) (hs : Syntax s D H) (ind : NumInd s D)
    (ni : (D).num i) (nj : (D).num j) : Le s b i j ∨ Le s b j i := by
  obtain ⟨X,x⟩ : ∃ X, ∀ a, s.mem a X ↔ s.mem a H ∧ (Le s b a j ∨ Le s b j a) :=
    by code_sep z
  have b0 : Le s b (o s) j := fun Y q h => ind Y h q j nj
  have x0 := (x _).mpr ⟨hs.2.2.2.2.1 _ (nz hs),.inl b0⟩
  have xs : Upward s b X := by
    intro a na xa
    refine (x _).mpr ⟨hs.2.2.2.2.1 _ (ns hs na),?_⟩
    rcases ((x _).mp xa).2 with e|e
    · rcases advance z e with rfl|sj
      · exact .inr (nextLe na)
      · exact .inl sj
    · exact .inr (trans e (nextLe na))
  exact ((x _).mp (ind X x0 xs i ni)).2

theorem chart_zero (z : CodeModels s) (hs : Syntax s D H) :
    Chart s b (o s) (put s (one s) (o s)) := by
  have h0 := hs.2.2.1.1
  have h1 := ns hs (nz hs)
  refine ⟨hs.2.2.1.2.1 _ _ h1 h0,?_⟩
  intro i ni le
  obtain rfl := below_zero z hs ni le
  have mp := hs.2.2.2.1
  exact ⟨_,mp.2.1 _ _ h1 h0,mp.2.2.1 _ _ _ _ h1 (mp.1 _ (nz hs))⟩

theorem chart_succ (z : CodeModels s) (hs : Syntax s D H)
    (ch : Chart s b n f) : ∃ g, Chart s b (su s n) g := by
  obtain ⟨a,ha⟩ := ap_total hs ch.1 (nz hs)
  have na := ns hs (app hs ha).2.2
  have mp := hs.2.2.2.1
  refine ⟨put s (su s a) f,hs.2.2.1.2.1 _ _ na ch.1,?_⟩
  intro i ni le
  obtain ⟨_,_,_,_,_,_,_,_,casesN,_⟩ := (show Syntax s D H from hs)
  rcases casesN _ ni with rfl|⟨j,nj,rfl⟩
  · exact ⟨a,mp.2.1 _ _ na ch.1,mp.2.2.1 _ _ _ _ na ha⟩
  · obtain ⟨k,x,y⟩ := ch.2 j nj (unsucc z hs nj le)
    exact ⟨k,mp.2.2.1 _ _ _ _ na x,mp.2.2.1 _ _ _ _ na y⟩

theorem charts (z : CodeModels s) (hs : Syntax s D H) (ind : NumInd s D)
    (nn : (D).num n) : ∃ f, Chart s b n f := by
  obtain ⟨X,x⟩ : ∃ X, ∀ i, s.mem i X ↔ s.mem i H ∧ ∃ f, Chart s b i f := by code_sep z
  have x0 := (x _).mpr ⟨hs.2.2.2.2.1 _ (nz hs),_,chart_zero z hs⟩
  have xs : Upward s b X := by
    intro i ni xi
    obtain ⟨f,hf⟩ := ((x i).mp xi).2
    exact (x _).mpr ⟨hs.2.2.2.2.1 _ (ns hs ni),chart_succ z hs hf⟩
  exact ((x _).mp (ind X x0 xs n nn)).2

theorem restrict (ij : Le s b i j) (ch : Chart s b j f) : Chart s b i f :=
  ⟨ch.1,fun _ nl li => ch.2 _ nl (trans li ij)⟩

end ZF.Code.Norm

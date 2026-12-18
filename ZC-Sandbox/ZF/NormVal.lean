import ZF.NormChart
import ZF.LiftBase
import ZF.ShiftTruth

/-!
# Assignment conversion with internal heights

At slot i, the environment m reads a type k. A chart f assigns that type
a height j. The new value is the image of the old value under level j.
The graph of this operation is obtained by internal separation.
-/
namespace ZF.Code.Norm
open Shift Lift
variable {M : Type}

def Converted (s : Str M) (b u a F f m v w : M) :=
  s.mem w a ∧ ∀ i k j x y, (store s b).ap m i k → (store s b).ap f k j →
    s.mem (c s i x) v → s.mem y u → pow s F j x y → s.mem (c s i y) w

variable {s : Str M} {b H u r Z F a t l m v w f i k j : M}
local notation "D" => (store s b)
local notation "J" => (tables s u r a t l)

theorem convert (z : CodeModels s) (hs : Syntax s D H)
    (full : FullAssignments s b u a) (hp : Levels s b u r Z F)
    (hm : (D).env m) (hf : (D).env f) (hv : s.mem v a) :
    ∃ w, Converted s b u a F f m v w := by
  let P := fun i y => ∃ k j x, (D).ap m i k ∧ (D).ap f k j ∧
    s.mem (c s i x) v ∧ pow s F j x y
  have val := (full v).mp hv
  have total : ∀ i, (D).num i → ∃ y, s.mem y u ∧ P i y := by
    intro i ni
    obtain ⟨k,hk⟩ := ap_total hs hm ni
    obtain ⟨j,hj⟩ := ap_total hs hf (app hs hk).2.2
    obtain ⟨x,hx⟩ := val.2.1 i ni
    obtain ⟨y,hy,p⟩ := (hp j (app hs hj).2.2).1.1 x (val.typed z hx).2
    exact ⟨y,hy,k,j,x,hk,hj,hx,p⟩
  have uniq : ∀ i y d, (D).num i → s.mem y u → s.mem d u → P i y → P i d → y = d := by
    rintro i y d ni hy hd ⟨k,j,x,hk,hj,hx,px⟩ ⟨k',j',x',hk',hj',hx',px'⟩
    obtain rfl := ap_unique hs hk hk'
    obtain rfl := ap_unique hs hj hj'
    obtain rfl := val.2.2 i x x' ni hx hx'
    exact (hp j (app hs hj).2.2).1.2.1 _ _ _ (val.typed z hx).2 hy hd px px'
  obtain ⟨w,hw,vals⟩ := full.graph z hs P (by intro C; code_sep z) total uniq
  exact ⟨w,hw,fun i k j x y hk hj hx hy p =>
    (vals i y).mpr ⟨(app hs hk).2.1,hy,k,j,x,hk,hj,hx,p⟩⟩

theorem read_pair (hs : Syntax s D H) (ha : Assignments s D J)
    (hp : Levels s b u r Z F) (hi : (D).ap m i k) (hj : (D).ap f k j)
    (hv : (J).val v) (hw : Converted s b u a F f m v w) :
    ∃ x y, (J).obj x ∧ (J).obj y ∧ (J).get v i x ∧ (J).get w i y ∧ pow s F j x y := by
  have ni := (app hs hi).2.1
  obtain ⟨x,hx⟩ := ha.2.1 _ _ hv ni
  have hxo := ha.2.2.1 _ _ _ hv ni hx
  obtain ⟨y,hyo,p⟩ := (hp _ (app hs hj).2.2).1.1 _ hxo
  exact ⟨x,y,hxo,hyo,hx,hw.2 _ _ _ _ _ hi hj hx hyo p,p⟩

theorem converted_push (hs : Syntax s D H) (ha : Assignments s D J)
    (hp : Levels s b u r Z F) {x y d e : M}
    (hm : (D).env m) (hj : (D).ap f k j) (hw : Converted s b u a F f m v w)
    (hx : (J).obj x) (hy : (J).obj y) (q : pow s F j x y)
    (hd : Push s D J v x d) (he : Push s D J w y e) :
    Converted s b u a F f (put s k m) d e := by
  refine ⟨he.1,?_⟩
  intro i g n p q' hi hn hpi hq hpow
  obtain ⟨_,_,_,mapR,_,_,_,_,casesN,_⟩ := (show Syntax s D H from hs)
  have ni := (app hs hi).2.1
  have nk := (app hs hj).2.1
  rcases casesN _ ni with rfl | ⟨l',nl,rfl⟩
  · have eg := ap_unique hs hi (mapR.2.1 _ _ nk hm)
    have ep := get_unique ha hd.1 ni hpi hd.2.1
    subst g p
    have en := ap_unique hs hn hj
    subst n
    have eq := (hp _ (app hs hj).2.2).1.2.1 _ _ _ hx hq hy hpow q
    exact eq.symm ▸ he.2.1
  · obtain ⟨g',hg⟩ := ap_total hs hm nl
    have eg := ap_unique hs hi (mapR.2.2.1 _ _ _ _ nk hg)
    subst g
    have old := (hd.2.2 l' p nl).mp hpi
    exact (he.2.2 l' q' nl).mpr (hw.2 _ _ _ _ _ hg hn old hq hpow)

theorem converted_upd (hs : Syntax s D H) (ha : Assignments s D J)
    (hp : Levels s b u r Z F) {x y d e : M}
    (hi : (D).ap m i k) (hj : (D).ap f k j)
    (hv : (J).val v) (hw : Converted s b u a F f m v w)
    (hy : (J).obj y) (q : pow s F j x y)
    (hd : Upd D J v i x d) (he : Converted s b u a F f m d e) :
    Upd D J w i y e := by
  refine ⟨he.1,he.2 _ _ _ _ _ hi hj hd.2.1 hy q,?_⟩
  intro l' p nl ne
  obtain ⟨g,hg⟩ := ap_total hs (app hs hi).1 nl
  obtain ⟨n,hn⟩ := ap_total hs (app hs hj).1 (app hs hg).2.2
  obtain ⟨x',y',_,hy',hx',hw',q'⟩ := read_pair hs ha hp hg hn hv hw
  have he' := he.2 _ _ _ _ _ hg hn ((hd.2.2 _ _ nl ne).mpr hx') hy' q'
  exact ⟨fun hb => (get_unique ha he.1 nl he' hb) ▸ hw',
    fun hb => (get_unique ha hw.1 nl hw' hb) ▸ he'⟩

end ZF.Code.Norm

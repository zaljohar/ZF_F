import ZF.ShiftTruth
import ZF.Statements
import ZF.Proof

/-! Erase labels, including all internally stratified formulas. -/
namespace ZF.Code
namespace Shift

variable {M : Type} {s : Str M} {d : Data M} {e : Sem M} {t : Typed M} {H : M}

def goodPred (s : Str M) (v : Nat → M) :=
  ∃ m p, v 0 = c s m p ∧
    Good (store s (v 10)) (tables s (v 1) (v 2) (v 3) (v 4) (v 5))
      (read s (v 6) (v 7) (v 8) (v 9)) m p

def goodForm : Relation 11 goodPred := by reify_fo

/-- Separate the set of pairs (environment, formula) for which there is
    one type annotation working uniformly for all valuations. -/
theorem separate_good (z : CodeModels s) (H b u r a t l E F L T : M) :
    ∃ X, ∀ m p, s.mem (c s m p) X ↔ s.mem (c s m p) H ∧
      Good (store s b) (tables s u r a t l) (read s E F L T) m p := by
  obtain ⟨X,hX⟩ := codeSeparate z goodForm H (slots u r a t l E F L T b)
  refine ⟨X,?_⟩
  intro m p
  rw [hX]
  apply and_congr_right
  intro _
  change (∃ m' p', c s m p = c s m' p' ∧
    Good (store s b) (tables s u r a t l) (read s E F L T) m' p') ↔ _
  exact ⟨by
    rintro ⟨m',p',eq,h⟩
    obtain ⟨rfl,rfl⟩ := z.pair_inj.mp eq
    exact h, fun h => ⟨m,p,rfl,h⟩⟩

theorem good_all (hs : Syntax s d H) (ha : Assignments s d e)
    (ht : Truth s d e) (he : Evaluation s d e t)
    (hp : ∀ k, d.num k → At s e t k) (hi : StratInd s d)
    (sep : ∃ X, ∀ m p, s.mem (c s m p) X ↔ s.mem (c s m p) H ∧ Good d e t m p) :
    ∀ m p, d.strat m p → Good d e t m p := by
  obtain ⟨X,hX⟩ := sep
  obtain ⟨hH,_,_,_,_,hfm,_,henv,_,_,_,_,_,_,_,_,_,sb,seq',sm,si,sx⟩ :=
    (show Syntax s d H from hs)
  have putX : ∀ {m p}, d.strat m p → Good d e t m p → s.mem (c s m p) X := by
    intro m p sp good
    obtain ⟨hm,fp⟩ := type_ok hs sp
    exact (hX m p).mpr ⟨hH.2 _ _ (henv _ hm) (hfm _ fp),good⟩
  have getX : ∀ {m p}, s.mem (c s m p) X → Good d e t m p :=
    fun {m p} hx => ((hX m p).mp hx).2
  intro m p sp
  apply getX
  refine hi X ?_ ?_ ?_ ?_ ?_ m p sp
  · exact fun m hm => putX (sb _ hm) (good_bot ht he hm)
  · exact fun _ _ _ _ qi qj => putX (seq' _ _ _ _ qi qj) (good_eq hs ha ht he hp qi qj)
  · exact fun _ _ _ _ qi qj => putX (sm _ _ _ _ qi qj) (good_mem hs ha ht he hp qi qj)
  · exact fun _ _ _ sp sq xp xq =>
      putX (si _ _ _ sp sq) (good_imp hs ht he sp sq (getX xp) (getX xq))
  · exact fun _ _ _ hm hk sp xp =>
      putX (sx _ _ _ hk sp) (good_ex hs ha ht he hp hm hk sp (getX xp))

/-- Only typed extensionality at 0,1 is used. For comprehension, the
    appropriate typed witness at k+1 is pulled back by the inverse power. -/
theorem erase (hs : Syntax s d H) (ha : Assignments s d e)
    (hl : Links s d e t) (hp : ∀ k, d.num k → At s e t k)
    (htr : Liftable d e t) (htt : TypedTheory s d e t)
    (good : ∀ m p, d.strat m p → Good d e t m p) :
    NFconditions d e := by
  constructor
  · intro x y hx hy hyp
    have h1 := (hp _ (ns hs (nz hs))).1
    obtain ⟨a,haa,qa⟩ := h1.1 _ hx
    obtain ⟨b,hbb,qb⟩ := h1.1 _ hy
    have heq : a = b := htt.1 _ _ haa hbb fun z hz =>
      (hl.2 z x a hz hx haa qa).symm.trans ((hyp z hz).trans (hl.2 z y b hz hy hbb qb))
    subst b
    exact h1.2.2.2 _ _ _ hx hy haa qa qb
  · intro v m p i hv sp ni
    have hm := (type_ok hs sp).1
    obtain ⟨k,ki⟩ := ap_total hs hm ni
    have hk := (app hs ki).2.2
    obtain ⟨q,hq,truth⟩ := good m p sp
    obtain ⟨w,hw⟩ := htr _ _ hm hv
    obtain ⟨b,hb,rep⟩ := htt.2 _ _ _ _ _ _ hw.1 hq ki
    obtain ⟨y,hy,qy⟩ := (hp _ (ns hs hk)).1.2.1 _ hb
    refine ⟨y,hy,?_⟩
    intro x z hx hz
    obtain ⟨a,haa,qx⟩ := (hp _ hk).1.1 _ hx
    obtain ⟨u,hu⟩ := htr _ _ hm hz.1
    have upd := transform_upd hs ha hp ki hv hw haa qx hz hu
    exact (hp _ hk).2 _ _ _ _ hx hy haa hb qx qy |>.symm.trans
      ((rep _ _ haa upd).trans (truth _ _ hz.1 hu))

end Shift

open Shift

theorem eraseInternal {M : Type} {s : Str M} (z : CodeModels s) : Shifted s → InternalModel s := by
  rintro ⟨H,b,u,r,a,t,l,E,F,L,T,hs,ha,ht,hn,hi,hp,hl,htr,he,htt⟩
  have allK := powers_all z hs hn hp hl
  have allP := good_all hs ha ht he allK hi (separate_good z H b u r a t l E F L T)
  exact ⟨H,b,u,r,a,t,l,hs,ha,ht,erase hs ha hl allK htr htt allP⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem shift_closed : shiftSentence.form.Closed := by check_fo_closed

end ZF.Code

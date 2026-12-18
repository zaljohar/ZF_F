import ZF.ShiftPowers

/-! Truth transfer with independently annotated bound variables. -/
namespace ZF.Code.Shift
variable {M : Type} {s : Str M} {d : Data M} {e : Sem M} {t : Typed M} {H : M}

def Good (d : Data M) (e : Sem M) (t : Typed M) (m p : M) : Prop :=
  ∃ q, t.lab m p q ∧ ∀ v w, e.val v → Transform d e t m v w →
    (t.holds m w q ↔ e.sat v p)

theorem get_unique (ha : Assignments s d e) {v i x y : M} (hv : e.val v) (hi : d.num i)
    (hx : e.get v i x) (hy : e.get v i y) : x = y :=
  ha.2.2.2.1 _ _ _ _ hv hi hx hy

theorem match_val (hs : Syntax s d H) (ha : Assignments s d e)
    (hp : ∀ k, d.num k → At s e t k) {m i k v w : M}
    (hi : d.ap m i k) (hv : e.val v) (hw : Transform d e t m v w) :
    ∃ x a, e.obj x ∧ e.obj a ∧ e.get v i x ∧ e.get w i a ∧ t.pow k x a := by
  obtain ⟨_,hn,hk⟩ := app hs hi
  obtain ⟨x,hx⟩ := ha.2.1 _ _ hv hn
  have hxo := ha.2.2.1 _ _ _ hv hn hx
  obtain ⟨a,hao,p⟩ := (hp _ hk).1.1 _ hxo
  exact ⟨x,a,hxo,hao,hx,hw.2 _ _ _ _ hi hx hao p,p⟩

theorem transform_push (hs : Syntax s d H) (ha : Assignments s d e)
    (hp : ∀ k, d.num k → At s e t k) {m v w x y z u k : M}
    (hm : d.env m) (hk : d.num k) (hw : Transform d e t m v w)
    (hx : e.obj x) (hy : e.obj y) (q : t.pow k x y)
    (hz : Push s d e v x z) (hu : Push s d e w y u) :
    Transform d e t (put s k m) z u := by
  refine ⟨hu.1,?_⟩
  intro i a b f hi hb hf hbf
  obtain ⟨_,_,_,mapR,_,_,_,_,casesN,_⟩ := (show Syntax s d H from hs)
  have ni := (app hs hi).2.1
  rcases casesN _ ni with rfl | ⟨j,nj,rfl⟩
  · have he := ap_unique hs hi (mapR.2.1 _ _ hk hm)
    have eb := get_unique ha hz.1 ni hb hz.2.1
    subst a b
    have ef := (hp _ hk).1.2.2.1 _ _ _ hx hf hy hbf q
    exact ef.symm ▸ hu.2.1
  · obtain ⟨ℓ,hj⟩ := ap_total hs hm nj
    have he := ap_unique hs hi (mapR.2.2.1 _ _ _ _ hk hj)
    subst a
    have old := (hz.2.2 j b nj).mp hb
    exact (hu.2.2 j f nj).mpr (hw.2 _ _ _ _ hj old hf hbf)

theorem transform_upd (hs : Syntax s d H) (ha : Assignments s d e)
    (hp : ∀ k, d.num k → At s e t k) {m v w i k x y z u : M}
    (hi : d.ap m i k) (hv : e.val v) (hw : Transform d e t m v w)
    (hy : e.obj y) (q : t.pow k x y)
    (hz : Upd d e v i x z) (hu : Transform d e t m z u) :
    Upd d e w i y u := by
  refine ⟨hu.1,hu.2 _ _ _ _ hi hz.2.1 hy q,?_⟩
  intro j b nj ne
  obtain ⟨ℓ,hj⟩ := ap_total hs (app hs hi).1 nj
  obtain ⟨x',a,_,ha',hx',hw',q'⟩ := match_val hs ha hp hj hv hw
  have hu' := hu.2 _ _ _ _ hj ((hz.2.2 _ _ nj ne).mpr hx') ha' q'
  exact ⟨fun hb => (get_unique ha hu.1 nj hu' hb) ▸ hw',
    fun hb => (get_unique ha hw.1 nj hw' hb) ▸ hu'⟩

theorem good_bot (ht : Truth s d e) (he : Evaluation s d e t)
    {m : M} (hm : d.env m) : Good d e t m (o s) := by
  obtain ⟨hl,hf⟩ := he.1 _ hm
  exact ⟨_,hl,fun v w hv hw =>
    ⟨fun h => (hf _ hw.1 h).elim,fun h => (ht.1 _ hv h).elim⟩⟩

theorem good_eq (hs : Syntax s d H) (ha : Assignments s d e)
    (ht : Truth s d e) (he : Evaluation s d e t)
    (hp : ∀ k, d.num k → At s e t k) {m i j k : M}
    (hi : d.ap m i k) (hj : d.ap m j k) : Good d e t m (eqF s i j) := by
  obtain ⟨hl,hq⟩ := he.2.1 _ _ _ _ hi hj
  refine ⟨_,hl,?_⟩
  intro v w hv hw
  obtain ⟨x,a,hx,haa,hix,hia,qa⟩ := match_val hs ha hp hi hv hw
  obtain ⟨y,b,hy,hbb,hjy,hjb,qb⟩ := match_val hs ha hp hj hv hw
  rw [hq _ _ _ hw.1 hia hjb,
    ht.2.1 _ _ _ _ _ hv (app hs hi).2.1 (app hs hj).2.1 hix hjy]
  have hk := (hp k (app hs hi).2.2).1
  constructor
  · rintro rfl
    exact hk.2.2.2 _ _ _ hx hy haa qa qb
  · rintro rfl
    exact hk.2.2.1 _ _ _ hx haa hbb qa qb

theorem good_mem (hs : Syntax s d H) (ha : Assignments s d e)
    (ht : Truth s d e) (he : Evaluation s d e t)
    (hp : ∀ k, d.num k → At s e t k) {m i j k : M}
    (hi : d.ap m i k) (hj : d.ap m j (su s k)) : Good d e t m (memF s i j) := by
  obtain ⟨hl,hq⟩ := he.2.2.1 _ _ _ _ hi hj
  refine ⟨_,hl,?_⟩
  intro v w hv hw
  obtain ⟨x,a,hx,haa,hix,hia,qa⟩ := match_val hs ha hp hi hv hw
  obtain ⟨y,b,hy,hbb,hjy,hjb,qb⟩ := match_val hs ha hp hj hv hw
  rw [hq _ _ _ hw.1 hia hjb,
    ht.2.2.1 _ _ _ _ _ hv (app hs hi).2.1 (app hs hj).2.1 hix hjy]
  exact (hp k (app hs hi).2.2).2 x y a b hx hy haa hbb qa qb

theorem good_imp (hs : Syntax s d H) (ht : Truth s d e) (he : Evaluation s d e t)
    {m p q : M} (ip : d.strat m p) (iq : d.strat m q)
    (hp : Good d e t m p) (hq : Good d e t m q) : Good d e t m (impF s p q) := by
  obtain ⟨a,la,ha⟩ := hp
  obtain ⟨b,lb,hb⟩ := hq
  obtain ⟨hl,hi⟩ := he.2.2.2.1 _ _ _ _ _ la lb
  refine ⟨_,hl,?_⟩
  intro v w hv hw
  rw [hi _ hw.1,ht.2.2.2.1 _ _ _ hv (type_ok hs ip).2 (type_ok hs iq).2,
    ha _ _ hv hw,hb _ _ hv hw]

theorem good_ex (hs : Syntax s d H) (ha : Assignments s d e)
    (ht : Truth s d e) (he : Evaluation s d e t)
    (hp : ∀ k, d.num k → At s e t k) {m p k : M}
    (hm : d.env m) (hk : d.num k) (ip : d.strat (put s k m) p)
    (ih : Good d e t (put s k m) p) : Good d e t m (exF s p) := by
  obtain ⟨a,la,hq⟩ := ih
  obtain ⟨hl,hx⟩ := he.2.2.2.2 _ _ _ _ hm hk la
  refine ⟨_,hl,?_⟩
  intro v w hv hw
  rw [hx _ hw.1,ht.2.2.2.2.1 _ _ hv (type_ok hs ip).2]
  have hb := (hp _ hk).1
  have push := ha.2.2.2.2.2.1
  constructor
  · rintro ⟨y,u,hy,hu,hty⟩
    obtain ⟨x,hxo,q⟩ := hb.2.1 _ hy
    obtain ⟨z,hz⟩ := push _ _ hv hxo
    have htr := transform_push hs ha hp hm hk hw hxo hy q hz hu
    exact ⟨x,z,hxo,hz,(hq _ _ hz.1 htr).mp hty⟩
  · rintro ⟨x,z,hxo,hz,htx⟩
    obtain ⟨y,hy,q⟩ := hb.1 _ hxo
    obtain ⟨u,hu⟩ := push _ _ hw.1 hy
    have htr := transform_push hs ha hp hm hk hw hxo hy q hz hu
    exact ⟨y,u,hy,hu,(hq _ _ hz.1 htr).mpr htx⟩

end ZF.Code.Shift

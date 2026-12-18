import ZF.SkolemFrame
import ZF.PairExistence

/-!
Restrict the boards to tagged pairs from the hull. The finite strategy
keeps its original index set. All predecessor requests use the predecessor
inside the ambient model, without an external induction on the round count.
-/
namespace ZF.Skolem
open Stage Codes Window Inc
open Play (Pt Rel Answers Valid Strategy)
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
variable {M : Type} (s : Str M)

def Entry (B t : M) :=
  ∃ x y, s.mem x B ∧ s.mem y B ∧
    (t = s.pair s.zero (s.pair x y) ∨ t = s.pair (s.pair s.zero s.zero) (s.pair x y))

def Clip (B b c : M) := ∀ t, s.mem t c ↔ s.mem t b ∧ Entry s B t

def Available (D A b i : M) :=
  Req s D A (fun a => Pt s b i a) ∧ Req s D A (fun a => Pt s b a i) ∧
  Req s D A (fun a => Rel s b i a) ∧ Req s D A (fun a => Rel s b a i)

variable {s} {D E S P W A B N n k l x y i b c d e : M}

theorem clipBox (h : Models s) (B : M) :
    ∃ U, ∀ b, ∃ c, s.mem c U ∧ Clip s B b c := by
  obtain ⟨I,q⟩ := h.pairing s.zero (s.pair s.zero s.zero)
  obtain ⟨J,r⟩ := product h B B
  obtain ⟨L,v⟩ := product h I J
  obtain ⟨U,u⟩ := h.power L
  refine ⟨U,fun b => ?_⟩
  obtain ⟨c,w⟩ : ∃ c, Clip s B b c := by unfold Clip; separate_fo h
  refine ⟨c,(u _).mpr ?_,w⟩
  intro t ht
  obtain ⟨_,x,y,hx,hy,a⟩ := (w _).mp ht
  have p := (r _).mpr ⟨x,y,hx,hy,rfl⟩
  rcases a with a|a
  · exact (v _).mpr ⟨_,_,(q _).mpr (.inl rfl),p,a⟩
  · exact (v _).mpr ⟨_,_,(q _).mpr (.inr rfl),p,a⟩

theorem entryData (h : Models s) {t : M} (a : Entry s B (s.pair t (s.pair x y))) :
    s.mem x B ∧ s.mem y B := by
  obtain ⟨u,v,p,q,r|r⟩ := a <;>
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp (h.pair_inj.mp r).2 <;> exact ⟨p,q⟩

theorem Clip.sub (bc : Clip s B b c) (de : Clip s B d e) (bd : Play.Sub s b d) :
    Play.Sub s c e := by
  intro t ht
  obtain ⟨p,q⟩ := (bc _).mp ht
  exact (de _).mpr ⟨bd _ p,q⟩

theorem Clip.pt (bc : Clip s B b c) (a : s.mem x B) (m : s.mem y B) (p : Pt s b x y) :
    Pt s c x y := (bc _).mpr ⟨p,x,y,a,m,.inl rfl⟩
theorem Clip.rel (bc : Clip s B b c) (a : s.mem x B) (m : s.mem y B) (p : Rel s b x y) :
    Rel s c x y := (bc _).mpr ⟨p,x,y,a,m,.inr rfl⟩

theorem Clip.valid (h : Models s) (p : Hull s D E S P W A B) (bc : Clip s B b c)
    (v : Valid s D E S P b) : Valid s B E S P c := by
  refine ⟨?_,?_,?_⟩
  · intro x y a
    obtain ⟨r,t⟩ := (bc _).mp a
    obtain ⟨u,w⟩ := entryData h t
    obtain ⟨hx,hy⟩ := v.1 x y r
    exact ⟨⟨u,hx.2⟩,w,hy.2⟩
  · exact fun _ _ _ _ a m => v.2.1 _ _ _ _ ((bc _).mp a).1 ((bc _).mp m).1
  · intro R Q x y u w a m e
    obtain ⟨r,t⟩ := (bc _).mp a
    obtain ⟨i,j⟩ := (bc _).mp m
    obtain ⟨k,l⟩ := (bc _).mp e
    obtain ⟨hr,hq⟩ := entryData h t
    obtain ⟨hx,hy⟩ := entryData h j
    obtain ⟨hu,hw⟩ := entryData h l
    exact (p.edge hr hx hu).trans ((v.2.2 _ _ _ _ _ _ r i k).trans (p.edge hq hy hw).symm)

theorem Clip.answers (p : Hull s D E S P W A B) (bc : Clip s B b c) (hi : s.mem i B)
    (v : Valid s D E S P b) (a : Answers s D E S P b i) (f : Available s D A b i) :
    Answers s B E S P c i := by
  refine ⟨?_,?_,?_,?_⟩
  · intro m
    obtain ⟨x,q⟩ := a.1 (p.up m)
    obtain ⟨y,t,w,e⟩ := f.1 ⟨x,(v.1 _ _ q).2.1,q⟩
    exact ⟨y,bc.pt hi ((p.mem _).mpr ⟨t,w⟩) e⟩
  · intro m
    obtain ⟨x,q⟩ := a.2.1 (p.up m)
    obtain ⟨y,t,w,e⟩ := f.2.1 ⟨x,(v.1 _ _ q).1.1,q⟩
    exact ⟨y,bc.pt ((p.mem _).mpr ⟨t,w⟩) hi e⟩
  · obtain ⟨y,t,w,e⟩ := f.2.2.1 a.2.2.1
    have m := (p.mem _).mpr ⟨t,w⟩
    exact ⟨y,m,bc.rel hi m e⟩
  · obtain ⟨y,t,w,e⟩ := f.2.2.2 a.2.2.2
    have m := (p.mem _).mpr ⟨t,w⟩
    exact ⟨y,m,bc.rel m hi e⟩

theorem stripKey (h : Models s) (R : M → M → Prop)
    (q : Req s D A (fun a => ∃ l c, s.pair k b = s.pair l c ∧ R c a)) :
    Req s D A (R b) := by
  rintro ⟨x,t,r⟩
  obtain ⟨y,w,m,l,c,e,a⟩ := q ⟨x,t,k,b,rfl,r⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact ⟨y,w,m,a⟩

theorem available (h : Models s) (p : Hull s D E S P W A B)
    (a : Graph s A k b) (m : s.mem i B) : Available s D A b i := by
  obtain ⟨_,q,r,t,w,_⟩ := (p.dense _ _ _ a (p.inside _ m) (p.inside _ m)).2
  exact ⟨stripKey h (fun c a => Pt s c i a) q,stripKey h (fun c a => Pt s c a i) r,
    stripKey h (fun c a => Rel s c i a) t,stripKey h (fun c a => Rel s c a i) w⟩

theorem extendKey (h : Models s) (p : Hull s D E S P W A B)
    (f : Play.Finite s D E S P n W) (kl : Succ s k l) (a : Graph s A l b)
    (w : Graph s W l b) (m : s.mem i B) :
    ∃ c, Graph s A k c ∧ Graph s W k c ∧ Play.Sub s b c ∧ Answers s D E S P c i := by
  obtain ⟨c,hc,bc,u⟩ := f.2.2 _ _ _ _ kl w (p.sub _ m)
  have q := (p.dense _ _ _ a (p.inside _ m) (p.inside _ m)).2.1
  obtain ⟨_,r,t,k',l',b',c',e,rfl,z,g⟩ := q ⟨_,hc,k,l,b,c,rfl,rfl,kl,bc,u⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  obtain rfl := Code.Coding.succInj h kl z
  exact ⟨_,t,r,g⟩

theorem restrictFinite (h : Models s) (p : Hull s D E S P W A B)
    (f : Play.Finite s D E S P n W) (start : Graph s W n b) (seed : Graph s A n b) :
    ∃ V, Play.Finite s B E S P n V := by
  obtain ⟨U,u⟩ := clipBox h B
  obtain ⟨L,v⟩ := h.adjoin n n
  obtain ⟨R,r⟩ := product h L U
  obtain ⟨V,w⟩ : ∃ V, ∀ t, s.mem t V ↔ s.mem t R ∧
      ∃ k b c, t = s.pair k c ∧ Graph s A k b ∧ Graph s W k b ∧ Clip s B b c := by
    separate_fo h
  have read (k c) (a : Graph s V k c) :
      ∃ b, Graph s A k b ∧ Graph s W k b ∧ Clip s B b c := by
    obtain ⟨_,l,d,e,q,m⟩ := (w _).mp a
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp q
    exact ⟨d,m⟩
  have put (k d) (a : Graph s A k d) (t : Graph s W k d) :
      ∃ c, Graph s V k c ∧ Clip s B d c := by
    have kl := (v _).mpr (f.2.1 _ _ t).1.symm
    obtain ⟨c,hc,dc⟩ := u d
    exact ⟨c,(w _).mpr ⟨(r _).mpr ⟨k,c,kl,hc,rfl⟩,k,d,c,rfl,a,t,dc⟩,dc⟩
  refine ⟨V,?_,?_,?_⟩
  · obtain ⟨c,q,_⟩ := put _ _ seed start
    exact ⟨c,q⟩
  · intro k c a
    obtain ⟨d,_,q,dc⟩ := read _ _ a
    obtain ⟨t,m⟩ := f.2.1 _ _ q
    exact ⟨t,dc.valid h p m⟩
  · intro k l c i kl a hi
    obtain ⟨d,m,q,dc⟩ := read _ _ a
    obtain ⟨e,t,g,de,j⟩ := extendKey h p f kl m q hi
    obtain ⟨z,kz,ez⟩ := put _ _ t g
    exact ⟨z,kz,dc.sub ez de,ez.answers p hi (f.2.1 _ _ g).2 j (available h p t hi)⟩

theorem shrinkFinite (h : Models s) (hn : Omega s N) (sn : s.mem S D) (pn : s.mem P D)
    (weak : Weak s D E S P) (fin : Play.Finite s D E S P n W) :
    ∃ A e V, Sub s A D ∧ Emb s N A e ∧ s.mem S A ∧ s.mem P A ∧ Weak s A E S P ∧
      Play.Finite s A E S P n V := by
  obtain ⟨b,w⟩ := fin.1
  obtain ⟨A,B,e,p,emb,t,a⟩ := getHull h hn D E S P w
  obtain ⟨V,v⟩ := restrictFinite h p fin w t
  exact ⟨B,e,V,p.sub,emb,(p.mem _).mpr ⟨sn,p.start⟩,(p.mem _).mpr ⟨pn,a⟩,p.weak weak,v⟩

theorem restrictStrategy (h : Models s) (p : Hull s D E S P W A B)
    (f : Strategy s D E S P W) (start : s.mem b W) (seed : s.mem b A) :
    ∃ V, Strategy s B E S P V := by
  obtain ⟨U,u⟩ := clipBox h B
  obtain ⟨V,w⟩ : ∃ V, ∀ c, s.mem c V ↔ s.mem c U ∧
      ∃ b, s.mem b A ∧ s.mem b W ∧ Clip s B b c := by separate_fo h
  have put (d) (a : s.mem d A) (t : s.mem d W) : ∃ c, s.mem c V ∧ Clip s B d c := by
    obtain ⟨c,hc,dc⟩ := u d
    exact ⟨c,(w _).mpr ⟨hc,d,a,t,dc⟩,dc⟩
  refine ⟨V,?_,?_,?_⟩
  · obtain ⟨c,q,_⟩ := put _ seed start
    exact ⟨c,q⟩
  · intro c a
    obtain ⟨_,d,_,q,dc⟩ := (w _).mp a
    exact dc.valid h p (f.2.1 _ q)
  · intro c i a hi
    obtain ⟨_,d,m,q,dc⟩ := (w _).mp a
    have iq := p.inside _ hi
    have req := (p.dense _ _ _ m iq iq).2.2.2.2.2.2.1
    obtain ⟨e,g,t,de,j⟩ := req (f.2.2 _ _ q (p.sub _ hi))
    obtain ⟨z,kz,ez⟩ := put _ t g
    have av := (p.dense _ _ _ t iq iq).2.2.2.2.2.2.2
    exact ⟨z,kz,dc.sub ez de,ez.answers p hi (f.2.1 _ g) j av⟩

theorem shrinkStrategy (h : Models s) (hn : Omega s N)
    (weak : Weak s D E S P) (f : Strategy s D E S P W) :
    ∃ A e V, Sub s A D ∧ Emb s N A e ∧ Weak s A E S P ∧ Strategy s A E S P V := by
  obtain ⟨b,w⟩ := f.1
  obtain ⟨A,B,e,p,emb,t,_⟩ := getHull h hn D E S P w
  obtain ⟨V,v⟩ := restrictStrategy h p f w t
  exact ⟨B,e,V,p.sub,emb,p.weak weak,v⟩

end ZF.Skolem

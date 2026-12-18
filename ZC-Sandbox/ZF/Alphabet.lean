import ZF.AlphabetColor
import ZF.AlphabetFinite

/-!
# Packing all diagrams into the next available alphabet

The key has a tag, a colour table, three binary tables, a set of labels
and a ternary table. Each relation is only required to be internally
finite. In particular no upper bound on the support size is fixed.
-/
namespace ZF.Alphabet
open Stage Window Codes Skolem
set_option maxHeartbeats 3000000
variable {M : Type} {s : Str M} {N n f a b I J C : M}

theorem pack (h : Models s) (o : Omega s N) (nn : Num s n)
    (ch : PowerChain s N n f) (ab : s.mem a b) (bn : Up s n b)
    (ia : Graph s f a I) (jb : Graph s f b J)
    (colors : ∀ x, s.mem x C → ∃ i j,
      Located s N n f x i j ∧ (j = s.zero → Up s b i)) :
    ∃ F, Pack s N I C J F := by
  obtain ⟨X,x,pow,ix,j,low⟩ := usefulLevel h o nn ch ab bn ia jb
  obtain ⟨p,pair⟩ := j.2.2
  have sn := sizedSub h j.2.1
  have sc := sizedColors h o j.2.1 pair low colors
  obtain ⟨L,nc⟩ := product h N C
  obtain ⟨B,bb⟩ := product h N N
  obtain ⟨T,tt⟩ := product h N B
  have sl := sizedProd h pair nc sn sc
  have sb := sizedProd h pair bb sn sn
  have st := sizedProd h pair tt sn sb
  obtain ⟨A,tags⟩ := h.power I
  have sa : Sized s J A := sizedSub h fun _ ha =>
    (pow _).mpr fun z hz => ix _ ((tags _).mp ha z hz)
  obtain ⟨L',fl⟩ := finsets h L
  obtain ⟨B',fb⟩ := finsets h B
  obtain ⟨N',fn⟩ := finsets h N
  obtain ⟨T',ft⟩ := finsets h T
  have sl' := sizedFinsets h o x pow pair fl sl
  have sb' := sizedFinsets h o x pow pair fb sb
  have sn' := sizedFinsets h o x pow pair fn sn
  have st' := sizedFinsets h o x pow pair ft st
  obtain ⟨D₁,d₁⟩ := product h N' T'
  obtain ⟨D₂,d₂⟩ := product h B' D₁
  obtain ⟨D₃,d₃⟩ := product h B' D₂
  obtain ⟨D₄,d₄⟩ := product h B' D₃
  obtain ⟨D₅,d₅⟩ := product h L' D₄
  obtain ⟨D₆,d₆⟩ := product h A D₅
  have c₁ := sizedProd h pair d₁ sn' st'
  have c₂ := sizedProd h pair d₂ sb' c₁
  have c₃ := sizedProd h pair d₃ sb' c₂
  have c₄ := sizedProd h pair d₄ sb' c₃
  have c₅ := sizedProd h pair d₅ sl' c₄
  obtain ⟨F,first,inj⟩ := sizedProd h pair d₆ sa c₅
  have bin {g} (v : KFinite s g ∧ ∀ z, s.mem z g → InProduct s N N z) : s.mem g B' :=
    (fb _).mpr ⟨v.1,fun _ e => (bb _).mpr (v.2 _ e)⟩
  have live : ∀ x, Diagrams s N I C x → s.mem x D₆ := by
    rintro x ⟨t,c,g,l,r,q,w,rfl,it,ic,ig,il,ir,iq,iw⟩
    have cw : s.mem w T' := by
      refine (ft _).mpr ⟨iw.1,?_⟩
      intro z hz
      obtain ⟨i,j,k,hi,hj,hk,rfl⟩ := iw.2 _ hz
      exact (tt _).mpr ⟨_,_,hi,(bb _).mpr ⟨_,_,hj,hk,rfl⟩,rfl⟩
    have cc := (fl _).mpr (show FinIn s L c from
      ⟨ic.1,fun _ e => (nc _).mpr (ic.2 _ e)⟩)
    have m₁ := (d₁ _).mpr ⟨_,_,(fn _).mpr iq,cw,rfl⟩
    have m₂ := (d₂ _).mpr ⟨_,_,bin ir,m₁,rfl⟩
    have m₃ := (d₃ _).mpr ⟨_,_,bin il,m₂,rfl⟩
    have m₄ := (d₄ _).mpr ⟨_,_,bin ig,m₃,rfl⟩
    have m₅ := (d₅ _).mpr ⟨_,_,cc,m₄,rfl⟩
    exact (d₆ _).mpr ⟨_,_,(tags _).mpr it,m₅,rfl⟩
  exact ⟨F,fun _ e => first _ (live _ e),fun _ _ _ e t => inj _ _ _ (live _ e) (live _ t)⟩

end ZF.Alphabet

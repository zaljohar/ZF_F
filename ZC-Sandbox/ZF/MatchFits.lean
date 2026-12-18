import ZF.MatchWeak
namespace ZF.Factor
open Stage
variable {M : Type} (s : Str M)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open Compare Arena Window Codes
def Pt (X U n F x a : M) := s.mem x X ∧ Graph s U n a ∧ Graph s F x a

def Agrees (X Y U I n F R r : M) :=
  ∀ x a y b, Pt s X U n F x a → Pt s X U n F y b →
    (Test s X Y R x y ↔ Edge s I n r a b)

def Fits (X Y L U A I n : M) :=
  ∃ F, (∀ x, s.mem x X → ∃ a, Pt s X U n F x a) ∧
    (∀ a, Graph s U n a → ∃ x, Pt s X U n F x a) ∧
    (∀ x y a b, Pt s X U n F x a → Pt s X U n F y b → (x = y ↔ a = b)) ∧
    (∀ R, s.mem R L → ∃ r, Graph s A n r ∧ Agrees s X Y U I n F R r) ∧
    (∀ r, Graph s A n r → ∃ R, s.mem R L ∧ Agrees s X Y U I n F R r)

def Joint (U A I n m : M) :=
  ∃ X Y L T, Closed s X Y L T ∧ Fits s X Y L U A I n ∧ Fits s Y L T U A I m

def Diagrams :=
  ∀ N n, Omega s N → s.mem n N → Ray.WithPalette s N n →
    ∃ U A I, ∀ a b c e, s.mem a b → s.mem b c → s.mem c e → s.mem e n →
      Joint s U A I (key s a b c) (key s b c e)
variable {s} {X Y L T D E i j k l x y p q R Q U A I n : M}


theorem view (h : Models s) (a : Layer s X Y D E i j) (b : Layer s Y L D E j k)
    (xx : s.mem X Y) (zl : s.mem s.zero L) (w : Fits s X Y L U A I n) :
    ∃ F J, View s D E (s.pair j X) U A I n F J := by
  obtain ⟨f,tot,sur,inj,fw,bw⟩ := w
  obtain ⟨V,v⟩ := rangeBox h U
  obtain ⟨B,box⟩ := pairBox h D V
  obtain ⟨F,ff⟩ : ∃ F, ∀ z, s.mem z F ↔ s.mem z B ∧
      ∃ x t, z = s.pair (s.pair i x) t ∧ Pt s X U n f x t := by separate_fo h
  have toP {x t} (hp : Pt s X U n f x t) :
      Point s D E (s.pair j X) U n F (s.pair i x) t :=
    ⟨a.on' xx hp.1,hp.2.1,(ff _).mpr ⟨box _ _ (a.1 _ hp.1) (v _ _ hp.2.1),_,_,rfl,hp⟩⟩
  have ofP {p t} (hp : Point s D E (s.pair j X) U n F p t) :
      ∃ x, p = s.pair i x ∧ Pt s X U n f x t := by
    obtain ⟨_,x,t',eq,pt⟩ := (ff _).mp hp.2.2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨_,rfl,pt⟩
  obtain ⟨C,u⟩ := rangeBox h A
  obtain ⟨B',box'⟩ := pairBox h D C
  obtain ⟨J,jj⟩ : ∃ J, ∀ z, s.mem z J ↔ s.mem z B' ∧
      ∃ P R r, z = s.pair P r ∧ Shows s X Y L D E i P R ∧ Agrees s X Y U I n f R r := by
    separate_fo h
  have toC {P R r} (d : s.mem P D) (sr : Shows s X Y L D E i P R) (ar : Graph s A n r)
      (ag : Agrees s X Y U I n f R r) : Compare.Code s D A n J P r :=
    ⟨d,ar,(jj _).mpr ⟨box' _ _ d (u _ _ ar),_,_,_,rfl,sr,ag⟩⟩
  refine ⟨F,J,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := a.take hp
    obtain ⟨_,pt⟩ := tot x hx
    exact ⟨_,toP pt⟩
  · intro t ht
    obtain ⟨_,pt⟩ := sur t ht
    exact ⟨_,toP pt⟩
  · intro p q t r hp hq
    obtain ⟨x,rfl,pt⟩ := ofP hp
    obtain ⟨y,rfl,qr⟩ := ofP hq
    exact h.pair_inj.trans ((and_iff_right rfl).trans (inj _ _ _ _ pt qr))
  · intro P d
    obtain ⟨R,sr⟩ := a.code b h zl P
    obtain ⟨r,ar,ag⟩ := fw _ sr.1
    exact ⟨_,toC d sr ar ag⟩
  · intro r ar
    obtain ⟨R,hr,ag⟩ := bw r ar
    exact ⟨_,toC (b.2.1 _ hr) (a.shows b h hr) ar ag⟩
  · intro P r p t q u cr hp hq
    obtain ⟨x,rfl,pt⟩ := ofP hp
    obtain ⟨y,rfl,qu⟩ := ofP hq
    obtain ⟨_,_,R,_,eq,sr,ag⟩ := (jj _).mp cr.2.2
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact (sr.2 _ _ pt.1 qu.1).trans (ag _ _ _ _ pt qu)

theorem assemblies (h : Models s) (d : Diagrams s) : Assemblies s := by
  intro N n oN nn pal
  obtain ⟨U,A,I,w⟩ := d N n oN nn pal
  refine ⟨U,A,I,?_⟩
  intro r t u v rt tu uv vn
  obtain ⟨X,Y,L,T,cl,f,g⟩ := w r t u v rt tu uv vn
  obtain ⟨D,E,i,j,k,l,a,b,c⟩ := layers h X Y L T
  obtain ⟨F,J,vl⟩ := view h a b cl.1 cl.2.2.1 f
  obtain ⟨G,K,vr⟩ := view h b c cl.2.1 cl.2.2.2.1 g
  exact ⟨_,_,_,_,a.2.1 _ cl.1,b.2.1 _ cl.2.1,weak h a b c cl,F,J,G,K,vl,vr⟩

def sentence : Sentence Diagrams := by reify_fo
theorem closed : sentence.form.Closed := by check_fo_closed
def Typed := purify sentence.form
theorem pure : PureForm Typed ∧ Typed.Closed := ⟨purify_pure _,purify_closed closed⟩

theorem zc_assemblies : Proves PureZC (.imp Typed Assembly) := by
  apply (pure_iff (.imp sentence.form assemblySentence.form)).mpr
  apply complete
  intro M _ s h v a
  exact (assemblySentence.correct s v).mpr (assemblies h ((sentence.correct s v).mp a))

end ZF.Factor

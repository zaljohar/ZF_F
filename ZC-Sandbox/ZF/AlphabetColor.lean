import ZF.AlphabetSize

/-! All heights above zero use natural labels. For a tip at ray i the
bound i ≤ b places its label directly in the b-th power level. -/
namespace ZF.Alphabet
open Stage Window Codes Skolem
variable {M : Type} (s : Str M)

def Piece (one C i y x : M) :=
  (i = s.zero ∧ C = tip s y x) ∨ (i = one ∧ C = high s y x)

def PaletteIndex (one p J c z : M) :=
  ∃ i y x u, s.mem i J ∧ s.mem y J ∧ s.mem x J ∧ s.mem u J ∧
    Piece s one c i y x ∧ Graph s p (s.pair y x) u ∧ Graph s p (s.pair i u) z

variable {s} {N n b f C p J : M}

theorem sizedColors (h : Models s) (o : Omega s N)
    (nj : Sub s N J) (pair : Pairing s J p)
    (low : ∀ i A, Up s b i → Graph s f i A → Sub s A J)
    (colors : ∀ x, s.mem x C → ∃ i j,
      Located s N n f x i j ∧ (j = s.zero → Up s b i)) : Sized s J C := by
  obtain ⟨one,hz,ho,ne⟩ := oneIn h o nj
  apply sized h (PaletteIndex s one p J) (by intro L; separate_fo h)
  · intro c hc
    obtain ⟨i,j,loc,cut⟩ := colors _ hc
    have hi := nj _ loc.1
    rcases loc.2.2 with ⟨jz,_,A,t,ia,ht,rfl⟩|⟨k,hk,_,rfl⟩
    · have ht' := low _ _ (cut jz) ia _ ht
      obtain ⟨u,hu,v⟩ := pair.1 _ _ hi ht'
      obtain ⟨z,hz',w⟩ := pair.1 _ _ hz hu
      exact ⟨z,hz',_,_,_,_,hz,hi,ht',hu,.inl ⟨rfl,rfl⟩,v,w⟩
    · obtain ⟨u,hu,v⟩ := pair.1 _ _ hi (nj _ hk)
      obtain ⟨z,hz',w⟩ := pair.1 _ _ ho hu
      exact ⟨z,hz',_,_,_,_,ho,hi,nj _ hk,hu,.inr ⟨rfl,rfl⟩,v,w⟩
  · rintro c d z _ _ ⟨i,y,x,u,hi,hy,hx,hu,a,v,w⟩
      ⟨j,y',x',u',hj,hy',hx',hu',a',v',w'⟩
    obtain ⟨rfl,rfl⟩ := pair.2 _ _ _ _ _ hi hu hj hu' w w'
    obtain ⟨rfl,rfl⟩ := pair.2 _ _ _ _ _ hy hx hy' hx' v v'
    rcases a with ⟨e,m⟩|⟨e,m⟩ <;> rcases a' with ⟨g,k⟩|⟨g,k⟩
    · exact m.trans k.symm
    · exact (ne (e.symm.trans g)).elim
    · exact (ne (g.symm.trans e)).elim
    · exact m.trans k.symm

end ZF.Alphabet

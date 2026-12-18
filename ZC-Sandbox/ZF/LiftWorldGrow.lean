import ZF.NormWorld

/-!
# One extension of an encoding

Singleton images and the binary lift from the finite incidence basis
put every value in the singleton sort. No disjointness hypothesis is
required on the original encoding.
-/
namespace ZF.Code.Norm
open Stage Inc Lift
variable {M : Type} {s : Str M} {u r E : M}

theorem Encoding.grow (en : Encoding s u r E) (z : CodeModels s) (w : Inc.Basis s u r) :
    ∃ F, Encoding s u r F ∧ Sorted s u r F ∧
      ∀ x q, s.mem q u → (Maps s u F x q ↔ ∃ d, Maps s u E x d ∧ Single s u r d q) := by
  obtain ⟨F,f⟩ := codeTwo z u u (fun x q => ∃ d, Maps s u E x d ∧ Single s u r d q)
    (by intro B; code_sep z)
  have map : ∀ x q, s.mem q u →
      (Maps s u F x q ↔ ∃ d, Maps s u E x d ∧ Single s u r d q) := by
    intro x q hq
    constructor
    · exact fun m => (f _ _ m.1 hq).mp m.2.2
    · rintro ⟨d,t,v⟩
      exact ⟨t.1,hq,(f _ _ t.1 hq).mpr ⟨d,t,v⟩⟩
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_,map⟩
  · intro x hx
    obtain ⟨d,m⟩ := en.1 _ hx
    obtain ⟨q,hq,v⟩ := single w m.2.1
    exact ⟨q,(map _ _ hq).mpr ⟨d,m,v⟩⟩
  · intro x q y p a b
    obtain ⟨d,m,v⟩ := (map _ _ a.2.1).mp a
    obtain ⟨e,n,g⟩ := (map _ _ b.2.1).mp b
    refine (en.2.1 _ _ _ _ m n).trans ⟨?_,?_⟩
    · rintro rfl
      exact uniqueSingle w a.2.1 b.2.1 v g
    · rintro rfl
      exact singleInj m.2.1 v g
  · refine unary_iff (singleton_image w en.2.2.1) ?_
    intro q hq
    constructor
    · rintro ⟨d,_,v,x,m⟩
      exact ⟨x,(map _ _ hq).mpr ⟨d,m,v⟩⟩
    · rintro ⟨x,m⟩
      obtain ⟨d,t,v⟩ := (map _ _ hq).mp m
      exact ⟨d,t.2.1,v,x,t⟩
  · intro R hR
    obtain ⟨A,hA,e⟩ := en.2.2.2 _ hR
    obtain ⟨Q,hQ,l⟩ := liftBinary w (edge_binary (r:=r) hA)
    refine ⟨Q,hQ,?_⟩
    intro x q y p a b
    obtain ⟨d,m,v⟩ := (map _ _ a.2.1).mp a
    obtain ⟨j,n,g⟩ := (map _ _ b.2.1).mp b
    refine (l _ _ a.2.1 b.2.1).trans (Iff.trans ?_ (e _ _ _ _ m n))
    refine ⟨?_,fun t => ⟨d,j,m.2.1,n.2.1,v,g,t⟩⟩
    rintro ⟨i,k,_,_,si,sk,t⟩
    obtain rfl := singleInj m.2.1 v si
    obtain rfl := singleInj n.2.1 g sk
    exact t
  · intro x q m
    obtain ⟨d,t,v⟩ := (map _ _ m.2.1).mp m
    exact ⟨d,t.2.1,v⟩

end ZF.Code.Norm

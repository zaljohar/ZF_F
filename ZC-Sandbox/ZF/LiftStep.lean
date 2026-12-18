import ZF.LiftDiagonal

/-!
# Raising symmetric relations by one singleton

For distinct singleton endpoints, a two-edge path through a genuine
two-element pair tests membership of that pair in the original relation.
The diagonal is handled separately by a restricted identity.
-/
namespace ZF.Code.Lift
open Stage Inc
variable {M : Type} {s : Str M} {u r a b x y z p q A : M}
variable {P Q : M → Prop} {R T : M → M → Prop}
variable (w : Basis s u r)

include w

theorem restrictedId (hp : Unary s u r P) :
    Binary s u r (fun x y => x = y ∧ P x) := by
  obtain ⟨A,hA,v⟩ := singleton_image w hp
  refine ⟨A,hA,?_⟩
  intro x y hx hy
  constructor
  · rintro ⟨p,hp,m,t⟩
    obtain ⟨z,hz,g,pz⟩ := (v _ hp).mp m
    have d := (g _ hx).mp ((t _ hx).mpr (.inl rfl))
    have e := (g _ hy).mp ((t _ hy).mpr (.inr rfl))
    exact ⟨d.trans e.symm,d.symm ▸ pz⟩
  · rintro ⟨rfl,px⟩
    obtain ⟨p,hp,g⟩ := single w hx
    exact ⟨p,hp,(v _ hp).mpr ⟨x,hx,g,px⟩,pair_single g⟩

theorem incident (hp : Unary s u r P) :
    Binary s u r (fun x y => P x ∨ P y) := by
  refine binary_iff (prod w (restrictedId w hp) (ball w)) ?_
  intro x y hx hy
  constructor
  · rintro ⟨z,_,⟨⟨_,px⟩,_⟩|⟨⟨_,py⟩,_⟩⟩
    · exact .inl px
    · exact .inr py
  · rintro (px|py)
    · exact ⟨x,hx,.inl ⟨⟨rfl,px⟩,trivial⟩⟩
    · exact ⟨y,hy,.inr ⟨⟨rfl,py⟩,trivial⟩⟩

theorem square (hp : Unary s u r P) :
    Binary s u r (fun x y => P x ∧ P y) :=
  binary_iff (bcompl w (incident w (compl w hp))) (fun _ _ _ _ => by simp)

def Genuine (s : Str M) (u r p : M) :=
  ∃ x y, s.mem x u ∧ s.mem y u ∧ Pair s u r x y p

theorem genuine : Unary s u r (Genuine s u r) := by
  refine unary_iff (raw_product w (ball w) (diagonal w)) ?_
  intro p _
  constructor
  · rintro ⟨x,y,z,hx,_,hz,q,_,_⟩
    exact ⟨x,z,hx,hz,q⟩
  · rintro ⟨x,y,hx,hy,q⟩
    exact ⟨x,y,y,hx,hy,hy,q,trivial,rfl⟩

omit w in
theorem genuine_pair (hx : s.mem x u) (hy : s.mem y u) (ne : x ≠ y)
    (t : Genuine s u r p) (xp : Graph s r x p) (yp : Graph s r y p) :
    Pair s u r x y p := by
  obtain ⟨i,j,_,_,q⟩ := t
  rcases (q _ hx).mp xp with xi|xj <;> rcases (q _ hy).mp yp with yi|yj
  · exact (ne (xi.trans yi.symm)).elim
  · exact xi.symm ▸ yj.symm ▸ q
  · subst i j
    exact fun _ ht => (q _ ht).trans or_comm
  · exact (ne (xj.trans yj.symm)).elim

def Proper (s : Str M) (u r A p : M) :=
  Genuine s u r p ∧ Graph s r p A ∧ ¬ IsSingle s u r p

def Near (s : Str M) (u r A a b : M) :=
  Overlap s u r a b ∧ (Proper s u r A a ∨ Proper s u r A b)

theorem near (hA : s.mem A u) : Binary s u r (Near s u r A) :=
  bmeet w (overlap w) (incident w (meet w (genuine w)
    (meet w (mem_unary hA) (compl w (singles w)))))

def Path (s : Str M) (u r A a b : M) :=
  ∃ p, s.mem p u ∧ Near s u r A a p ∧ Near s u r A b p

theorem path (hA : s.mem A u) : Binary s u r (Path s u r A) := by
  have k := near w hA
  refine binary_iff (prod w k k) ?_
  intro a b ha hb
  constructor
  · rintro ⟨p,hp,⟨t,v⟩|⟨t,v⟩⟩
    · exact ⟨p,hp,t,symm k hp hb v⟩
    · exact ⟨p,hp,symm k hp ha v,t⟩
  · rintro ⟨p,hp,t,v⟩
    exact ⟨p,hp,.inl ⟨t,symm k hb hp v⟩⟩

theorem path_iff (hx : s.mem x u) (hy : s.mem y u)
    (ha : s.mem a u) (hb : s.mem b u) (g : Single s u r x a) (f : Single s u r y b)
    (ne : a ≠ b) : Path s u r A a b ↔ Edge s u r A x y := by
  have nxy : x ≠ y := fun e => ne (uniqueSingle w ha hb (e ▸ g) f)
  constructor
  · rintro ⟨p,hp,⟨t,oa|op⟩,v,_⟩
    · exact (oa.2.2 ⟨x,hx,g⟩).elim
    · exact ⟨p,hp,op.2.1,genuine_pair hx hy nxy op.1
        ((overlap_left hx g).mp t) ((overlap_left hy f).mp v)⟩
  · rintro ⟨p,hp,m,q⟩
    have xp := (q _ hx).mpr (.inl rfl)
    have yp := (q _ hy).mpr (.inr rfl)
    have op : Proper s u r A p := by
      refine ⟨⟨x,y,hx,hy,q⟩,m,?_⟩
      rintro ⟨z,_,sz⟩
      exact nxy (((sz _ hx).mp xp).trans ((sz _ hy).mp yp).symm)
    exact ⟨p,hp,⟨(overlap_left hx g).mpr xp,.inr op⟩,(overlap_left hy f).mpr yp,.inr op⟩

theorem liftBinary (v : Binary s u r T) :
    Binary s u r (fun a b => ∃ x y, s.mem x u ∧ s.mem y u ∧
      Single s u r x a ∧ Single s u r y b ∧ T x y) := by
  obtain ⟨A,hA,e⟩ := v
  refine binary_iff (bmeet w (square w (singles w))
    (bjoin w (restrictedId w (mem_unary hA)) (bmeet w (bcompl w (diagonal w)) (path w hA)))) ?_
  intro a b ha hb
  constructor
  · rintro ⟨⟨⟨x,hx,g⟩,⟨y,hy,f⟩⟩,d⟩
    refine ⟨x,y,hx,hy,g,f,(e _ _ hx hy).mp ?_⟩
    rcases d with ⟨rfl,m⟩|⟨ne,t⟩
    · obtain rfl := singleInj hx g f
      exact (edge_at w ha (pair_single g) A).mpr m
    · exact (path_iff w hx hy ha hb g f ne).mp t
  · rintro ⟨x,y,hx,hy,g,f,t⟩
    refine ⟨⟨⟨x,hx,g⟩,⟨y,hy,f⟩⟩,?_⟩
    have z := (e _ _ hx hy).mpr t
    by_cases ne : a = b
    · subst b
      obtain rfl := singleInj hx g f
      exact .inl ⟨rfl,(edge_at w ha (pair_single g) A).mp z⟩
    · exact .inr ⟨ne,(path_iff w hx hy ha hb g f ne).mpr z⟩

end ZF.Code.Lift

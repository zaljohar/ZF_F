import ZF.LiftBase

/-!
# Singleton operations from the finite incidence basis

This part uses only the five internal basis operations and extensionality.
The relevant symmetric relation algebra has a symmetrized product. In
particular composition need not be associative. We obtain the diagonal by
testing overlap against disjointness. This allows us to select singleton
objects without mentioning the comparison link.
-/
namespace ZF.Code.Lift
open Stage Inc
variable {M : Type} (s : Str M) (u r : M)

def Unary (P : M → Prop) :=
  ∃ A, s.mem A u ∧ ∀ x, s.mem x u → (Graph s r x A ↔ P x)
def Binary (R : M → M → Prop) :=
  ∃ A, s.mem A u ∧ ∀ x y, s.mem x u → s.mem y u → (Edge s u r A x y ↔ R x y)
def Single (x a : M) := ∀ t, s.mem t u → (Graph s r t a ↔ t = x)
def IsSingle (a : M) := ∃ x, s.mem x u ∧ Single s u r x a

variable {s u r} {P Q : M → Prop} {R T : M → M → Prop}
variable {a b x y z p q : M} (w : Basis s u r)

theorem unary_iff (hP : Unary s u r P)
    (e : ∀ x, s.mem x u → (P x ↔ Q x)) : Unary s u r Q := by
  obtain ⟨A,hA,a⟩ := hP
  exact ⟨A,hA,fun _ hx => (a _ hx).trans (e _ hx)⟩

theorem mem_unary (ha : s.mem a u) : Unary s u r (fun x => Graph s r x a) :=
  ⟨a,ha,fun _ _ => Iff.rfl⟩

theorem binary_iff (hR : Binary s u r R)
    (e : ∀ x y, s.mem x u → s.mem y u → (R x y ↔ T x y)) : Binary s u r T := by
  obtain ⟨A,hA,a⟩ := hR
  exact ⟨A,hA,fun _ _ hx hy => (a _ _ hx hy).trans (e _ _ hx hy)⟩

theorem edge_binary (ha : s.mem a u) : Binary s u r (Edge s u r a) :=
  ⟨a,ha,fun _ _ _ _ => Iff.rfl⟩

theorem edge_flip (e : Edge s u r a x y) : Edge s u r a y x := by
  obtain ⟨p,hp,pa,pair⟩ := e
  exact ⟨p,hp,pa,fun t ht => (pair t ht).trans or_comm⟩

theorem symm (hR : Binary s u r R) (hx : s.mem x u) (hy : s.mem y u) (z : R x y) : R y x := by
  obtain ⟨A,_,a⟩ := hR
  exact (a _ _ hy hx).mp (edge_flip ((a _ _ hx hy).mpr z))

include w
theorem ext {a b} (ha : s.mem a u) (hb : s.mem b u)
    (e : ∀ x, s.mem x u → (Graph s r x a ↔ Graph s r x b)) : a = b :=
  w.2.2.1 _ _ ha hb e

theorem nand (hP : Unary s u r P) (hQ : Unary s u r Q) :
    Unary s u r (fun x => ¬ P x ∨ ¬ Q x) := by
  obtain ⟨A,hA,a⟩ := hP
  obtain ⟨B,hB,b⟩ := hQ
  obtain ⟨d,hd,k⟩ := w.2.2.2.1 _ _ hA hB
  exact ⟨d,hd,fun x hx => (k x hx).trans
    (or_congr (not_congr (a _ hx)) (not_congr (b _ hx)))⟩

theorem compl (hP : Unary s u r P) : Unary s u r (fun x => ¬ P x) :=
  unary_iff (nand w hP hP) (fun _ _ => by simp)

theorem meet (hP : Unary s u r P) (hQ : Unary s u r Q) : Unary s u r (fun x => P x ∧ Q x) :=
  unary_iff (compl w (nand w hP hQ)) (fun x _ => by simp)

theorem join (hP : Unary s u r P) (hQ : Unary s u r Q) : Unary s u r (fun x => P x ∨ Q x) :=
  unary_iff (nand w (compl w hP) (compl w hQ)) (fun x _ => by simp)

theorem single (hx : s.mem x u) : ∃ p, s.mem p u ∧ Single s u r x p :=
  w.2.2.2.2.1 _ hx

theorem uniqueSingle (hp : s.mem p u) (hq : s.mem q u)
    (f : Single s u r x p) (g : Single s u r x q) : p = q :=
  ext w hp hq fun _ ht => (f _ ht).trans (g _ ht).symm

omit w in
theorem singleInj (hx : s.mem x u) (f : Single s u r x p) (g : Single s u r y p) : x = y :=
  (g _ hx).mp ((f _ hx).mpr rfl)

theorem pair (hx : s.mem x u) (hy : s.mem y u) :
    ∃ p, s.mem p u ∧ Pair s u r x y p :=
  join w (P:=fun t => t=x) (Q:=fun t => t=y) (single w hx) (single w hy)

theorem uniquePair (hp : s.mem p u) (hq : s.mem q u)
    (f : Pair s u r x y p) (g : Pair s u r x y q) : p = q :=
  ext w hp hq fun _ ht => (f _ ht).trans (g _ ht).symm

omit w in
theorem pair_coords {a b} (hx : s.mem x u) (hy : s.mem y u)
    (ha : s.mem a u) (hb : s.mem b u)
    (f : Pair s u r x y p) (g : Pair s u r a b p) : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have xab := (g _ hx).mp ((f _ hx).mpr (.inl rfl))
  have yab := (g _ hy).mp ((f _ hy).mpr (.inr rfl))
  have axy := (f _ ha).mp ((g _ ha).mpr (.inl rfl))
  have bxy := (f _ hb).mp ((g _ hb).mpr (.inr rfl))
  rcases xab with rfl|rfl <;> rcases yab with rfl|rfl <;> simp_all

theorem edge_at (hp : s.mem p u) (f : Pair s u r x y p) (a : M) :
    Edge s u r a x y ↔ Graph s r p a := by
  refine ⟨?_,fun e => ⟨p,hp,e,f⟩⟩
  rintro ⟨q,hq,e,g⟩
  exact uniquePair w hq hp g f ▸ e

theorem bcompl (hR : Binary s u r R) : Binary s u r (fun x y => ¬ R x y) := by
  obtain ⟨A,hA,a⟩ := hR
  obtain ⟨d,hd,k⟩ := compl w (mem_unary (r:=r) hA)
  refine ⟨d,hd,?_⟩
  intro x y hx hy
  obtain ⟨p,hp,f⟩ := pair w hx hy
  rw [edge_at w hp f,k _ hp]
  dsimp only
  rw [← edge_at w hp f,a _ _ hx hy]

theorem bmeet (hR : Binary s u r R) (hT : Binary s u r T) :
    Binary s u r (fun x y => R x y ∧ T x y) := by
  obtain ⟨A,hA,a⟩ := hR
  obtain ⟨B,hB,b⟩ := hT
  obtain ⟨d,hd,k⟩ := meet w (mem_unary hA) (mem_unary hB)
  refine ⟨d,hd,?_⟩
  intro x y hx hy
  obtain ⟨p,hp,f⟩ := pair w hx hy
  rw [edge_at w hp f,k _ hp]
  dsimp only
  rw [← edge_at w hp f,← edge_at w hp f,a _ _ hx hy,b _ _ hx hy]

theorem bjoin (hR : Binary s u r R) (hT : Binary s u r T) :
    Binary s u r (fun x y => R x y ∨ T x y) := by
  obtain ⟨A,hA,a⟩ := hR
  obtain ⟨B,hB,b⟩ := hT
  obtain ⟨d,hd,k⟩ := join w (mem_unary hA) (mem_unary hB)
  refine ⟨d,hd,?_⟩
  intro x y hx hy
  obtain ⟨p,hp,f⟩ := pair w hx hy
  rw [edge_at w hp f,k _ hp]
  dsimp only
  rw [← edge_at w hp f,← edge_at w hp f,a _ _ hx hy,b _ _ hx hy]

theorem ball : Binary s u r (fun _ _ => True) := by
  obtain ⟨x,hx⟩ := w.2.1
  have e := edge_binary (r:=r) hx
  exact binary_iff (bjoin w e (bcompl w e)) (fun _ _ _ _ => iff_true_intro (Classical.em _))

theorem overlap : Binary s u r (Overlap s u r) := by
  obtain ⟨d,hd,t⟩ := w.2.2.2.2.2.2.2
  refine ⟨d,hd,?_⟩
  intro x y hx hy
  obtain ⟨p,hp,f⟩ := pair w hx hy
  rw [edge_at w hp f,t _ hp]
  refine ⟨?_,fun z => ⟨x,y,hx,hy,f,z⟩⟩
  rintro ⟨a,b,ha,hb,g,z⟩
  rcases pair_coords hx hy ha hb f g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z
  · obtain ⟨v,hv,l,r'⟩ := z
    exact ⟨v,hv,r',l⟩

theorem prod (hR : Binary s u r R) (hT : Binary s u r T) :
    Binary s u r (fun x z => ∃ y, s.mem y u ∧ ((R x y ∧ T y z) ∨ (R z y ∧ T y x))) := by
  obtain ⟨A,hA,a⟩ := hR
  obtain ⟨B,hB,b⟩ := hT
  obtain ⟨d,hd,k⟩ := w.2.2.2.2.2.2.1 _ _ hA hB
  refine ⟨d,hd,?_⟩
  intro x z hx hz
  obtain ⟨p,hp,f⟩ := pair w hx hz
  rw [edge_at w hp f,k _ hp]
  constructor
  · rintro ⟨i,j,l,hi,hj,hl,g,q,t⟩
    rcases pair_coords hx hz hi hl f g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨j,hj,.inl ⟨(a _ _ hx hj).mp q,(b _ _ hj hz).mp t⟩⟩
    · exact ⟨j,hj,.inr ⟨(a _ _ hz hj).mp q,(b _ _ hj hx).mp t⟩⟩
  · rintro ⟨j,hj,⟨q,t⟩|⟨q,t⟩⟩
    · exact ⟨x,j,z,hx,hj,hz,f,(a _ _ hx hj).mpr q,(b _ _ hj hz).mpr t⟩
    · exact ⟨z,j,x,hz,hj,hx,fun i hi => (f _ hi).trans or_comm,
        (a _ _ hz hj).mpr q,(b _ _ hj hx).mpr t⟩

end ZF.Code.Lift


import SmallNF.Carrier
import SmallNF.Basic

/-!
A finite number of sorts, tagged inside a single domain. Only the upper
points represent subsets of the lower points. No ambient ZF axioms are
imposed on this structure.
-/
namespace ZFF.Small
variable {a : Nat} {h : Nat → Nat}

def incid : D a h → D a h → Prop
  | .atom _, .s => True
  | .upper _, .p => True
  | .atom x, .upper y => y.val x
  | .atom x, .loPair u v => x = u ∨ x = v
  | .upper x, .hiPair u v => x = u ∨ x = v
  | .loPair x y, .loRel R => R.val x y
  | .hiPair x y, .hiRel R => R.val x y
  | _, _ => False

def base (a : Nat) (h : Nat → Nat) : Base (D a h) := ⟨incid⟩

theorem lower {z : D a h} (hz : (base a h).mem z .s) : ∃ x, z = .atom x := by
  cases z <;> simp_all [base,incid]

theorem higher {z : D a h} (hz : (base a h).mem z .p) : ∃ x, z = .upper x := by
  cases z <;> simp_all [base,incid]

private theorem swap {X : Type} {x y u v : X}
    (l : x = u ∨ x = v) (r : y = u ∨ y = v)
    (i : u = x ∨ u = y) (j : v = x ∨ v = y) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases l with e|e <;> rcases r with g|g
  · cases j with
    | inl h => exact .inr ⟨h.symm,g⟩
    | inr h => exact .inl ⟨e,h.symm⟩
  · exact .inl ⟨e,g⟩
  · exact .inr ⟨e,g⟩
  · cases i with
    | inl h => exact .inl ⟨h.symm,g⟩
    | inr h => exact .inr ⟨e,h.symm⟩

theorem loRead (R : (Ray.frame a h).Graph) (x y : Ray.X a h) :
    Edge (base a h) (.loRel R) (.atom x) (.atom y) ↔ R.val x y := by
  constructor
  · rintro ⟨z,hz,hp⟩
    cases z <;> try exact False.elim hz
    rename_i u v
    have i : u = x ∨ u = y := by
      simpa using (hp (.atom u)).mp (Or.inl rfl)
    have j : v = x ∨ v = y := by
      simpa using (hp (.atom v)).mp (Or.inr rfl)
    rcases swap (x:=x) (y:=y) ((hp (.atom x)).mpr (.inl rfl))
        ((hp (.atom y)).mpr (.inr rfl)) i j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz
    · exact (R.property.1 _ _).mp hz
  · intro r
    refine ⟨.loPair x y,r,?_⟩
    intro z
    cases z <;> simp [base,incid]

theorem hiRead (R : (Ray.nextFrame a h).Graph) (x y : (Ray.action a h).Supported) :
    Edge (base a h) (.hiRel R) (.upper x) (.upper y) ↔ R.val x y := by
  constructor
  · rintro ⟨z,hz,hp⟩
    cases z <;> try exact False.elim hz
    rename_i u v
    have i : u = x ∨ u = y := by
      simpa using (hp (.upper u)).mp (Or.inl rfl)
    have j : v = x ∨ v = y := by
      simpa using (hp (.upper v)).mp (Or.inr rfl)
    rcases swap (x:=x) (y:=y) ((hp (.upper x)).mpr (.inl rfl))
        ((hp (.upper y)).mpr (.inr rfl)) i j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hz
    · exact (R.property.1 _ _).mp hz
  · intro r
    refine ⟨.hiPair x y,r,?_⟩
    intro z
    cases z <;> simp [base,incid]

end ZFF.Small

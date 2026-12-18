import ZF.ProofRules

/-! Every derivation mentions only finitely many actual theory instances.
This follows directly by collecting leaves, independently of completeness. -/
namespace ZF
namespace Henkin

variable {T U : Form → Prop} {p : Form} {Γ : List Lit} {C : Clause}

theorem Rule.mono (r : Rule T p C) (h : ∀ q, T q → U q) : Rule U p C := by
  cases r with
  | premise q v hq => exact .premise q v (h q hq)
  | refl x => exact .refl x
  | symm x y => exact .symm x y
  | trans x y z => exact .trans x y z
  | pair x y u v => exact .pair x y u v
  | mem x y u v => exact .mem x y u v
  | bot v => exact .bot v
  | eqL x y v => exact .eqL x y v
  | eqR x y v => exact .eqR x y v
  | memL x y v => exact .memL x y v
  | memR x y v => exact .memR x y v
  | impL q r v => exact .impL q r v
  | impR1 q r v => exact .impR1 q r v
  | impR2 q r v => exact .impR2 q r v
  | exL i q v => exact .exL i q v
  | exR i q v x => exact .exR i q v x
  | deny => exact .deny

theorem Closed.mono (d : Closed T p Γ) (h : ∀ q, T q → U q) : Closed U p Γ := by
  induction d with
  | leaf r hf => exact .leaf (r.mono h) hf
  | fork a _ _ ih jh => exact .fork a ih jh

theorem Rule.finite_support (r : Rule T p C) :
    ∃ A : List Form, (∀ q ∈ A, T q) ∧ Rule (fun q => q ∈ A) p C := by
  cases r with
  | premise q v hq =>
    exact ⟨[q], by simpa using hq,.premise q v List.mem_cons_self⟩
  | _ => exact ⟨[],by simp,by constructor⟩

theorem Closed.finite_support (d : Closed T p Γ) :
    ∃ A : List Form, (∀ q ∈ A, T q) ∧ Closed (fun q => q ∈ A) p Γ := by
  induction d with
  | leaf r hf =>
    obtain ⟨A,hA,hR⟩ := r.finite_support
    exact ⟨A,hA,.leaf hR hf⟩
  | fork a _ _ ih jh =>
    obtain ⟨A,hA,dA⟩ := ih
    obtain ⟨B,hB,dB⟩ := jh
    exact ⟨A ++ B, fun q h => (List.mem_append.mp h).elim (hA q) (hB q),
      .fork a (dA.mono fun _ h => List.mem_append.mpr (.inl h))
        (dB.mono fun _ h => List.mem_append.mpr (.inr h))⟩

end Henkin

theorem Proves.mono {T U : Form → Prop} {p : Form} (d : Proves T p)
    (h : ∀ q, T q → U q) : Proves U p :=
  Henkin.Closed.mono d h

theorem Proves.finite_support {T : Form → Prop} {p : Form} (d : Proves T p) :
    ∃ A : List Form, (∀ q ∈ A, T q) ∧ Proves (fun q => q ∈ A) p :=
  Henkin.Closed.finite_support d

end ZF

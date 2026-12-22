module

public import TopComb.GroupTheory.NilpotentProduct
public import TopComb.GroupTheory.NilpotentSplit

/-!
# Integral realization of Borel–Smith functions on finite nilpotent groups

Tom Dieck, *Transformation Groups*, III(5.4) and (5.14)(i). Induct on the
group order, splitting off an odd Sylow subgroup. The real and complex
statements are proved simultaneously because each nonconstant coefficient
in the expansion on that factor requires complex realization on the complement.
A 2-group, including the trivial group, supplies the base case.
-/

@[expose] public section

namespace TopComb.BorelSmith

open TauCeti
open scoped Classical

theorem realizesTables_nilpotent (G : Type*) [Group G] [Fintype G] [Group.IsNilpotent G] :
    RealizesTables G := by
  generalize he : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases h : IsPGroup 2 G
    · exact realizesTables_pgroup h
    obtain ⟨p, hp, A, B, ho, ha, hb, hc, hlt, ⟨e⟩⟩ := split_odd_sylow h
    exact realizesTables_equiv e (realizesTables_prod ha ho hc
      (ih _ (hlt.trans_eq he) B rfl))

variable {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]

/-- **Theorem III(5.4)**. The dimension group of a finite nilpotent group
is exactly the group of Borel–Smith functions. -/
theorem functions_eq_dimensions : functions G = dimensions ℝ G :=
  le_antisymm (fun f hf => (realizesTables_nilpotent G f hf).1) dimensions_le_functions

/-- **Theorem III(5.14)(i)**. A table is the real dimension table of a virtual
complex representation exactly when it is Borel–Smith and even-valued. -/
theorem virtual_complex_iff (f : Subgroup G → ℤ) :
    (∃ x : repRing ℂ G, (2 : ℤ) • dim ℂ G x = f) ↔
      IsBorelSmith f ∧ ∀ H, 2 ∣ f H := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨complex_virtual_realification x, fun H => ⟨dim ℂ G x H, rfl⟩⟩
  rintro ⟨hf, he⟩
  obtain ⟨_, ⟨x, rfl⟩, h⟩ := (realizesTables_nilpotent G f hf).2 he
  exact ⟨x, h⟩

end TopComb.BorelSmith

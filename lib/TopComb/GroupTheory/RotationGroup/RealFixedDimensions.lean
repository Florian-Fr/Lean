module

public import TopComb.GroupTheory.RotationGroup.StandardSubgroups
public import TopComb.GCW.Lefschetz.RepresentationUnits
public import Mathlib.LinearAlgebra.Trace

/-!
# A relation between the dimensions of the fixed spaces of finite rotation groups

For a finite-dimensional real or complex representation of `SO(3)` let `d(H)` be the dimension of
the space of the vectors which are fixed by `H`. A finite group with three orbits of poles and
stabilizers of the orders `a`, `b`, `c` satisfies `d(ℤ/a) + d(ℤ/b) + d(ℤ/c) = 2 d(H) + d(1)`. The
orders are `2, 3, 5` for the icosahedral group, `2, 3, 4` for the octahedral group and `2, 2, n` for
`D_n`; this implies `d(I) + d(D₄) = d(O) + d(D₅)`.

* `HasPoleType.fixedDim_cyclic_add`: the relation for a group with three orbits of poles;
* `fixedDim_icosahedral_add`: the relation between `I`, `D₄`, `O` and `D₅`;
* `finrank_repFixedSpace_icosahedral_add`: the same relation for real representations.
-/

@[expose] public section

noncomputable section

open MulAction Module TensorProduct
open scoped Pointwise

namespace TopComb.RotationGroup

/-! ### Types of poles -/

section Types

variable {H : Subgroup SO3} [Finite H]

/-- A finite rotation group which fixes a unit vector is conjugate to a standard cyclic group. -/
lemma Pole.exists_conj_cyclic {v : Pole H} (hv : stabilizer H v = ⊤) :
    ∃ g : SO3, MulAut.conj g • H = cyclicRotations (Nat.card H) := by
  obtain ⟨g, hg⟩ := exists_conj_poleGroup v
  have h1 : poleGroup v = H := by
    rw [poleGroup, hv, ← MonoidHom.range_eq_map, H.range_subtype]
  rw [h1, hv, Subgroup.card_top] at hg
  exact ⟨g, hg⟩

/-- A finite rotation group with stabilizers of the orders `2, 2, k` is conjugate to `D_k`. -/
lemma HasPoleType.exists_conj_dihedral {k : ℕ} (hk : 2 ≤ k) (hN : Nat.card H = 2 * k)
    (h : HasPoleType H 2 2 k) : ∃ g : SO3, MulAut.conj g • H = dihedralRotations k := by
  obtain ⟨v, hv⟩ := h.exists_pole 2
  obtain ⟨g, hg, -⟩ := v.exists_conj
  rw [hv] at hg
  obtain ⟨g', hg'⟩ := exists_conj_eq_dihedralRotations hk hg (by rw [card_conj_smul, hN])
  exact ⟨g' * g, by rw [← conj_smul_conj_smul, hg']⟩

/-- The orders of the stabilizers of the poles for a group in which not all squares commute. -/
lemma poleType_of_not_squaresCommute (hH : ¬ SquaresCommute H) :
    (Nat.card H = 12 ∧ HasPoleType H 2 3 3) ∨ (Nat.card H = 24 ∧ HasPoleType H 2 3 4) ∨
      (Nat.card H = 60 ∧ HasPoleType H 2 3 5) := by
  have h0 : H ≠ ⊥ := by
    rintro rfl
    exact hH fun a b => (Subsingleton.elim _ _ : (_ : (⊥ : Subgroup SO3)) = _)
  rcases poleType_cases h0 with ⟨v, hv⟩ | ⟨k, hk, hN, h⟩ | h
  · obtain ⟨g, hg⟩ := Pole.exists_conj_cyclic hv
    exact absurd ((squaresCommute_conj_iff (g := g)).mp
      (hg ▸ squaresCommute_cyclicRotations _)) hH
  · obtain ⟨g, hg⟩ := h.exists_conj_dihedral hk hN
    exact absurd ((squaresCommute_conj_iff (g := g)).mp
      (hg ▸ squaresCommute_dihedralRotations _)) hH
  · exact h

end Types

/-- The icosahedral group has stabilizers of the orders `2, 3, 5`. -/
theorem hasPoleType_icosahedral : HasPoleType icosahedralRotations 2 3 5 := by
  rcases poleType_of_not_squaresCommute not_squaresCommute_icosahedral with h | h | h
  · exact absurd (h.1.symm.trans card_icosahedralRotations) (by norm_num)
  · exact absurd (h.1.symm.trans card_icosahedralRotations) (by norm_num)
  · exact h.2

/-- The octahedral group has stabilizers of the orders `2, 3, 4`. -/
theorem hasPoleType_octahedral : HasPoleType octahedralRotations 2 3 4 := by
  rcases poleType_of_not_squaresCommute not_squaresCommute_octahedral with h | h | h
  · exact absurd (h.1.symm.trans card_octahedralRotations) (by norm_num)
  · exact h.2
  · exact absurd (h.1.symm.trans card_octahedralRotations) (by norm_num)

/-- The groups `D₄` and `D₅` have stabilizers of the orders `2, 2, n`. -/
lemma hasPoleType_dihedral {n : ℕ} (hn : n = 4 ∨ n = 5) :
    HasPoleType (dihedralRotations n) 2 2 n := by
  have hc := card_dihedralRotations (by lia : 0 < n)
  have := finite_dihedralRotations (by lia : 0 < n)
  have h0 : dihedralRotations n ≠ ⊥ := fun h => by
    rw [h, Subgroup.card_bot] at hc
    lia
  rcases poleType_cases h0 with ⟨v, hv⟩ | ⟨k, hk, hN, h⟩ | h | h | h
  · obtain ⟨g, hg⟩ := Pole.exists_conj_cyclic hv
    refine absurd ((Subgroup.equivSMul (MulAut.conj g) _).isCyclic.mpr ?_)
      (not_isCyclic_dihedralRotations (by lia : 2 ≤ n))
    rw [hg]
    exact isCyclic_cyclicRotations _
  · obtain rfl : k = n := by lia
    exact h
  all_goals
    have := h.1
    lia

/-! ### Complex representations -/

section Complex

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ SO3 W)

/-- For a finite rotation group with three orbits of poles and stabilizers of the orders `a, b, c`
the dimensions of the fixed spaces satisfy `d(ℤ/a) + d(ℤ/b) + d(ℤ/c) = 2 d(H) + dim W`. -/
theorem HasPoleType.fixedDim_cyclic_add {H : Subgroup SO3} [Finite H] {a b c : ℕ}
    (h : HasPoleType H a b c) :
    fixedDim ρ (cyclicRotations a) + fixedDim ρ (cyclicRotations b) +
      fixedDim ρ (cyclicRotations c) = 2 * fixedDim ρ H + finrank ℂ W := by
  have := Fintype.ofFinite (PoleOrbit H)
  obtain ⟨e, he⟩ := h
  have h1 (o : PoleOrbit H) : fixedDim ρ (poleGroup o.out) =
      fixedDim ρ (cyclicRotations (poleOrder o)) := by
    obtain ⟨g, hg⟩ := exists_conj_poleGroup o.out
    have hf : Finite (poleGroup o.out) := Finite.of_equiv _
      ((stabilizer H o.out).equivMapOfInjective _ H.subtype_injective).toEquiv
    rw [← fixedDim_conj ρ g, hg]
    rfl
  have h2 := sum_fixedDim_poleGroup ρ (H := H)
  rw [Finset.sum_congr rfl fun o _ => h1 o, ← e.sum_comp, Fin.sum_univ_three, he, he, he,
    ← Fintype.card_congr e, Fintype.card_fin] at h2
  simp only [Matrix.cons_val] at h2
  lia

/-- **A relation between the fixed spaces of finite rotation groups**:
`d(I) + d(D₄) = d(O) + d(D₅)` for every representation of `SO(3)`. -/
theorem fixedDim_icosahedral_add :
    fixedDim ρ icosahedralRotations + fixedDim ρ (dihedralRotations 4) =
      fixedDim ρ octahedralRotations + fixedDim ρ (dihedralRotations 5) := by
  have := finite_dihedralRotations (m := 4) (by norm_num)
  have := finite_dihedralRotations (m := 5) (by norm_num)
  have h1 := hasPoleType_icosahedral.fixedDim_cyclic_add ρ
  have h2 := hasPoleType_octahedral.fixedDim_cyclic_add ρ
  have h3 := (hasPoleType_dihedral (Or.inl rfl)).fixedDim_cyclic_add ρ
  have h4 := (hasPoleType_dihedral (Or.inr rfl)).fixedDim_cyclic_add ρ
  lia

end Complex

/-! ### Real representations -/

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (ρ : Representation ℝ SO3 V)

/-- The complexification `ℂ ⊗ V` of a real representation. -/
def complexification : Representation ℂ SO3 (ℂ ⊗[ℝ] V) :=
  (Module.End.baseChangeHom ℝ ℂ V).toMonoidHom.comp ρ

/-- The fixed spaces of a real representation and of its complexification have the same dimension,
for finite groups of rotations. -/
theorem fixedDim_complexification (K : Subgroup SO3) [Finite K] :
    fixedDim (complexification ρ) K = finrank ℝ (repFixedSpace ρ K) := by
  have := Fintype.ofFinite K
  have h0 : (Nat.card K : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have := invertibleOfNonzero h0
  have h1 := Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp K.subtype)
  have h2 := card_mul_fixedDim (complexification ρ) K
  have h3 (A : SO3) : (complexification ρ).character A = (ρ.character A : ℂ) :=
    LinearMap.trace_baseChange (ρ A) ℂ
  have h4 : ∑ A : K, ρ.character A.1 = Nat.card K * (finrank ℝ (repFixedSpace ρ K) : ℝ) := by
    rw [repFixedSpace, ← h1, mul_inv_cancel_left₀ h0]
    rfl
  rw [Finset.sum_congr rfl fun A _ => h3 A.1, ← Complex.ofReal_sum, h4] at h2
  push_cast at h2
  exact_mod_cast mul_left_cancel₀ (by exact_mod_cast h0) h2

/-- **The relation `d(I) + d(D₄) = d(O) + d(D₅)`** for the fixed spaces of a real representation of
`SO(3)`. -/
theorem finrank_repFixedSpace_icosahedral_add :
    finrank ℝ (repFixedSpace ρ icosahedralRotations) +
        finrank ℝ (repFixedSpace ρ (dihedralRotations 4)) =
      finrank ℝ (repFixedSpace ρ octahedralRotations) +
        finrank ℝ (repFixedSpace ρ (dihedralRotations 5)) := by
  have := finite_dihedralRotations (m := 4) (by norm_num)
  have := finite_dihedralRotations (m := 5) (by norm_num)
  simp only [← fixedDim_complexification]
  exact fixedDim_icosahedral_add (complexification ρ)

end Real

end TopComb.RotationGroup

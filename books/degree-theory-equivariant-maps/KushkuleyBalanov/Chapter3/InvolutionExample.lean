module

public import KushkuleyBalanov.Chapter3.EqualTypes
public import KushkuleyBalanov.Chapter3.DegreeFormula
public import TopComb.Index.ProjectiveCollapse.Map

/-!
# Chapter 3, an example for the condition on the dimensions in Theorem 3.1

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorem 3.1 and Corollary 3.2(a) (p. 48), Lemma 3.8 (pp. 62–63). In `theorem_3_1`,
`theorem_3_1_of_normal`, `corollary_3_2` and `lemma_3_8` it is assumed that `dim M^K ≤ dim S^K` for
the isotropy groups `K` of the points of `M`. This example shows that the formula and the congruence
do not hold without this condition.

The group `G = {1, -1}` acts on the complex projective plane `M` by
`u [z₀ : z₁ : z₂] = [z₀ : u z₁ : u z₂]` and on `V = ℝ ⊕ ℂ²` by `u (a, w) = (a, u w)`. Let `S = S⁴`
be the unit sphere of `V`. The equivariant map `M → S` which collapses the line `z₀ = 0` to a point
has degree `±1`, and there is a constant equivariant map, of degree `0`. The fixed set `M^G` is the
union of the line `z₀ = 0` and of the point `[1 : 0 : 0]`, and `S^G` consists of two points. So the
dimension of `M^G` is larger than the one of `S^G`, and `O_*(M, S)` consists of the type of the
trivial group.

* `InvolutionExample.isLocallyLinear`, `InvolutionExample.stabilizer_eq`: the action on `M`;
* `InvolutionExample.dim_target_lt_dim_source`: the dimensions of the fixed sets of `G`;
* `InvolutionExample.equalDimensionTypes_eq`: the set `O_*(M, S)`;
* `InvolutionExample.nonempty_row`, `InvolutionExample.nonempty_normalMap`: the data of p. 46 for
  the trivial group;
* `InvolutionExample.example_3_1`: the difference of the degrees of two equivariant maps is odd, and
  the formula of Theorem 3.1 and the congruence of Corollary 3.2(a) do not hold for them.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TopComb TopComb.OrbitDegree TopComb.ProjectiveCollapse

namespace KushkuleyBalanov.InvolutionExample

/-- The complex projective plane, with the involution `[z₀ : z₁ : z₂] ↦ [z₀ : -z₁ : -z₂]`. -/
abbrev M : Type := ProjectiveCollapse.Source

/-- The unit sphere `S⁴` of `ℝ ⊕ ℂ²`, with the involution `(a, w) ↦ (a, -w)`. -/
abbrev S : Type := ProjectiveCollapse.Target

instance : ContinuousConstSMul ℤˣ S :=
  ⟨fun u => ((rep u).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-! ### The conditions of Theorem 3.1 -/

theorem isLocallyLinear : IsLocallyLinear ℤˣ M := isLocallyLinear_source

/-- The isotropy groups are the trivial group and the whole group. -/
theorem stabilizer_eq (x : M) : stabilizer ℤˣ x = ⊥ ∨ stabilizer ℤˣ x = ⊤ :=
  ProjectiveCollapse.stabilizer_eq x

/-- There are a manifold structure and orientations for which the degree is defined. -/
theorem nonempty_row : Nonempty (FixedRow rep M (⊥ : Subgroup ℤˣ)) := nonempty_fixedRow

/-- The fixed set of `G` in `M` has larger dimension than the one in `S`. -/
theorem dim_target_lt_dim_source :
    coveringDim (fixedSubMulAction (⊤ : Subgroup ℤˣ) S) <
      coveringDim (fixedSubMulAction (⊤ : Subgroup ℤˣ) M) := by
  rw [coveringDim_fixed_target]
  exact lt_of_lt_of_le (by norm_num) two_le_coveringDim_fixed

/-- **The set `O_*(M, S)`** consists of the type of the trivial group. -/
theorem equalDimensionTypes_eq :
    equalDimensionTypes M S (⊥ : Subgroup ℤˣ) = {OrbitType.mk ⊥} := by
  refine Subset.antisymm (fun L hL => ?_) (singleton_subset_iff.2 ?_)
  · rw [← OrbitType.mk_out L, mem_equalDimensionTypes_iff] at hL
    obtain ⟨-, ⟨x, hx⟩, hd⟩ := hL
    rw [mem_singleton_iff, ← OrbitType.mk_out L, ← hx]
    rcases stabilizer_eq x with h | h
    · rw [h]
    · rw [← hx, h] at hd
      exact (dim_target_lt_dim_source.ne' hd).elim
  · exact (mem_equalDimensionTypes_iff M S).2 ⟨le_rfl, ⟨freePoint, stabilizer_freePoint⟩,
      coveringDim_source.trans coveringDim_target.symm⟩

theorem out_eq {L : OrbitType ℤˣ} (hL : L ∈ equalDimensionTypes M S (⊥ : Subgroup ℤˣ)) :
    L.out = ⊥ := by
  rw [equalDimensionTypes_eq, mem_singleton_iff] at hL
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 ((OrbitType.mk_out L).trans hL)
  exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).1 hg

/-- The fixed sets of the groups in `O_*(M, S)` are connected. -/
theorem isPreconnected_fixed {L : OrbitType ℤˣ}
    (hL : L ∈ equalDimensionTypes M S (⊥ : Subgroup ℤˣ)) :
    IsPreconnected (fixedSubMulAction L.out M : Set M) := by
  have h : (fixedSubMulAction L.out M : Set M) = univ := eq_univ_of_forall fun x u hu => by
    rw [out_eq hL] at hu
    rw [Subgroup.mem_bot.1 hu, one_smul]
  rw [h]
  exact isPreconnected_univ

/-- There are normal maps for the groups in `O_*(M, S)`. -/
theorem nonempty_normalMap {L : OrbitType ℤˣ}
    (hL : L ∈ equalDimensionTypes M S (⊥ : Subgroup ℤˣ)) : Nonempty (NormalMap rep M L.out) := by
  rw [out_eq hL]
  obtain ⟨T, _, _, _, τ, ⟨D⟩⟩ := exists_normalModel
  exact ⟨{ a := freePoint, T := T, tube := τ, model := D }⟩

/-- The contributions of the types in `O_*(M, S)` to the degree on `M` are even. -/
theorem two_dvd_fixedCosetSum {L : OrbitType ℤˣ}
    (hL : L ∈ equalDimensionTypes M S (⊥ : Subgroup ℤˣ)) (X : NormalMap rep M L.out)
    (r : FixedRow rep M (⊥ : Subgroup ℤˣ)) : (2 : ℤ) ∣ fixedCosetSum X r :=
  two_dvd_orbitCoeff (out_eq hL) r X.model

/-! ### The degrees -/

theorem coe_smul (u : ℤˣ) (x : S) : ((u • x : S) : Rep) = rep u x := rfl

/-- **Example for Theorem 3.1 and Corollary 3.2(a).** The group `G = {1, -1}`, a `2`-group, acts
locally linearly on the closed connected orientable manifold `M = ℂP²`, and orthogonally on the
sphere `S = S⁴`, and it preserves the orientations. The set `O_*(M, S)` consists of the type of the
trivial group, the fixed set `M` of this group is connected, and it has a normal map. So the
conditions of p. 46 hold, and `(G)` does not belong to `O_*(M, S)`.

There are equivariant maps `Φ` and `Ψ` from `M` to `S` for which the difference of the degrees is
odd. So the degrees are not congruent modulo `2`, as in Corollary 3.2(a), and there are no integers
`b(K)` for which the difference of the degrees is given by the formula of Theorem 3.1, neither in
the form of `theorem_3_1` nor in the printed form of `theorem_3_1_of_normal`.

The condition `dim M^K ≤ dim S^K` for the isotropy groups does not hold here for `K = G`. -/
theorem example_3_1 (r : FixedRow rep M (⊥ : Subgroup ℤˣ)) :
    (IsPGroup 2 ℤˣ ∧ IsLocallyLinear ℤˣ M ∧ r.NormalizerConcordant ∧
      equalDimensionTypes M S (⊥ : Subgroup ℤˣ) = {OrbitType.mk ⊥} ∧
      OrbitType.mk ⊤ ∉ equalDimensionTypes M S (⊥ : Subgroup ℤˣ) ∧
      ∀ L ∈ equalDimensionTypes M S (⊥ : Subgroup ℤˣ),
        IsPreconnected (fixedSubMulAction L.out M : Set M) ∧ Nonempty (NormalMap rep M L.out)) ∧
    ∃ (Φ Ψ : C(M, S)) (hΦ : ∀ (u : ℤˣ) x, Φ (u • x) = u • Φ x)
      (hΨ : ∀ (u : ℤˣ) x, Ψ (u • x) = u • Ψ x),
      Odd (r.deg Φ (isEquiv_of_smul coe_smul hΦ) - r.deg Ψ (isEquiv_of_smul coe_smul hΨ)) ∧
      ¬ r.deg Φ (isEquiv_of_smul coe_smul hΦ) ≡ r.deg Ψ (isEquiv_of_smul coe_smul hΨ) [ZMOD 2] ∧
      ∀ [Fintype (equalDimensionTypes M S (⊥ : Subgroup ℤˣ))] [DecidableLE (OrbitType ℤˣ)]
        (X : ∀ L : equalDimensionTypes M S (⊥ : Subgroup ℤˣ), NormalMap rep M L.1.out)
        (b : equalDimensionTypes M S (⊥ : Subgroup ℤˣ) → ℤ),
        r.deg Φ (isEquiv_of_smul coe_smul hΦ) - r.deg Ψ (isEquiv_of_smul coe_smul hΨ) ≠
            ∑ L with OrbitType.mk ⊥ ≤ L.1, b L * fixedCosetSum (X L) r ∧
          r.deg Φ (isEquiv_of_smul coe_smul hΦ) - r.deg Ψ (isEquiv_of_smul coe_smul hΨ) ≠
            ∑ L with OrbitType.mk ⊥ ≤ L.1,
              alpha (X L) r * b L * Nat.card (normalizerCosets ⊥ L.1.out) := by
  have hr := normalizerConcordant r
  refine ⟨⟨isPGroup_units, isLocallyLinear, hr, equalDimensionTypes_eq, fun h => ?_,
    fun L hL => ⟨isPreconnected_fixed hL, nonempty_normalMap hL⟩⟩,
    collapse, .const M pole, collapse_smul, fun u _ => (smul_pole u).symm, ?_⟩
  · exact dim_target_lt_dim_source.ne' ((mem_equalDimensionTypes_iff M S).1 h).2.2
  have h1 : Odd (r.deg collapse (isEquiv_of_smul coe_smul collapse_smul) -
      r.deg (.const M pole) (isEquiv_of_smul coe_smul fun u _ => (smul_pole u).symm)) := by
    rw [FixedRow.deg_const, sub_zero]
    rcases deg_collapse r with h | h
    · exact h ▸ odd_one
    · exact h ▸ odd_one.neg
  have h2 := Int.not_even_iff_odd.2 h1
  refine ⟨h1, fun h => h2 (even_iff_two_dvd.2 h.symm.dvd), fun X b => ⟨fun h => h2 ?_,
    fun h => h2 ?_⟩⟩
  · rw [h, even_iff_two_dvd]
    exact Finset.dvd_sum fun L _ => (two_dvd_fixedCosetSum L.2 (X L) r).mul_left _
  · rw [h, even_iff_two_dvd]
    refine Finset.dvd_sum fun L _ => ?_
    have h3 := two_dvd_fixedCosetSum L.2 (X L) r
    rw [fixedCosetSum_eq_of_range (X L) r hr (range_normalizerCosetMap_of_normal bot_le)] at h3
    rw [mul_right_comm]
    exact h3.mul_right _

end KushkuleyBalanov.InvolutionExample

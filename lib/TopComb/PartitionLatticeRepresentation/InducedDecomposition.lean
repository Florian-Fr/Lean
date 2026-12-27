module

public import TopComb.ElementaryAbelianIndex.InducedCriterion
public import TopComb.PartitionLatticeRepresentation.BlockCohomology

/-!
# The cohomology of configuration spaces as a sum of induced representations

Let `V` be a real vector space of dimension `d ≥ 2`, let `ι` be a finite set with `n` elements, and
let `R` be a commutative ring. This module combines the decomposition of
`H^{(d-1)(n-j)}(F(V, ι); R)` into the summands of the partitions of `ι` with `j` blocks and the
description of each summand as a representation of the stabilizer of the partition. The permutation
group of `ι` permutes the summands, so the cohomology is a direct sum of induced representations,
one for each orbit of partitions with `j` blocks.

## Main definitions and results

* `characterTwist`: the product of a representation with a character with values in `{1, -1}`.
* `blockCharacter`: the character `sign(γ)^d sign(γ')` of the stabilizer of a partition, where `γ`
  is the permutation of the blocks and `γ'` is the permutation of the blocks with an even number of
  elements.
* `exists_sum_ind_equiv`: the cohomology as the product of the character `sign^d` and the sum of the
  representations induced from the stabilizers.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
-/

@[expose] public section

noncomputable section

open Representation MulAction TopComb.ConfigurationCohomology TauCeti TopComb.MomentAngleRing
open scoped TensorProduct

namespace TopComb.PartitionRep

/-! ### Representations and characters -/

section General

variable {k : Type*} [CommRing k] {G : Type} [Group G] {M : Type*} [AddCommGroup M] [Module k M]

/-- The product of a representation with a character with values in `{1, -1}`. -/
def characterTwist (χ : G →* ℤˣ) (ρ : Representation k G M) : Representation k G M where
  toFun g := χ g • ρ g
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' g h := by rw [map_mul, map_mul, smul_mul_smul_comm]

theorem characterTwist_apply (χ : G →* ℤˣ) (ρ : Representation k G M) (g : G) (m : M) :
    characterTwist χ ρ g m = χ g • ρ g m := rfl

/-- The projections of an internal direct sum of submodules that are permuted by the group. -/
theorem exists_permutedProjections {ρ : Representation k G M} {I : Type} [Fintype I]
    [DecidableEq I] [MulAction G I] {N : I → Submodule k M} (h : DirectSum.IsInternal N)
    (hN : ∀ g i, (N i).map (ρ g) ≤ N (g • i)) :
    ∃ P : PermutedProjections ρ I, ∀ i, (P.proj i).range = N i := by
  let e : DirectSum I (fun i => N i) ≃ₗ[k] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) h
  let pr (i : I) : M →ₗ[k] M :=
    (N i).subtype ∘ₗ DirectSum.component k I (fun i => N i) i ∘ₗ e.symm.toLinearMap
  have hmem (i : I) (m : M) : pr i m ∈ N i := Subtype.prop _
  have hsame (i j : I) (m : M) (hm : m ∈ N j) : pr i m = if i = j then m else 0 := by
    have h : e.symm m = DirectSum.lof k I (fun i => N i) j ⟨m, hm⟩ :=
      e.symm_apply_eq.2 (DirectSum.coeLinearMap_lof N j ⟨m, hm⟩).symm
    change ((DirectSum.component k I (fun i => N i) i (e.symm m) : N i) : M) = _
    rw [h]
    split_ifs with hij
    · subst hij
      rw [DirectSum.component.lof_self]
    · exact congrArg Subtype.val (DirectSum.of_eq_of_ne (β := fun i => N i) j i ⟨m, hm⟩ hij)
  have hsum (m : M) : ∑ i, pr i m = m := by
    refine Eq.trans ?_ ((congrArg e (DirectSum.sum_univ_of (e.symm m))).trans
      (e.apply_symm_apply m))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (DirectSum.coeLinearMap_lof N i _).symm
  refine ⟨⟨pr, hsum, fun i m => ?_, fun i j m hij => ?_, fun g i m => ?_⟩, fun i => le_antisymm ?_
    fun m hm => ⟨m, (hsame i i m hm).trans (ite_eq_left rfl)⟩⟩
  · rw [hsame i i _ (hmem i m), ite_eq_left rfl]
  · rw [hsame i j _ (hmem j m), ite_eq_right hij]
  · conv_lhs => rw [← hsum m, map_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [hsame _ _ _ (hN g i ⟨_, hmem i m, rfl⟩), ite_eq_left rfl]
    · intro j _ hj
      rw [hsame _ _ _ (hN g j ⟨_, hmem j m, rfl⟩),
        ite_eq_right fun h => hj (MulAction.injective g h).symm]
    · exact fun h => (h (Finset.mem_univ i)).elim
  · rintro _ ⟨m, rfl⟩
    exact hmem i m

variable {H : Subgroup G} {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- A homomorphism of representations of a subgroup gives a linear map of the induced
representations. -/
def inducedMap (σ : Representation k H A) (τ : Representation k H B) (f : A →ₗ[k] B)
    (hf : ∀ h a, f (σ h a) = τ h (f a)) : IndV H.subtype σ →ₗ[k] IndV H.subtype τ :=
  indDesc σ (fun g => IndV.mk H.subtype τ g ∘ₗ f) fun h g a => by
    change IndV.mk H.subtype τ (h * g) (f (σ h a)) = IndV.mk H.subtype τ g (f a)
    rw [hf, indV_mk_smul]

theorem inducedMap_mk (σ : Representation k H A) (τ : Representation k H B) (f : A →ₗ[k] B)
    (hf : ∀ h a, f (σ h a) = τ h (f a)) (g : G) (a : A) :
    inducedMap σ τ f hf (IndV.mk H.subtype σ g a) = IndV.mk H.subtype τ g (f a) := by
  rw [inducedMap, indDesc_mk]
  rfl

/-- An equivalence of representations of a subgroup gives a linear equivalence of the induced
representations. -/
def inducedEquiv (σ : Representation k H A) (τ : Representation k H B) (e : A ≃ₗ[k] B)
    (he : ∀ h a, e (σ h a) = τ h (e a)) : IndV H.subtype σ ≃ₗ[k] IndV H.subtype τ :=
  have he' (h : H) (b : B) : e.symm (τ h b) = σ h (e.symm b) := by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  LinearEquiv.ofLinearMap (inducedMap σ τ e.toLinearMap he) (inducedMap τ σ e.symm.toLinearMap he')
    (IndV.hom_ext _ _ fun g => LinearMap.ext fun b =>
      (congrArg _ (inducedMap_mk τ σ e.symm.toLinearMap he' g b)).trans
        ((inducedMap_mk σ τ e.toLinearMap he g _).trans
          (congrArg (IndV.mk H.subtype τ g) (e.apply_symm_apply b))))
    (IndV.hom_ext _ _ fun g => LinearMap.ext fun a =>
      (congrArg _ (inducedMap_mk σ τ e.toLinearMap he g a)).trans
        ((inducedMap_mk τ σ e.symm.toLinearMap he' g _).trans
          (congrArg (IndV.mk H.subtype σ g) (e.symm_apply_apply a))))

theorem inducedEquiv_mk (σ : Representation k H A) (τ : Representation k H B) (e : A ≃ₗ[k] B)
    (he : ∀ h a, e (σ h a) = τ h (e a)) (g : G) (a : A) :
    inducedEquiv σ τ e he (IndV.mk H.subtype σ g a) = IndV.mk H.subtype τ g (e a) :=
  inducedMap_mk σ τ e.toLinearMap he g a

theorem inducedEquiv_ind (σ : Representation k H A) (τ : Representation k H B) (e : A ≃ₗ[k] B)
    (he : ∀ h a, e (σ h a) = τ h (e a)) (g : G) (x : IndV H.subtype σ) :
    inducedEquiv σ τ e he (ind H.subtype σ g x) =
      ind H.subtype τ g (inducedEquiv σ τ e he x) := by
  refine LinearMap.congr_fun (f := (inducedEquiv σ τ e he).toLinearMap ∘ₗ ind H.subtype σ g)
    (g := ind H.subtype τ g ∘ₗ (inducedEquiv σ τ e he).toLinearMap) ?_ x
  refine IndV.hom_ext _ _ fun g' => LinearMap.ext fun a => ?_
  change inducedEquiv σ τ e he (ind H.subtype σ g (IndV.mk _ _ g' a)) =
    ind H.subtype τ g (inducedEquiv σ τ e he (IndV.mk _ _ g' a))
  rw [ind_mk, inducedEquiv_mk, inducedEquiv_mk, ind_mk]

/-- **Permuted summands with given representations of the stabilizers.** Let a module be an internal
direct sum of submodules `N i` that are permuted by `G`, and let `N i` be isomorphic to a
representation `σ i` of the stabilizer of `i`. Then the module is the direct sum of the
representations induced from `σ i`, where `i` runs over representatives of the orbits. -/
theorem exists_sum_ind_equiv_of_isInternal {ρ : Representation k G M} {I : Type} [Fintype I]
    [DecidableEq I] [MulAction G I] [DecidableEq (orbitRel.Quotient G I)] {N : I → Submodule k M}
    (h : DirectSum.IsInternal N) (hN : ∀ g i, (N i).map (ρ g) ≤ N (g • i)) {A : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    (σ : ∀ i, Representation k (stabilizer G i) (A i))
    (E : ∀ i, A i ≃ₗ[k] N i) (hE : ∀ i s a, ρ s.1 (E i a).1 = (E i (σ i s a)).1) :
    ∃ e : (DirectSum (orbitRel.Quotient G I) fun ω =>
        IndV (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (σ (PermutedProjections.orbitRep ω))) ≃ₗ[k] M,
      ∀ g x, e (Representation.directSum (fun ω : orbitRel.Quotient G I =>
        ind (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (σ (PermutedProjections.orbitRep ω))) g x) = ρ g (e x) := by
  obtain ⟨P, hP⟩ := exists_permutedProjections h hN
  let E' (i : I) : A i ≃ₗ[k] (P.proj i).range := E i ≪≫ₗ LinearEquiv.ofEq _ _ (hP i).symm
  have hE' (i : I) (s : stabilizer G i) (a : A i) : E' i (σ i s a) = P.stabilizerRep i s (E' i a) :=
    Subtype.ext (hE i s a).symm
  let T (ω : orbitRel.Quotient G I) := inducedEquiv _ _ (E' (PermutedProjections.orbitRep ω))
    (hE' (PermutedProjections.orbitRep ω))
  refine ⟨DFinsupp.mapRange.linearEquiv T ≪≫ₗ P.sumEquiv, fun g x => ?_⟩
  refine Eq.trans (congrArg P.sumEquiv (DFinsupp.ext fun ω => ?_)) (P.fromSum_directSum g _)
  exact inducedEquiv_ind _ _ _ _ g (x ω)

end General

/-! ### The character of the stabilizer of a partition -/

variable {ι : Type}

theorem quotientPerm_mul {π : Setoid ι} {σ τ : Equiv.Perm ι} (hσ : ∀ i j, π i j ↔ π (σ i) (σ j))
    (hτ : ∀ i j, π i j ↔ π (τ i) (τ j)) (h : ∀ i j, π i j ↔ π ((σ * τ) i) ((σ * τ) j)) :
    quotientPerm (σ * τ) h = quotientPerm σ hσ * quotientPerm τ hτ :=
  Equiv.ext fun q => by
    induction q using Quotient.inductionOn
    rfl

theorem quotientPerm_one {π : Setoid ι}
    (h : ∀ i j, π i j ↔ π ((1 : Equiv.Perm ι) i) ((1 : Equiv.Perm ι) j)) :
    quotientPerm 1 h = 1 :=
  Equiv.ext fun q => by
    induction q using Quotient.inductionOn
    rfl

variable [Fintype ι] {π₀ : Setoid ι}

open Classical in
/-- **The character of the stabilizer of a partition `π`** for the dimension `d`: a permutation `σ`
with the permutation `γ` of the blocks is mapped to `sign(γ)^d` times the sign of the restriction of
`γ` to the blocks with an even number of elements. The first factor is the determinant of `σ` on the
subspace of `(ℝ^d)^ι` of the families that are constant on the blocks. The second factor is the sign
of the permutation of the factors of a graded tensor product if the factor of the block `B` has the
degree `|B| - 3`. -/
def blockCharacter (d : ℕ) (π : Setoid ι) : stabilizer (Equiv.Perm ι) π →* ℤˣ :=
  letI := Fintype.ofFinite (Quotient π)
  { toFun := fun σ =>
      Equiv.Perm.sign (quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)) ^ d *
        Equiv.Perm.sign ((quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)).subtypePerm
          (p := fun q => Odd (blockRank π q)) fun q => by rw [blockRank_quotientPerm])
    map_one' := by
      have h := quotientPerm_one (rel_iff_of_mem_stabilizer (1 : stabilizer (Equiv.Perm ι) π).2)
      have h₁ : (quotientPerm 1 (rel_iff_of_mem_stabilizer
          (1 : stabilizer (Equiv.Perm ι) π).2)).subtypePerm (p := fun q => Odd (blockRank π q))
            (fun q => by rw [blockRank_quotientPerm]) = 1 :=
        Equiv.ext fun q => Subtype.ext (congrArg (· q.1) h)
      change Equiv.Perm.sign (quotientPerm 1 _) ^ d *
        Equiv.Perm.sign ((quotientPerm 1 _).subtypePerm _) = 1
      rw [h₁, h, map_one, map_one, one_pow, one_mul]
    map_mul' := fun σ τ => by
      have h := quotientPerm_mul (rel_iff_of_mem_stabilizer σ.2) (rel_iff_of_mem_stabilizer τ.2)
        (rel_iff_of_mem_stabilizer (σ * τ).2)
      have h₁ : (quotientPerm (σ.1 * τ.1) (rel_iff_of_mem_stabilizer (σ * τ).2)).subtypePerm
          (p := fun q => Odd (blockRank π q)) (fun q => by rw [blockRank_quotientPerm]) =
          (quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)).subtypePerm
            (p := fun q => Odd (blockRank π q)) (fun q => by rw [blockRank_quotientPerm]) *
          (quotientPerm τ.1 (rel_iff_of_mem_stabilizer τ.2)).subtypePerm
            (p := fun q => Odd (blockRank π q)) (fun q => by rw [blockRank_quotientPerm]) :=
        Equiv.ext fun q => Subtype.ext (congrArg (· q.1) h)
      change Equiv.Perm.sign (quotientPerm (σ.1 * τ.1) _) ^ d *
        Equiv.Perm.sign ((quotientPerm (σ.1 * τ.1) _).subtypePerm _) = _
      rw [h₁, h, map_mul, map_mul, mul_pow, mul_mul_mul_comm] }

theorem blockCharacter_apply [Fintype (Quotient π₀)] [DecidableEq (Quotient π₀)] (d : ℕ)
    (σ : stabilizer (Equiv.Perm ι) π₀) :
    blockCharacter d π₀ σ =
      Equiv.Perm.sign (quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)) ^ d *
        Equiv.Perm.sign ((quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)).subtypePerm
          (p := fun q => Odd (blockRank π₀ q)) fun q => by rw [blockRank_quotientPerm]) := by
  classical
  simp only [blockCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  congr!

/-- If all blocks that are moved by a permutation have an even number of elements, then the value of
the character is `sign(γ)^(d+1)` for the permutation `γ` of the blocks. -/
theorem blockCharacter_eq_pow_succ [Fintype (Quotient π₀)] [DecidableEq (Quotient π₀)] (d : ℕ)
    (σ : stabilizer (Equiv.Perm ι) π₀)
    (h : ∀ q, quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2) q ≠ q → Odd (blockRank π₀ q)) :
    blockCharacter d π₀ σ =
      Equiv.Perm.sign (quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)) ^ (d + 1) := by
  rw [blockCharacter_apply, Equiv.Perm.sign_subtypePerm _ _ h, pow_succ]

/-- If all blocks that are moved by a permutation have an odd number of elements, then the value of
the character is `sign(γ)^d` for the permutation `γ` of the blocks. -/
theorem blockCharacter_eq_pow [Fintype (Quotient π₀)] [DecidableEq (Quotient π₀)] (d : ℕ)
    (σ : stabilizer (Equiv.Perm ι) π₀)
    (h : ∀ q, quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2) q ≠ q → Even (blockRank π₀ q)) :
    blockCharacter d π₀ σ =
      Equiv.Perm.sign (quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)) ^ d := by
  have h₁ : (quotientPerm σ.1 (rel_iff_of_mem_stabilizer σ.2)).subtypePerm
      (p := fun q => Odd (blockRank π₀ q)) (fun q => by rw [blockRank_quotientPerm]) = 1 :=
    Equiv.ext fun q => Subtype.ext (by_contra fun hq => Nat.not_even_iff_odd.2 q.2 (h q.1 hq))
  rw [blockCharacter_apply, h₁, map_one, mul_one]

/-- The inclusion of the stabilizer of a partition with `j` blocks, as an element of the set of
these partitions, in the stabilizer of the partition. -/
def blocksStabilizerHom {j : ℕ} (π : Blocks ι j) :
    stabilizer (Equiv.Perm ι) π →* stabilizer (Equiv.Perm ι) π.1 :=
  Subgroup.inclusion fun _ h => congrArg Subtype.val h

variable (R : Type) [CommRing R]

/-- **The representation of the stabilizer of a partition `π` with `j` blocks** on the tensor
product of the homology groups `H̃_{|B|-3}(Π̄_B; R)` over the blocks, multiplied with the character
`blockCharacter d π`. -/
def partitionStabilizerRep (d : ℕ) {j : ℕ} (π : Blocks ι j) :
    Representation R (stabilizer (Equiv.Perm ι) π) (⨂[R] q, BlockHomology R π.1 q) :=
  (characterTwist (blockCharacter d π.1) (blockTensorRep R π.1)).comp (blocksStabilizerHom π)

/-- The character `sign^d` of the permutation group, the determinant on `(ℝ^d)^ι`. -/
def signPowHom (d : ℕ) [DecidableEq ι] : Equiv.Perm ι →* ℤˣ := Equiv.Perm.sign ^ d

theorem signPowHom_apply (d : ℕ) [DecidableEq ι] (σ : Equiv.Perm ι) :
    signPowHom d σ = Equiv.Perm.sign σ ^ d := rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

theorem exists_blocksSummandEquiv [DecidableEq ι] (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) {j : ℕ}
    (π : Blocks ι j) :
    ∃ Ψ : (⨂[R] q, BlockHomology R π.1 q) ≃ₗ[R]
        partitionSummand R V π.1 ((d - 1) * (Nat.card ι - j)),
      ∀ (σ : stabilizer (Equiv.Perm ι) π) x,
        characterTwist (signPowHom d) (permuteRep R V ι ((d - 1) * (Nat.card ι - j))) σ.1 (Ψ x).1 =
          (Ψ (partitionStabilizerRep R d π σ x)).1 := by
  classical
  obtain ⟨π, rfl⟩ := π
  let := Fintype.ofFinite (Quotient π)
  obtain ⟨Ψ, hΨ⟩ := exists_partitionSummandEquiv R (V := V) π hd hV
  refine ⟨Ψ, fun σ x => ?_⟩
  let s := blocksStabilizerHom _ σ
  have h₁ : blockSign d s.1 (rel_iff_of_mem_stabilizer s.2) =
      signPowHom d σ.1 * blockCharacter d π s := by
    rw [blockSign, mul_assoc, signPowHom_apply]
    refine congrArg (Equiv.Perm.sign σ.1 ^ d * ·) ?_
    rfl
  have h₂ : (Ψ (partitionStabilizerRep R d ⟨π, rfl⟩ σ x)).1 =
      blockCharacter d π s • (Ψ (blockTensorRep R π s x)).1 := by
    change (Ψ (blockCharacter d π s • blockTensorRep R π s x)).1 = _
    rw [Units.smul_def, map_zsmul, Units.smul_def]
    rfl
  rw [characterTwist_apply, h₂]
  refine (congrArg _ (hΨ s x)).trans ?_
  rw [h₁, smul_smul, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **The cohomology of the configuration space as a representation of the permutation group.** Let
`V` be a real vector space of dimension `d ≥ 2`, let `ι` be a finite set with `n` elements, let
`j ≤ n`, and let `R` be a commutative ring. Then there is an isomorphism of representations
`H^{(d-1)(n-j)}(F(V, ι); R) ≅ sign^d ⊗ ⨁_π Ind (⨂_B H̃_{|B|-3}(Π̄_B; R) ⊗ χ_π)`. Here `π` runs over
representatives of the orbits of partitions with `j` blocks, `Ind` is the induction from the
stabilizer of `π`, `B` runs over the blocks of `π`, and `χ_π` is the character `blockCharacter d π`.
This is the theorem in Section 3.4 of P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant
topology of configuration spaces*, J. Topology 8 (2015), arXiv:1207.2852, where the permutation of
the factors of the tensor product is described with the sign rule for graded modules. -/
theorem exists_sum_ind_equiv [DecidableEq ι] (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) {j : ℕ}
    (hj : j ≤ Nat.card ι) [DecidableEq (orbitRel.Quotient (Equiv.Perm ι) (Blocks ι j))] :
    ∃ e : (DirectSum (orbitRel.Quotient (Equiv.Perm ι) (Blocks ι j)) fun ω =>
        IndV (stabilizer (Equiv.Perm ι) (PermutedProjections.orbitRep ω)).subtype
          (partitionStabilizerRep R d (PermutedProjections.orbitRep ω))) ≃ₗ[R]
        CohomologyGroup R (TopCat.of (InjTuple V ι)) ((d - 1) * (Nat.card ι - j)),
      ∀ σ x, permuteRep R V ι _ σ (e x) = Equiv.Perm.sign σ ^ d •
        e (Representation.directSum (fun ω : orbitRel.Quotient (Equiv.Perm ι) (Blocks ι j) =>
          ind (stabilizer (Equiv.Perm ι) (PermutedProjections.orbitRep ω)).subtype
            (partitionStabilizerRep R d (PermutedProjections.orbitRep ω))) σ x) := by
  classical
  let := Fintype.ofFinite (Blocks ι j)
  choose E hE using fun π : Blocks ι j => exists_blocksSummandEquiv R (V := V) hd hV π
  have hN (σ : Equiv.Perm ι) (π : Blocks ι j) :
      (partitionSummand R V π.1 ((d - 1) * (Nat.card ι - j))).map
        (characterTwist (signPowHom d) (permuteRep R V ι ((d - 1) * (Nat.card ι - j))) σ) ≤
          partitionSummand R V (σ • π).1 ((d - 1) * (Nat.card ι - j)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [characterTwist_apply, Units.smul_def]
    refine zsmul_mem ?_ _
    rw [coe_smul_blocks, ← map_permuteRep_partitionSummand]
    exact ⟨x, hx, rfl⟩
  obtain ⟨e, he⟩ := exists_sum_ind_equiv_of_isInternal
    (ρ := characterTwist (signPowHom d) (permuteRep R V ι ((d - 1) * (Nat.card ι - j))))
    (isInternal_partitionSummand R hd hV hj) hN (fun π => partitionStabilizerRep R d π) E hE
  refine ⟨e, fun σ x => ?_⟩
  rw [he, characterTwist_apply, signPowHom_apply, smul_smul, Int.units_mul_self, one_smul]

end TopComb.PartitionRep

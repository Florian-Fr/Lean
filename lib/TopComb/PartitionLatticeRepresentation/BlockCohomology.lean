module

public import TopComb.PartitionLatticeRepresentation.BlockProduct
public import TopComb.PartitionLatticeRepresentation.TopCohomology

/-!
# The summands of the cohomology of a configuration space as representations

Let `V` be a real vector space of dimension `d ≥ 2`, let `ι` be a finite set with `n` elements, let
`π` be a partition of `ι` with `j` blocks, and let `F_π` be the space of the families in `V` that
are injective on the blocks of `π`. The cohomology `H^{(d-1)(n-j)}(F_π; R)` is isomorphic to the
tensor product `⨂ H̃_{|B|-3}(Π̄_B; R)` over the blocks `B` of `π`, for every commutative ring `R`.
The image of `H^{(d-1)(n-j)}(F_π; R)` in the cohomology of the configuration space `F(V, ι)` is the
summand of `π`. This module determines the action of the stabilizer of `π` on this summand.

The stabilizer acts on the tensor product by the permutation of the factors, up to the sign
`blockSign d σ`: the product of the determinants of `σ` on `V^ι` and on the subspace of the families
that are constant on the blocks, and of the sign of the permutation of the blocks with an even
number of elements. The last factor is the sign rule for graded tensor products, since the factor of
the block `B` has the degree `|B| - 3`.

## Main results

* `exists_blockCohomologyEquiv`: the isomorphism for the space `F_π`.
* `finrank_cohomology_blockConfiguration`: the rank `∏ (|B| - 1)!`.
* `exists_partitionSummandEquiv`: the isomorphism for the summand of `π`, with the action of the
  stabilizer.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing
  TopComb.ConfigurationCohomology
open scoped TensorProduct

namespace TopComb.PartitionRep

variable (R : Type) [CommRing R] {e : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V) {ι : Type}

/-! ### The space of a partition -/

theorem exists_blockWordProd_eq {X : TopCat.{0}} {α : ι → ι → CohomologyRing R X}
    (h : ∀ i j, ∃ c, α i j = cohomologyOf (e + 1) c) {π : Setoid ι} (u : BlockWords π) :
    ∀ l : List (Quotient π), ∃ c, (l.map fun q =>
      wordProd α ((List.ofFn (u q)).map Subtype.val)).prod =
        cohomologyOf ((e + 1) * (l.map (blockRank π)).sum) c
  | [] => ⟨cohomologyOne, rfl⟩
  | q :: l => by
    obtain ⟨c', hc'⟩ := exists_blockWordProd_eq h u l
    obtain ⟨c, hc⟩ : ∃ c, wordProd α ((List.ofFn (u q)).map Subtype.val) =
        cohomologyOf ((e + 1) * blockRank π q) c := by
      have key : ∀ (l : List ι) (m : ℕ), l.length = m + 1 →
          ∃ c, wordProd α l = cohomologyOf ((e + 1) * m) c := by
        rintro (_ | ⟨x, l⟩) m hl
        · exact absurd hl (by simp)
        · obtain rfl : l.length = m := by simpa using hl
          exact exists_pathProd_eq R h l x
      exact key _ _ (by rw [List.length_map, List.length_ofFn])
    have hd : (e + 1) * blockRank π q + (e + 1) * (l.map (blockRank π)).sum =
        (e + 1) * ((q :: l).map (blockRank π)).sum := by
      rw [List.map_cons, List.sum_cons]
      ring
    exact ⟨cohomologyCup hd c c', by
      rw [List.map_cons, List.prod_cons, hc, hc', cohomologyOf_mul hd]⟩

variable [Fintype ι] {π : Setoid ι} {j : ℕ}

theorem sum_map_blockRank (b : Fin j ≃ Quotient π) :
    ((List.ofFn b).map (blockRank π)).sum = Nat.card ι - Nat.card (Quotient π) := by
  have := Fintype.ofFinite (Quotient π)
  rw [← sum_blockRank, List.map_ofFn, List.sum_ofFn]
  exact Fintype.sum_equiv b _ _ fun _ => rfl

omit [Fintype ι] in
theorem exists_pairClass_eq (i i' : ι) :
    ∃ c, pairClass R φ (V := V) π i i' = cohomologyOf (e + 1) c :=
  exists_directionClass_eq R φ _

/-- The class of words in the blocks of a partition `π` in the cohomology of the space `F_π`. -/
def blockConfigurationClass (b : Fin j ≃ Quotient π) (u : BlockWords π) :
    CohomologyGroup R (TopCat.of (blockConfiguration V π))
      ((e + 1) * (Nat.card ι - Nat.card (Quotient π))) :=
  blockWordProd (pairClass R φ π) b u ((e + 1) * (Nat.card ι - Nat.card (Quotient π)))

theorem cohomologyOf_blockConfigurationClass (b : Fin j ≃ Quotient π) (u : BlockWords π) :
    cohomologyOf ((e + 1) * (Nat.card ι - Nat.card (Quotient π)))
      (blockConfigurationClass R φ b u) = blockWordProd (pairClass R φ π) b u := by
  have key : ∀ m, ((List.ofFn b).map (blockRank π)).sum = m →
      ∃ c, blockWordProd (pairClass R φ π) b u = cohomologyOf ((e + 1) * m) c := by
    rintro _ rfl
    exact exists_blockWordProd_eq R (exists_pairClass_eq R φ (π := π)) u (List.ofFn b)
  obtain ⟨c, hc⟩ := key _ (sum_map_blockRank b)
  rw [blockConfigurationClass, hc]
  exact congrArg _ (DirectSum.of_eq_same _ _)

omit [Fintype ι] in
/-- The class of a forest as a product over the edges. -/
theorem blockForestClass_eq_prod {n : ℕ} (f : Fin n ≃ ι) (g : Forest (π.comap f)) :
    blockForestClass R φ f π g.1 =
      ((List.finRange n).map (edgeFactor (pairClass R φ π) f g.1)).prod := by
  rw [blockForestClass, forestClass, map_list_prod, List.map_ofFn, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, edgeFactor]
  split_ifs with hi
  · exact map_one _
  · exact ringPull_directionClass R φ _ _ (pointDiff_ne_zero (g.2.2 i) (Ne.symm hi))

theorem exists_basis_blockConfigurationClass (b : Fin j ≃ Quotient π) :
    ∃ (v : ∀ q, Block π q) (B : Module.Basis (∀ q, RootedWord (Block π q) (blockRank π q) (v q)) R
      (CohomologyGroup R (TopCat.of (blockConfiguration V π))
        ((e + 1) * (Nat.card ι - Nat.card (Quotient π))))),
      ∀ w, B w = blockConfigurationClass R φ b fun q => (w q).1 := by
  classical
  let f : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let D := (e + 1) * (Nat.card ι - Nat.card (Quotient π))
  obtain ⟨B₀, hB₀⟩ := exists_basis_blockConfiguration R φ f π D
  obtain ⟨v, hv⟩ := exists_forestProd_mem_span R (isArnoldSystem_pairClass R φ π) b f
  have hcard : Nat.card (Quotient (π.comap f)) = Nat.card (Quotient π) :=
    Nat.card_congr (Quotient.congr f fun _ _ => Iff.rfl)
  have htop (g : Forest (π.comap f)) : (e + 1) * edgeCount g.1 = D ↔
      ∀ i, TopEdge (π.comap f) i (g.1 i) := by
    rw [← edgeCount_eq_iff _ g.2, hcard]
    exact ⟨Nat.eq_of_mul_eq_mul_left e.succ_pos, fun h => congrArg _ h⟩
  have hspan : ⊤ ≤ Submodule.span R (range fun w : ∀ q, RootedWord (Block π q) (blockRank π q) (v q)
      => blockConfigurationClass R φ b fun q => (w q).1) := by
    rw [← B₀.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have h₁ := hv g.1.1 ((htop g.1).1 g.2)
    rw [← blockForestClass_eq_prod, ← hB₀] at h₁
    have h₂ : Submodule.span R (range fun w : ∀ q, RootedWord (Block π q) (blockRank π q) (v q) =>
        blockWordProd (pairClass R φ π) b fun q => (w q).1) ≤
          (Submodule.span R (range fun w : ∀ q, RootedWord (Block π q) (blockRank π q) (v q) =>
            blockConfigurationClass R φ b fun q => (w q).1)).map (cohomologyOf D) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨w, rfl⟩, cohomologyOf_blockConfigurationClass R φ b _⟩
    obtain ⟨z, hz, hz'⟩ := h₂ h₁
    exact cohomologyOf_injective R _ hz' ▸ hz
  have hfin (q : Quotient π) : Finite (RootedWord (Block π q) (blockRank π q) (v q)) :=
    inferInstance
  have hcount : Nat.card (∀ q, RootedWord (Block π q) (blockRank π q) (v q)) =
      Nat.card (DegreeForest f e π D) := by
    have := Fintype.ofFinite (Quotient π)
    have := Fintype.ofFinite (Quotient (π.comap f))
    have h₁ : DegreeForest f e π D ≃
        {g : Fin (Nat.card ι) → Fin (Nat.card ι) // ∀ i, TopEdge (π.comap f) i (g i)} :=
      { toFun := fun g => ⟨g.1.1, (htop g.1).1 g.2⟩
        invFun := fun g => ⟨⟨g.1, fun i => (g.2 i).2.1, fun i => (g.2 i).1⟩, (htop _).2 g.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr h₁, natCard_topForest, Nat.card_pi]
    refine (Fintype.prod_equiv (Quotient.congr f fun _ _ => Iff.rfl) _ _ fun q => ?_).symm
    let := Fintype.ofFinite (Block π (Quotient.congr f (fun _ _ => Iff.rfl) q))
    rw [natCard_rootedWord (Nat.card_eq_fintype_card.symm.trans (card_block π _)), blockRank]
    refine congrArg (fun k => (k - 1).factorial) (Nat.card_congr (f.subtypeEquiv fun i => ?_))
    exact (Quotient.congr f (fun _ _ => Iff.rfl)).apply_eq_iff_eq.symm
  obtain ⟨B, hB⟩ := exists_basis_of_top_le_span B₀ _ hspan hcount
  exact ⟨v, B, fun w => congrFun hB w⟩

/-- **The top cohomology of the space of a partition is a tensor product over the blocks.** -/
theorem exists_blockCohomologyEquiv (b : Fin j ≃ Quotient π) (w₀ : BlockWords π) :
    ∃ Φ : (⨂[R] q, BlockHomology R π q) ≃ₗ[R]
        CohomologyGroup R (TopCat.of (blockConfiguration V π))
          ((e + 1) * (Nat.card ι - Nat.card (Quotient π))),
      ∀ x, cohomologyOf _ (Φ x) = blockToAlgebra R (pairClass R φ π) (e + 1) b w₀ x := by
  have := Fintype.ofFinite (Quotient π)
  obtain ⟨v, B, hB⟩ := exists_basis_blockConfigurationClass R φ b
  let s : (∀ q, RootedWord (Block π q) (blockRank π q) (v q)) → Rˣ := fun w =>
    Units.map (Int.castRingHom R).toMonoidHom
      ((∏ q, numberingSign (w₀ q) (w q).1) ^ (e + 1 + 1))
  let Φ := (blockTensorBasis R π v).equiv (B.unitsSMul s) (Equiv.refl _)
  refine ⟨Φ, fun x => ?_⟩
  suffices h : (cohomologyOf _) ∘ₗ Φ.toLinearMap =
      blockToAlgebra R (pairClass R φ π) (e + 1) b w₀ from LinearMap.congr_fun h x
  refine (blockTensorBasis R π v).ext fun w => ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
    Module.Basis.unitsSMul_apply, hB, blockTensorBasis_apply,
    blockToAlgebra_blockTensorClass R (isArnoldSystem_pairClass R φ π), units_smul_eq R,
    ← cohomologyOf_blockConfigurationClass, ← map_smul]
  rfl

/-! ### The summand in the cohomology of the configuration space -/

omit [Fintype ι] in
theorem map_blockWordProd {A A' : Type*} [Ring A] [Ring A'] (F : A →+* A') (α : ι → ι → A)
    (b : Fin j ≃ Quotient π) (u : BlockWords π) :
    F (blockWordProd α b u) = blockWordProd (fun i i' => F (α i i')) b u := by
  have h (l : List ι) : ∀ x, F (pathProd α x l) = pathProd (fun i i' => F (α i i')) x l := by
    induction l with
    | nil => exact fun _ => map_one F
    | cons a l ih => intro x; rw [pathProd, map_mul, ih, pathProd]
  have h' (l : List ι) : F (wordProd α l) = wordProd (fun i i' => F (α i i')) l := by
    cases l with
    | nil => exact map_one F
    | cons a l => exact h l a
  rw [blockWordProd, map_list_prod, List.map_map, blockWordProd]
  exact congrArg _ (List.map_congr_left fun q _ => h' _)

/-- The linear maps `blockToAlgebra` are compatible with homomorphisms of algebras. -/
theorem map_blockToAlgebra {A A' : Type*} [Ring A] [Algebra R A] [Ring A'] [Algebra R A']
    (F : A →ₐ[R] A') {α : ι → ι → A} {m : ℕ} (h : IsArnoldSystem ((-1) ^ m) π α)
    (b : Fin j ≃ Quotient π) (w₀ : BlockWords π) (x : ⨂[R] q, BlockHomology R π q) :
    F (blockToAlgebra R α m b w₀ x) =
      blockToAlgebra R (fun i i' => F (α i i')) m b w₀ x := by
  have := Fintype.ofFinite (Quotient π)
  suffices hs : F.toLinearMap ∘ₗ blockToAlgebra R α m b w₀ =
    blockToAlgebra R (fun i i' => F (α i i')) m b w₀ from LinearMap.congr_fun hs x
  refine blockTensor_ext R fun u => ?_
  have h' : IsArnoldSystem ((-1) ^ m) π fun i i' => F (α i i') := h.map F.toRingHom
  rw [LinearMap.comp_apply, blockToAlgebra_blockTensorClass R h,
    blockToAlgebra_blockTensorClass R h']
  change F _ = _
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  exact congrArg _ (map_blockWordProd F.toRingHom α b u)

omit [Fintype ι] in
theorem ringPull_permuteMap_pairClass {σ : Equiv.Perm ι} {i i' : ι} (h : π i i') (hne : i ≠ i')
    (h' : π (σ i) (σ i')) :
    ringPull R (permuteMap σ) (ringPull R (blockInclusion π) (pairClass R φ π i i')) =
      ringPull R (blockInclusion π) (pairClass R φ π (σ i) (σ i')) := by
  rw [← ringPull_comp, pairClass, pairClass,
    ringPull_directionClass R φ _ _ (pointDiff_ne_zero h hne),
    ringPull_directionClass R φ _ _ (pointDiff_ne_zero h' (σ.injective.ne hne))]
  rfl

section Main

variable {d : ℕ} [DecidableEq ι] [Fintype (Quotient π)] [DecidableEq (Quotient π)]

omit φ [DecidableEq ι] [DecidableEq (Quotient π)] in
/-- **The rank of the top cohomology of the space of a partition** is the product of the numbers
`(|B| - 1)!` over the blocks. -/
theorem finrank_cohomology_blockConfiguration [Nontrivial R] (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) :
    Module.finrank R (CohomologyGroup R (TopCat.of (blockConfiguration V π))
      ((d - 1) * (Nat.card ι - Nat.card (Quotient π)))) =
        ∏ q : Quotient π, (Nat.card {i // Quotient.mk π i = q} - 1).factorial := by
  classical
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  obtain ⟨v, B, -⟩ := exists_basis_blockConfigurationClass R φ (Finite.equivFin (Quotient π)).symm
  have := Fintype.ofFinite (∀ q, RootedWord (Block π q) (blockRank π q) (v q))
  refine (Module.finrank_eq_card_basis B).trans ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_pi]
  refine Finset.prod_congr rfl fun q _ => ?_
  let := Fintype.ofFinite (Block π q)
  rw [natCard_rootedWord (Nat.card_eq_fintype_card.symm.trans (card_block π q)), blockRank]

omit φ in
variable (π) in
/-- **The summand of a partition as a representation of the stabilizer.** Let `V` be a real vector
space of dimension `d ≥ 2`, let `π` be a partition of a set `ι` with `n` elements into `j` blocks,
and let `R` be a commutative ring. The summand of `π` in `H^{(d-1)(n-j)}(F(V, ι); R)` is isomorphic
to the tensor product of the groups `H̃_{|B|-3}(Π̄_B; R)` over the blocks `B` of `π`. A permutation
`σ` in the stabilizer of `π` acts on the tensor product by the maps `H̃(Π̄_B) → H̃(Π̄_{σ B})`, up to
the sign `blockSign d σ`. This is the case of one partition of the theorem in Section 3.4 of
P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*,
arXiv:1207.2852. -/
theorem exists_partitionSummandEquiv (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) :
    ∃ Ψ : (⨂[R] q, BlockHomology R π q) ≃ₗ[R]
        partitionSummand R V π ((d - 1) * (Nat.card ι - Nat.card (Quotient π))),
      ∀ (σ : MulAction.stabilizer (Equiv.Perm ι) π) x,
        permuteRep R V ι _ σ.1 (Ψ x).1 =
          blockSign d σ.1 (rel_iff_of_mem_stabilizer σ.2) • (Ψ (blockTensorRep R π σ x)).1 := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  have hw (q : Quotient π) : Nonempty (Fin (blockRank π q + 1) ≃ Block π q) :=
    ⟨((finCongr (card_block π q).symm).trans (Finite.equivFin (Block π q)).symm)⟩
  let b := (Finite.equivFin (Quotient π)).symm
  let w₀ : BlockWords π := fun q => (hw q).some
  obtain ⟨Φ, hΦ⟩ := exists_blockCohomologyEquiv R φ b w₀
  let D := (e + 1) * (Nat.card ι - Nat.card (Quotient π))
  have hinj := injective_degPull_blockInclusion R hd hV π D
  let Ψ : (⨂[R] q, BlockHomology R π q) ≃ₗ[R] partitionSummand R V π D :=
    Φ.trans (LinearEquiv.ofInjective _ hinj)
  let α : ι → ι → CohomologyRing R (TopCat.of (InjTuple V ι)) := fun i i' =>
    ringPull R (blockInclusion π) (pairClass R φ π i i')
  have hα : IsArnoldSystem ((-1) ^ (e + 1)) π α :=
    (isArnoldSystem_pairClass R φ π).map (ringPull R (blockInclusion π)).toRingHom
  have hΨ (x) : cohomologyOf D (Ψ x).1 = blockToAlgebra R α (e + 1) b w₀ x := by
    refine (ringPull_cohomologyOf R (blockInclusion π) D (Φ x)).symm.trans ?_
    rw [hΦ]
    exact map_blockToAlgebra R _ (isArnoldSystem_pairClass R φ π) b w₀ x
  refine ⟨Ψ, fun σ x => cohomologyOf_injective R D ?_⟩
  have hσ := rel_iff_of_mem_stabilizer σ.2
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  refine (ringPull_cohomologyOf R (permuteMap σ.1) D (Ψ x).1).symm.trans ?_
  rw [hΨ, hΨ]
  exact apply_blockToAlgebra R hα (ringPull R (permuteMap σ.1)) σ.1 hσ
    (fun i i' h hne => ringPull_permuteMap_pairClass R φ h hne ((hσ i i').1 h)) b w₀ x

end Main

end TopComb.PartitionRep

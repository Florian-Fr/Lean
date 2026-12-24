module

public import TopComb.BorelCech.CircleOddSpheresGeneration

/-!
# Circle actions on rational cohomology products of odd-dimensional spheres

Let the circle act on the paracompact Hausdorff space `X`, and let `K` be a field of
characteristic zero.

* `TopComb.BorelCech.exists_isOddSphereProduct_fixed_rational`: if `Ȟ^*(X; K)` is the cohomology
  ring of a product of `k` spheres of odd dimensions `nᵢ` and `X` is totally nonhomologous to zero
  in `X_G`, then `Ȟ^*(X^{S¹}; K)` is the cohomology ring of a product of `k` spheres of odd
  dimensions `rᵢ ≤ nᵢ` (Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.10.1,
  p. 422).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages

universe v

namespace TopComb.BorelCech

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [ParacompactSpace X]

/-- **Classes of a space with trivial circle action**: every class of `Ȟⁿ_G(X; R)` is a sum of
elements `c · pr^*(b)`, `c` central and `b ∈ Ȟʳ(X; R)` with `r ≤ n`, `r ≡ n` modulo `2`. -/
theorem ringClass_mem_classSpan_of_trivial {R : Type v} [CommRing R]
    (hG : ∀ (g : Circle) (x : X), g • x = x) (n : ℕ)
    (x : cohomology Circle X ∅ (Smith.fieldCoeff.{v, 0} R) n) :
    ringClass n x ∈ classSpan (Cech.cohomologyRingMap (R := R)
      (trivialProj (G := Circle) (MilnorJoin Circle) hG).continuous).toRingHom n := by
  refine circle_induction (A := (⊥ : SubMulAction Circle X)) isClosed_empty _
    (fun n x => ringClass n x ∈ classSpan (Cech.cohomologyRingMap (R := R)
      (trivialProj (G := Circle) (MilnorJoin Circle) hG).continuous).toRingHom n)
    (fun n x y hx hy => ?_) (fun n b => ⟨_, fibreMapOver_fromFibre hG ∅ _ _ n b, ?_⟩)
    (fun n m h x hx => ?_) n x
  · exact (map_add (ringClass n) x y).symm ▸ AddSubmonoid.add_mem _ hx hy
  · exact (ringClass_fromFibre (E := MilnorJoin Circle) hG b).symm ▸ mem_classSpan _ b
  · exact (ringClass_act h (circleClass R) x).symm ▸
      mul_mem_classSpan _ h (of_mul_comm even_two _) hx

variable (hB : Finitistic (orbitRel.Quotient Circle X)) {K : Type v} [Field K] [Algebra ℚ K]

include hB

/-- **Circle actions on rational cohomology products of odd-dimensional spheres** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.10.1, p. 422). Let the circle act on
the paracompact Hausdorff space `X` with finitistic orbit space, let `K` be a field of
characteristic zero, and let `Ȟ^*(X; K)` be the cohomology ring of `S^{n₁} × ⋯ × S^{n_k}`, all `nᵢ`
odd. If `X` is totally nonhomologous to zero in `X_G`, then the cohomology ring `Ȟ^*(F; K)` of the
fixed set `F` is that of `S^{r₁} × ⋯ × S^{r_k}` with odd numbers `rᵢ ≤ nᵢ`. -/
theorem exists_isOddSphereProduct_fixed_rational {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, Odd (n i))
    (hX : IsOddSphereProduct K X n)
    (hT : TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{v, 0} K)) :
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧
      IsOddSphereProduct K (fixedPoints Circle X) r := by
  have hF : IsClosed (CechBorel.fixedSub Circle X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  have hsum : ∑' i, rankENat K (Cech.CohomologyGroup K X i) < ⊤ :=
    hX.tsum_rank.trans_lt (ENat.natCast_lt_top _)
  obtain ⟨m, hm⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hsum
  have hj := injective_fixedRestriction_circle (A := (⊥ : SubMulAction Circle X)) hB isClosed_empty
    (Smith.fieldCoeff.{v, 0} K) (fun i hi => rank_zero_iff.1 (Cardinal.toENat_eq_zero.1
      (hm i (le_of_lt hi)))) hT
  have hG := CechBorel.fixedSub_smul (G := Circle) (X := X)
  obtain ⟨α, hα⟩ := exists_lifts_prod_ne_zero (G := Circle) hX (vertexPoint 0 (1 : Circle)) hT
  let f : C(CechBorel.fixedSub Circle X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : ∀ (g : Circle) x, f (g • x) = MonoidHom.id Circle g • f x := fun _ _ => rfl
  have hi : ∀ (g : Circle) x, ContinuousMap.id (MilnorJoin Circle) (g • x) =
    MonoidHom.id Circle g • x := fun _ _ => rfl
  have hinj : Function.Injective (Cech.cohomologyRingMap (R := K)
      (assocMap (MonoidHom.id Circle) (.id (MilnorJoin Circle)) f hi hf).continuous) :=
    injective_cohomologyRingMap_assocMap hi hf hj
  refine exists_isOddSphereProduct (Cech.cohomologyRingMap (R := K)
    (trivialProj (G := Circle) (MilnorJoin Circle) hG).continuous).toRingHom hn
    (fun i => ringClass (n i) ((mapOver _ _ _ hi hf (empty_subset _) _ (n i)).hom (α i)))
    (fun i => ringClass_mem_classSpan_of_trivial hG _ _) (fun h => hα (hinj ?_))
    (fun r hr b => ?_) ?_
  · rw [map_list_prod, List.map_ofFn, map_zero, ← h]
    exact congrArg (fun f => (List.ofFn f).prod)
      (funext fun i => cohomologyRingMap_ringClass hi hf _)
  · have : CharZero K := algebraRat.charZero K
    have h2 := two_nsmul_of_mul_self hr b
    rw [← Nat.cast_smul_eq_nsmul K] at h2
    exact (smul_eq_zero_iff_right (by norm_num)).1 h2
  · have h2 := (tsum_rankENat_fixed_circle_eq_iff (A := (⊥ : SubMulAction Circle X)) hB
      isClosed_empty (Smith.fieldCoeff.{v, 0} K) hsum).2 hT
    exact h2.symm.le.trans hX.tsum_rank.le

end TopComb.BorelCech

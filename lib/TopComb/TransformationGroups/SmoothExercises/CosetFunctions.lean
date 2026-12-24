module

public import TopComb.TransformationGroups.LieRank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Order.Compact

/-!
# Vectors with a given isotropy group in spaces of functions on `G/H`

Let `H` be a subgroup of the group `G`. In the permutation representation `ℝ(G/H)` the basis vector
of the coset `H` has isotropy group `H`. For a compact group `G` and a closed subgroup `H` with
`G/H` metrizable, for example for a compact Lie group, there is a continuous function on `G/H` whose
isotropy group is `H`, for the action `(g f)(x) = f(g⁻¹ x)` (T. tom Dieck, *Transformation Groups*,
Exercise I.(5.18) 3, p. 45).

* `ofMulAction_single_one_eq_iff`: the statement for `ℝ(G/H)`;
* `cosetFunctionRep H`: the representation of `G` on `C(G/H, ℝ)`;
* `continuous_cosetFunctionRep`: the action `G × C(G/H, ℝ) → C(G/H, ℝ)` is continuous;
* `exists_cosetFunctionRep_eq_iff`: a function with isotropy group `H`;
* `not_finiteDimensional_continuousMap`: `C(X, ℝ)` is infinite-dimensional for an infinite compact
  Hausdorff space `X`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

variable {G : Type*} [Group G]

/-- In the permutation representation of `G` on the vector space with basis `G/H`, the basis vector
of the coset `H` is fixed by `g` if and only if `g ∈ H`. -/
theorem ofMulAction_single_one_eq_iff (k : Type*) [Semiring k] [Nontrivial k] (H : Subgroup G)
    (g : G) :
    Representation.ofMulAction k G (G ⧸ H) g
        (MonoidAlgebra.single ((1 : G) : G ⧸ H) (1 : k)) =
      MonoidAlgebra.single ((1 : G) : G ⧸ H) (1 : k) ↔ g ∈ H := by
  rw [Representation.ofMulAction_single, MonoidAlgebra.single_left_inj one_ne_zero,
    Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

section Continuous

variable [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

/-- The representation of `G` on the space `C(G/H, ℝ)` of the continuous functions on `G/H`, by
`(g f)(x) = f(g⁻¹ x)`. -/
def cosetFunctionRep : Representation ℝ G C(G ⧸ H, ℝ) where
  toFun g :=
    { toFun f := ⟨fun x ↦ f (g⁻¹ • x), f.continuous.comp (continuous_const_smul g⁻¹)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext f x
    exact congrArg f (by rw [inv_one, one_smul])
  map_mul' g g' := by
    ext f x
    exact congrArg f (by rw [mul_inv_rev, mul_smul])

@[simp]
theorem cosetFunctionRep_apply (g : G) (f : C(G ⧸ H, ℝ)) (x : G ⧸ H) :
    cosetFunctionRep H g f x = f (g⁻¹ • x) := rfl

variable [CompactSpace G]

/-- For a compact group `G`, the action of `G` on `C(G/H, ℝ)`, with the topology of uniform
convergence, is continuous. -/
theorem continuous_cosetFunctionRep :
    Continuous fun p : G × C(G ⧸ H, ℝ) ↦ cosetFunctionRep H p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : (G × C(G ⧸ H, ℝ)) × (G ⧸ H) ↦ (q.1.2, q.1.1⁻¹ • q.2) :=
    (continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).inv.smul continuous_snd)
  exact continuous_eval.comp h

/-- Let `H` be a closed subgroup of the compact group `G` with `G/H` metrizable. There is a
continuous function `f` on `G/H` with `g f = f` exactly for `g ∈ H`. -/
theorem exists_cosetFunctionRep_eq_iff (hH : IsClosed (H : Set G))
    [TopologicalSpace.MetrizableSpace (G ⧸ H)] :
    ∃ f : C(G ⧸ H, ℝ), ∀ g : G, cosetFunctionRep H g f = f ↔ g ∈ H := by
  let _ := TopologicalSpace.metrizableSpaceMetric (G ⧸ H)
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  have ho (g : G) : g • o = o ↔ g ∈ H := by
    change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  -- `f(x)` is the largest distance of a point `h x`, `h ∈ H`, from the coset `H`.
  let F : G ⧸ H → H → ℝ := fun x h ↦ dist ((h : G) • x) o
  have hF : Continuous fun p : (G ⧸ H) × H ↦ F p.1 p.2 :=
    (((continuous_subtype_val.comp continuous_snd).smul continuous_fst).dist continuous_const)
  let f : C(G ⧸ H, ℝ) := ⟨fun x ↦ sSup (F x '' univ), isCompact_univ.continuous_sSup hF⟩
  have hbdd (x : G ⧸ H) : BddAbove (F x '' univ) :=
    (isCompact_univ.image (hF.comp (Continuous.prodMk_right x))).bddAbove
  have hinv (h : H) (x : G ⧸ H) : f ((h : G) • x) = f x := by
    refine congrArg sSup (Set.ext fun r ↦ ⟨?_, ?_⟩)
    · rintro ⟨k, -, rfl⟩
      exact ⟨k * h, mem_univ _, by simp only [F, Subgroup.coe_mul, mul_smul]⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨k * h⁻¹, mem_univ _, by simp only [F, ← mul_smul]; congr 2; simp⟩
  have hzero : f o = 0 := by
    have h1 : F o '' univ = {0} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, mem_univ _, ?_⟩, ?_⟩
      · exact dist_eq_zero.2 ((ho _).2 (Subgroup.one_mem H))
      · rintro _ ⟨h, -, rfl⟩
        exact dist_eq_zero.2 ((ho _).2 h.2)
    exact (congrArg sSup h1).trans (csSup_singleton 0)
  have hpos (x : G ⧸ H) (hx : f x = 0) : x = o := by
    have h1 : F x 1 ≤ f x := le_csSup (hbdd x) ⟨1, mem_univ _, rfl⟩
    have h2 : dist x o ≤ 0 := by simpa [F, hx] using h1
    exact dist_le_zero.1 h2
  refine ⟨f, fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ContinuousMap.ext fun x ↦ ?_⟩⟩
  · have h1 : f (g⁻¹ • o) = 0 := (congrArg (fun u : C(G ⧸ H, ℝ) ↦ u o) hg).trans hzero
    exact inv_mem_iff.1 ((ho _).1 (hpos _ h1))
  · exact hinv ⟨g, hg⟩⁻¹ x

end Continuous

/-- For an infinite compact Hausdorff space `X` the vector space `C(X, ℝ)` is not
finite-dimensional. -/
theorem not_finiteDimensional_continuousMap (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Infinite X] : ¬ FiniteDimensional ℝ C(X, ℝ) := by
  intro h
  let n := Module.finrank ℝ C(X, ℝ)
  let a : Fin (n + 1) ↪ X := Fin.valEmbedding.trans (Infinite.natEmbedding X)
  -- Evaluation at `n + 1` points is surjective, by Tietze's extension theorem.
  let L : C(X, ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun f i := f (a i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have ha : IsClosedEmbedding a :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
      a.injective fun s _ ↦ ((toFinite s).image a).isClosed
  have hL : Function.Surjective L := fun u ↦ by
    obtain ⟨f, hf⟩ := ContinuousMap.exists_extension ha ⟨u, continuous_of_discreteTopology⟩
    exact ⟨f, funext fun i ↦ congrArg (fun v : C(Fin (n + 1), ℝ) ↦ v i) hf⟩
  have h1 := LinearMap.finrank_le_finrank_of_surjective hL
  rw [Module.finrank_fin_fun] at h1
  exact absurd h1 (by omega)

/-- For a closed subgroup `H` of a compact Lie group `G` the space `G/H` is metrizable. -/
theorem metrizableSpace_quotient_of_isFiniteDimRealLieGroup [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : TopologicalSpace.MetrizableSpace (G ⧸ H) := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  let _ := TopologicalSpace.metrizableSpaceMetric G
  have : SecondCountableTopology G := inferInstance
  have : IsClosed (H : Set G) := hH
  infer_instance

end TopComb

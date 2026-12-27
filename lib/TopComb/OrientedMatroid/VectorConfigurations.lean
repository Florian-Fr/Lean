module

public import TopComb.ColorfulCaratheodory.OrientedMatroidVectors
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dependences and values of a vector configuration

Let `v e`, `e ∈ E`, be a finite family of vectors over a field `K`. Two subspaces of `E → K` belong
to it: the linear dependences, and the families of the values `f (v e)` of the linear functionals
`f`. They are orthogonal complements of each other for the standard bilinear form. If `K` is
ordered, then the signs of the values are the covectors of the oriented matroid
`OrientedMatroid.ofVectors K v`, and this module shows that the signs of the dependences are exactly
its vectors. So the oriented matroid of a configuration and its dual are given by the sign vectors
of two orthogonal subspaces.

## Main definitions

* `VectorConfiguration.dependences K v`, `VectorConfiguration.values K v`: the two subspaces.
* `VectorConfiguration.perp U`: the orthogonal complement of a subspace of `E → K`.
* `VectorConfiguration.coordinates U`: the coordinate functionals on a subspace `U` of `E → K`, as a
  vector configuration in the dual space of `U`; its values are `U`.
* `VectorConfiguration.signs U`: the sign vectors of the elements of `U`.
* `OrientedMatroid.ofSubmodule U`: the oriented matroid with the covectors `signs U`.
* `VectorConfiguration.dualConfiguration K v`: the coordinate functionals on the dependences.

## Main results

* `VectorConfiguration.perp_values`, `VectorConfiguration.perp_dependences`: the two subspaces are
  orthogonal complements of each other.
* `OrientedMatroid.vectors_ofVectors`: the vectors are the signs of the dependences.
* `OrientedMatroid.dual_ofSubmodule`, `OrientedMatroid.dual_ofVectors`: the dual of the oriented
  matroid of a subspace is that of the orthogonal complement, and the dual of the oriented matroid
  of `v` is that of the dual configuration.
* `OrientedMatroid.rank_ofVectors`, `OrientedMatroid.rank_ofSubmodule`: the ranks.
* `VectorConfiguration.existsUnique_linearEquiv`: a spanning configuration is determined by its
  values up to a linear isomorphism.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 6.2–6.4.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

noncomputable section

namespace TopComb

open SignVector Module

namespace VectorConfiguration

variable {E K V W : Type*}

section Field

variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (K) in
/-- The families of the values `f (v e)` of the linear functionals `f` on a configuration `v`. -/
def values (v : E → V) : Submodule K (E → K) :=
  LinearMap.range (LinearMap.pi fun e => Dual.eval K V (v e))

theorem mem_values {v : E → V} {x : E → K} :
    x ∈ values K v ↔ ∃ f : V →ₗ[K] K, ∀ e, f (v e) = x e := by
  simp only [values, LinearMap.mem_range, funext_iff]
  rfl

theorem apply_mem_values (v : E → V) (f : V →ₗ[K] K) : (fun e => f (v e)) ∈ values K v :=
  mem_values.2 ⟨f, fun _ => rfl⟩

/-- The values of the image of a configuration are values of the configuration. -/
theorem values_comp_le (v : E → V) (L : V →ₗ[K] W) : values K (L ∘ v) ≤ values K v := by
  intro x hx
  obtain ⟨f, hf⟩ := mem_values.1 hx
  exact mem_values.2 ⟨f ∘ₗ L, hf⟩

/-- An injective linear map does not change the values. -/
theorem values_comp (v : E → V) {L : V →ₗ[K] W} (hL : Function.Injective L) :
    values K (L ∘ v) = values K v := by
  refine le_antisymm (values_comp_le v L) fun x hx => ?_
  obtain ⟨f, hf⟩ := mem_values.1 hx
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  exact mem_values.2 ⟨f ∘ₗ g, fun e => (congrArg f (LinearMap.congr_fun hg (v e))).trans (hf e)⟩

/-- The coordinate functionals on a subspace `U` of `E → K`, as a family of vectors in the dual
space of `U`. -/
def coordinates (U : Submodule K (E → K)) (e : E) : Dual K U := LinearMap.proj e ∘ₗ U.subtype

@[simp]
theorem coordinates_apply (U : Submodule K (E → K)) (e : E) (u : U) :
    coordinates U e u = (u : E → K) e := rfl

/-- The values of the coordinate functionals on `U` are the elements of `U`. -/
@[simp]
theorem values_coordinates [Finite E] (U : Submodule K (E → K)) : values K (coordinates U) = U := by
  ext x
  rw [mem_values]
  constructor
  · rintro ⟨f, hf⟩
    have h : (((evalEquiv K U).symm f : U) : E → K) = x := funext fun e => by
      rw [← hf, ← coordinates_apply, apply_evalEquiv_symm_apply]
    exact h ▸ ((evalEquiv K U).symm f).2
  · exact fun hx => ⟨Dual.eval K U ⟨x, hx⟩, fun e => rfl⟩

/-- The coordinate functionals span the dual space. -/
theorem span_coordinates [Finite E] (U : Submodule K (E → K)) :
    Submodule.span K (Set.range (coordinates U)) = ⊤ := by
  have h := Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := Submodule.span K (Set.range (coordinates U)))
  rw [← h, Submodule.dualAnnihilator_eq_top_iff, eq_bot_iff]
  intro u hu
  rw [Submodule.mem_dualCoannihilator] at hu
  exact Subtype.ext (funext fun e => hu _ (Submodule.subset_span ⟨e, rfl⟩))

section Fintype

variable [Fintype E]

variable (K) in
/-- The linear dependences of a vector configuration `v`: the coefficients `c` with
`∑ e, c e • v e = 0`. -/
def dependences (v : E → V) : Submodule K (E → K) := LinearMap.ker (Fintype.linearCombination K v)

theorem mem_dependences {v : E → V} {c : E → K} : c ∈ dependences K v ↔ ∑ e, c e • v e = 0 := by
  rw [dependences, LinearMap.mem_ker, Fintype.linearCombination_apply]

/-- An injective linear map does not change the dependences. -/
theorem dependences_comp (v : E → V) {L : V →ₗ[K] W} (hL : Function.Injective L) :
    dependences K (L ∘ v) = dependences K v := by
  ext c
  rw [mem_dependences, mem_dependences, ← hL.eq_iff, map_sum, map_zero]
  simp only [Function.comp_apply, map_smul]

/-- The orthogonal complement of a subspace of `E → K` for the standard bilinear form. -/
def perp (U : Submodule K (E → K)) : Submodule K (E → K) where
  carrier := {c | ∀ u ∈ U, c ⬝ᵥ u = 0}
  zero_mem' := fun _ _ => zero_dotProduct _
  add_mem' := fun ha hb u hu => by rw [add_dotProduct, ha u hu, hb u hu, add_zero]
  smul_mem' := fun a c hc u hu => by rw [smul_dotProduct, hc u hu, smul_zero]

theorem mem_perp {U : Submodule K (E → K)} {c : E → K} : c ∈ perp U ↔ ∀ u ∈ U, c ⬝ᵥ u = 0 := Iff.rfl

/-- The dependences of the coordinate functionals on `U` are the orthogonal complement of `U`. -/
@[simp]
theorem dependences_coordinates (U : Submodule K (E → K)) :
    dependences K (coordinates U) = perp U := by
  ext c
  rw [mem_dependences, mem_perp, LinearMap.ext_iff, Subtype.forall]
  refine forall₂_congr fun u hu => ?_
  rw [LinearMap.sum_apply]
  rfl

/-- **The dependences are the orthogonal complement of the values** (G. M. Ziegler, *Lectures on
Polytopes*, Proposition 6.4). -/
@[simp]
theorem perp_values (v : E → V) : perp (values K v) = dependences K v := by
  ext c
  rw [mem_perp, mem_dependences, ← Module.forall_dual_apply_eq_zero_iff K]
  have h : ∀ f : V →ₗ[K] K, c ⬝ᵥ (fun e => f (v e)) = f (∑ e, c e • v e) := fun f => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul]
  constructor
  · intro hc f
    rw [← h]
    exact hc _ (apply_mem_values v f)
  · intro hc x hx
    obtain ⟨f, hf⟩ := mem_values.1 hx
    rw [← funext hf, h]
    exact hc f

/-- **The values are the orthogonal complement of the dependences** (G. M. Ziegler, *Lectures on
Polytopes*, Proposition 6.4). -/
@[simp]
theorem perp_dependences (v : E → V) : perp (dependences K v) = values K v := by
  classical
  ext x
  constructor
  · intro hx
    let ψ : (E → K) →ₗ[K] K := Fintype.linearCombination K x
    have hψ : ψ ∈ (LinearMap.ker (Fintype.linearCombination K v)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro c hc
      have h := hx c hc
      rw [dotProduct_comm] at h
      rw [Fintype.linearCombination_apply]
      exact h
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.mem_range] at hψ
    obtain ⟨f, hf⟩ := hψ
    refine mem_values.2 ⟨f, fun e => ?_⟩
    have h := LinearMap.congr_fun hf (Pi.single e 1)
    rw [LinearMap.dualMap_apply, Fintype.linearCombination_apply_single, one_smul,
      Fintype.linearCombination_apply_single, one_smul] at h
    exact h
  · intro hx c hc
    rw [dotProduct_comm]
    exact mem_perp.1 (by rwa [perp_values]) x hx

@[simp]
theorem perp_perp (U : Submodule K (E → K)) : perp (perp U) = U := by
  conv_lhs => rw [← values_coordinates U, perp_values, perp_dependences, values_coordinates]

theorem perp_injective : Function.Injective (perp : Submodule K (E → K) → _) :=
  Function.LeftInverse.injective perp_perp

/-- Two configurations have the same values if and only if they have the same dependences. -/
theorem values_eq_iff_dependences_eq {v : E → V} {w : E → W} :
    values K v = values K w ↔ dependences K v = dependences K w := by
  rw [← perp_values, ← perp_values, perp_injective.eq_iff]

/-- One configuration has as its dependences the values of a second one if and only if the values of
the first are the dependences of the second. -/
theorem dependences_eq_values_iff {v : E → V} {w : E → W} :
    dependences K v = values K w ↔ values K v = dependences K w := by
  rw [← perp_values, ← perp_values, ← perp_injective.eq_iff, perp_perp]

/-- The dimension of the space of the dependences. -/
theorem finrank_dependences_add (v : E → V) :
    finrank K (dependences K v) + finrank K (Submodule.span K (Set.range v)) = Fintype.card E := by
  have h := (Fintype.linearCombination K v).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_fintype_fun_eq_card] at h
  rw [add_comm]
  exact h

end Fintype

/-- **Uniqueness of a configuration with given values** (G. M. Ziegler, *Lectures on Polytopes*,
Theorem 6.14): if two spanning configurations have the same values, then exactly one linear
isomorphism carries one to the other. -/
theorem existsUnique_linearEquiv [Finite E] {v : E → V} {w : E → W}
    (hv : Submodule.span K (Set.range v) = ⊤) (hw : Submodule.span K (Set.range w) = ⊤)
    (h : values K v = values K w) : ∃! L : V ≃ₗ[K] W, ∀ e, L (v e) = w e := by
  have := Fintype.ofFinite E
  have hker : LinearMap.ker (Fintype.linearCombination K v) =
      LinearMap.ker (Fintype.linearCombination K w) := values_eq_iff_dependences_eq.1 h
  have hv' : Function.Surjective (Fintype.linearCombination K v) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  have hw' : Function.Surjective (Fintype.linearCombination K w) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hw]
  let L : V ≃ₗ[K] W := ((Fintype.linearCombination K v).quotKerEquivOfSurjective hv').symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      ((Fintype.linearCombination K w).quotKerEquivOfSurjective hw'))
  have hL : ∀ c, L (Fintype.linearCombination K v c) = Fintype.linearCombination K w c := by
    intro c
    have h1 : ((Fintype.linearCombination K v).quotKerEquivOfSurjective hv').symm
        (Fintype.linearCombination K v c) = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change ((Fintype.linearCombination K w).quotKerEquivOfSurjective hw')
      ((Submodule.quotEquivOfEq _ _ hker) (((Fintype.linearCombination K v).quotKerEquivOfSurjective
        hv').symm (Fintype.linearCombination K v c))) = _
    rw [h1]
    rfl
  classical
  refine ⟨L, fun e => ?_, fun L' hL' => ?_⟩
  · have := hL (Pi.single e 1)
    simpa only [Fintype.linearCombination_apply_single, one_smul] using this
  · refine LinearEquiv.toLinearMap_injective (LinearMap.ext_on hv ?_)
    rintro _ ⟨e, rfl⟩
    have := hL (Pi.single e 1)
    simp only [Fintype.linearCombination_apply_single, one_smul] at this
    exact (hL' e).trans this.symm

variable (K) in
/-- **The dual configuration** of a finite vector configuration `v`: the coordinate functionals on
the space of the linear dependences of `v`. -/
def dualConfiguration [Fintype E] (v : E → V) (e : E) : Dual K (dependences K v) :=
  coordinates (dependences K v) e

@[simp]
theorem dualConfiguration_apply [Fintype E] (v : E → V) (e : E) (c : dependences K v) :
    dualConfiguration K v e c = (c : E → K) e := rfl

/-- The values of the dual configuration are the dependences of the configuration. -/
@[simp]
theorem values_dualConfiguration [Fintype E] (v : E → V) :
    values K (dualConfiguration K v) = dependences K v := values_coordinates _

/-- The dependences of the dual configuration are the values of the configuration. -/
@[simp]
theorem dependences_dualConfiguration [Fintype E] (v : E → V) :
    dependences K (dualConfiguration K v) = values K v :=
  (dependences_coordinates _).trans (perp_dependences v)

theorem span_dualConfiguration [Fintype E] (v : E → V) :
    Submodule.span K (Set.range (dualConfiguration K v)) = ⊤ := span_coordinates _

end Field

section Ordered

variable [Field K] [LinearOrder K]

/-- The sign vectors of the elements of a subspace of `E → K`. -/
def signs (U : Submodule K (E → K)) : Set (E → SignType) :=
  {X | ∃ u ∈ U, ∀ e, SignType.sign (u e) = X e}

theorem mem_signs {U : Submodule K (E → K)} {X : E → SignType} :
    X ∈ signs U ↔ ∃ u ∈ U, ∀ e, SignType.sign (u e) = X e := Iff.rfl

theorem sign_mem_signs {U : Submodule K (E → K)} {u : E → K} (hu : u ∈ U) :
    (fun e => SignType.sign (u e)) ∈ signs U := ⟨u, hu, fun _ => rfl⟩

end Ordered

end VectorConfiguration

namespace OrientedMatroid

open VectorConfiguration

variable {E K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {X : E → SignType}

/-- The covectors of a configuration are the signs of its values. -/
theorem covectors_ofVectors [Finite E] (v : E → V) :
    (ofVectors K v).covectors = signs (values K v) := by
  ext X
  rw [mem_covectors_ofVectors, mem_signs]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, apply_mem_values v f, hf⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨f, hf⟩ := mem_values.1 hu
    exact ⟨f, fun e => by rw [hf, h]⟩

/-- Configurations with the same values have the same oriented matroid. -/
theorem ofVectors_congr [Finite E] {W : Type*} [AddCommGroup W] [Module K W] {v : E → V} {w : E → W}
    (h : values K v = values K w) : ofVectors K v = ofVectors K w :=
  OrientedMatroid.ext (by rw [covectors_ofVectors, covectors_ofVectors, h])

/-- The oriented matroid of a subspace `U` of `E → K`: its covectors are the sign vectors of the
elements of `U`. -/
def ofSubmodule [Finite E] (U : Submodule K (E → K)) : OrientedMatroid E :=
  ofVectors K (coordinates U)

/-- **The sign vectors of a subspace are the covectors of an oriented matroid** (G. M. Ziegler,
*Lectures on Polytopes*, Proposition 7.22). -/
@[simp]
theorem covectors_ofSubmodule [Finite E] (U : Submodule K (E → K)) :
    (ofSubmodule U).covectors = signs U := by
  rw [ofSubmodule, covectors_ofVectors, values_coordinates]

theorem ofVectors_eq_ofSubmodule [Finite E] (v : E → V) :
    ofVectors K v = ofSubmodule (values K v) :=
  ofVectors_congr (values_coordinates _).symm

/-- Positive factors do not change the oriented matroid of a configuration. -/
theorem ofVectors_smul [Finite E] (v : E → V) {c : E → K} (hc : ∀ e, 0 < c e) :
    ofVectors K (fun e => c e • v e) = ofVectors K v := by
  ext X
  simp only [mem_covectors_ofVectors, map_smul, smul_eq_mul, sign_mul, sign_pos (hc _), one_mul]

/-- **The vectors of the oriented matroid of a configuration are the signs of its linear
dependences.** -/
theorem vectors_ofVectors [Fintype E] (v : E → V) :
    (ofVectors K v).vectors = signs (dependences K v) := by
  refine Set.Subset.antisymm (fun Y hY => ?_) ?_
  · have h0 : 0 ∈ signs (dependences K v) := covectors_ofSubmodule (dependences K v) ▸
      (ofSubmodule (dependences K v)).zero_mem
    have hc : ∀ {X Y}, X ∈ signs (dependences K v) → Y ∈ signs (dependences K v) →
        X ∘ₛ Y ∈ signs (dependences K v) := by
      rw [← covectors_ofSubmodule]
      exact (ofSubmodule (dependences K v)).comp_mem
    obtain ⟨Z, hZ, h⟩ := exists_mem_eqOn h0 hc (X := Y) Set.finite_univ fun f _ hf => by
      obtain ⟨C, hC, h1, h2⟩ := exists_circuit_conforms hY hf
      obtain ⟨c, hc, h3⟩ := exists_sum_eq_zero_of_mem_circuits hC
      exact ⟨C, ⟨c, mem_dependences.2 h3, hc⟩, h2, fun g _ => or_iff_not_imp_left.2 (h1 g)⟩
    rwa [← show Z = Y from funext fun e => h e trivial]
  · rintro Y ⟨c, hc, hY⟩
    rw [← funext hY]
    exact sign_mem_vectors_ofVectors (mem_dependences.1 hc)

theorem mem_vectors_ofVectors [Fintype E] {v : E → V} :
    X ∈ (ofVectors K v).vectors ↔
      ∃ c : E → K, ∑ e, c e • v e = 0 ∧ ∀ e, SignType.sign (c e) = X e := by
  rw [vectors_ofVectors, mem_signs]
  simp only [mem_dependences]

/-- **Orthogonal subspaces have dual oriented matroids** (G. M. Ziegler, *Lectures on Polytopes*,
Proposition 6.8 and Definition 6.10). -/
theorem dual_ofSubmodule [Fintype E] (U : Submodule K (E → K)) :
    (ofSubmodule U).dual = ofSubmodule (perp U) :=
  OrientedMatroid.ext (by
    rw [covectors_dual, covectors_ofSubmodule, ofSubmodule, vectors_ofVectors,
      dependences_coordinates])

/-- A configuration `w` whose values are the dependences of `v` has the dual oriented matroid. -/
theorem dual_ofVectors_eq [Fintype E] {W : Type*} [AddCommGroup W] [Module K W] {v : E → V}
    {w : E → W} (h : values K w = dependences K v) : (ofVectors K v).dual = ofVectors K w :=
  OrientedMatroid.ext (by rw [covectors_dual, vectors_ofVectors, covectors_ofVectors, h])

/-- **The oriented matroid of the dual configuration is the dual oriented matroid** (G. M. Ziegler,
*Lectures on Polytopes*, Corollary 6.15). -/
theorem dual_ofVectors [Fintype E] (v : E → V) :
    (ofVectors K v).dual = ofVectors K (dualConfiguration K v) :=
  dual_ofVectors_eq (values_dualConfiguration v)

/-- **The sign vectors of the orthogonal complement** (G. M. Ziegler, *Lectures on Polytopes*,
Proposition 6.8). -/
theorem orthogonal_signs [Fintype E] (U : Submodule K (E → K)) :
    orthogonal (signs U) = signs (perp U) := by
  rw [← covectors_ofSubmodule, ← covectors_ofSubmodule, ← dual_ofSubmodule]
  rfl

/-- **The rank of the oriented matroid of a configuration** is the dimension of the span. -/
theorem rank_ofVectors [Finite E] (v : E → V) :
    (ofVectors K v).rank = finrank K (Submodule.span K (Set.range v)) := by
  obtain ⟨I, hI⟩ := (ofVectors K v).toMatroid.exists_isBase
  have h1 : LinearIndepOn K v I := indep_toMatroid_ofVectors.1 hI.indep
  have := Fintype.ofFinite I
  have hspan : Submodule.span K (Set.range v) = Submodule.span K (v '' I) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_subset_range v I))
    rintro _ ⟨e, rfl⟩
    by_contra he
    have heI : e ∉ I := fun h => he (Submodule.subset_span ⟨e, h, rfl⟩)
    have h2 : LinearIndepOn K v (insert e I) := h1.insert he
    exact heI (hI.eq_of_subset_indep (indep_toMatroid_ofVectors.2 h2) (Set.subset_insert e I) ▸
      Set.mem_insert e I)
  have h2 : finrank K (Submodule.span K (v '' I)) = Fintype.card I := by
    rw [Set.image_eq_range]
    exact finrank_span_eq_card h1
  have h3 := hI.encard_eq_eRank
  rw [← coe_rank, Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at h3
  rw [hspan, h2]
  exact_mod_cast h3.symm

/-- **The rank of the oriented matroid of a subspace** is its dimension (G. M. Ziegler, *Lectures on
Polytopes*, Proposition 7.22). -/
@[simp]
theorem rank_ofSubmodule [Finite E] (U : Submodule K (E → K)) :
    (ofSubmodule U).rank = finrank K U := by
  rw [ofSubmodule, rank_ofVectors, span_coordinates, finrank_top, Subspace.dual_finrank_eq]

/-- The dimension of the space of the values of a configuration is the dimension of its span. -/
theorem _root_.TopComb.VectorConfiguration.finrank_values [Finite E] (v : E → V) :
    finrank K (values K v) = finrank K (Submodule.span K (Set.range v)) := by
  rw [← rank_ofSubmodule, ← ofVectors_eq_ofSubmodule, rank_ofVectors]

end OrientedMatroid

end TopComb

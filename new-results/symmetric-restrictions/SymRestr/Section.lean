module

public import SymRestr.ConvexForms
public import SymRestr.GenericForms
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The section of a tuple of forms

Let `G` be a group of linear isometries of a Euclidean space `U`. The class of `P ∘ X` modulo the
`G`-invariant forms, for a form `P` on `E` and a linear isometry `X : U → E`, is the value at `X` of
the section (2.1) of the manuscript. There the orthogonal complement of the invariant forms is used
in place of the quotient.

* `SymRestr.invariantForms G d`: the space of the `G`-invariant forms of degree `d` on `U`;
* `SymRestr.formSection G P`: the section; it vanishes at `X` if and only if `P ∘ X` is
  `G`-invariant (`SymRestr.formSection_eq_zero_iff`), and it is equivariant under the normalizer
  of `G` (`SymRestr.formSection_comp`);
* `SymRestr.lemma_2_1_ii`: if the rank exceeds the dimension of the base, then the tuples of forms
  without a common `G`-symmetric restriction form an open dense set;
* `SymRestr.exists_smoothConvexBodies`: a dense set of tuples of forms of even degrees contains
  tuples arbitrarily close to powers of the norm, whose sublevel sets are smooth strictly convex
  bodies.
-/

@[expose] public section

noncomputable section

open Set Topology Module NormedSpace

namespace SymRestr

/-- The codimension of a product of subspaces is the sum of the codimensions. -/
theorem finrank_pi_add_sum_quotient {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    (K : ∀ i, Submodule ℝ (A i)) :
    finrank ℝ (Submodule.pi univ K) + ∑ i, finrank ℝ (A i ⧸ K i) = finrank ℝ (∀ i, A i) := by
  let Φ : (∀ i, A i) →ₗ[ℝ] ∀ i, A i ⧸ K i := LinearMap.pi fun i => (K i).mkQ ∘ₗ LinearMap.proj i
  have hΦ : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun z => by
    choose Q hQ using fun i => (K i).mkQ_surjective (z i)
    exact ⟨Q, funext hQ⟩
  have hker : LinearMap.ker Φ = Submodule.pi univ K := by
    ext Q
    rw [LinearMap.mem_ker, Submodule.mem_pi, funext_iff]
    exact forall_congr' fun i => (Submodule.Quotient.mk_eq_zero _).trans (by simp)
  have h := Φ.finrank_range_add_finrank_ker
  rw [hΦ, finrank_top, hker, finrank_pi_fintype, add_comm] at h
  exact h

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- The space of the `G`-invariant forms of degree `d` on `U`. -/
def invariantForms (G : Subgroup (U ≃ₗᵢ[ℝ] U)) (d : ℕ) : Submodule ℝ (Form U d) where
  carrier := {Q | IsInvariant G Q}
  add_mem' hQ hR g hg y := congrArg₂ (· + ·) (hQ g hg y) (hR g hg y)
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hQ g hg y := congrArg (c * ·) (hQ g hg y)

theorem mem_invariantForms {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {Q : Form U d} :
    Q ∈ invariantForms G d ↔ IsInvariant G Q := Iff.rfl

/-- Composition with an element of the normalizer of `G` preserves the `G`-invariant forms. -/
theorem IsInvariant.comp_normalizer {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {Q : Form U d}
    (hQ : IsInvariant G Q) {h : U ≃ₗᵢ[ℝ] U} (hh : h ∈ Subgroup.normalizer (G : Set (U ≃ₗᵢ[ℝ] U))) :
    IsInvariant G (Q.comp h.toLinearIsometry.toContinuousLinearMap) := fun g hg y => by
  have h1 := hQ (h * g * h⁻¹) ((Subgroup.mem_normalizer_iff.1 hh g).1 hg) (h y)
  refine Eq.trans ?_ h1
  change Q (h (g y)) = Q (h (g (h.symm (h y))))
  rw [h.symm_apply_apply]

/-- The section (2.1) of a form `P` on `E`: the class of `P ∘ X` modulo the `G`-invariant forms. -/
def formSection (G : Subgroup (U ≃ₗᵢ[ℝ] U)) (P : Form E d) (X : U →ₗᵢ[ℝ] E) :
    Form U d ⧸ invariantForms G d :=
  (invariantForms G d).mkQ (P.comp X.toContinuousLinearMap)

theorem formSection_eq_zero_iff {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {P : Form E d} {X : U →ₗᵢ[ℝ] E} :
    formSection G P X = 0 ↔ IsInvariant G (P.comp X.toContinuousLinearMap) :=
  Submodule.Quotient.mk_eq_zero _

/-- The action `Q ↦ Q ∘ h` of the normalizer of `G` on the forms modulo the invariant forms. -/
def compQuotient (G : Subgroup (U ≃ₗᵢ[ℝ] U)) (d : ℕ) (h : U ≃ₗᵢ[ℝ] U)
    (hh : h ∈ Subgroup.normalizer (G : Set (U ≃ₗᵢ[ℝ] U))) :
    (Form U d ⧸ invariantForms G d) →ₗ[ℝ] Form U d ⧸ invariantForms G d :=
  (invariantForms G d).mapQ _ (Form.compₗ h.toLinearIsometry.toContinuousLinearMap)
    fun _ hQ => IsInvariant.comp_normalizer hQ hh

/-- The section is equivariant: `s_P(X ∘ h) = s_P(X) ∘ h` for `h` in the normalizer of `G`. -/
theorem formSection_comp (G : Subgroup (U ≃ₗᵢ[ℝ] U)) (P : Form E d) (X : U →ₗᵢ[ℝ] E)
    {h : U ≃ₗᵢ[ℝ] U} (hh : h ∈ Subgroup.normalizer (G : Set (U ≃ₗᵢ[ℝ] U))) :
    formSection G P (X.comp h.toLinearIsometry) = compQuotient G d h hh (formSection G P X) := rfl

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]

local notation "𝔬(" V ")" => skewAdjoint.submodule ℝ (V →L[ℝ] V)

/-- **Lemma 2.1(ii).** Let `𝔥` be a linear space of skew operators on `U` whose exponentials lie in
the normalizer of `G`, for example the Lie algebra of a closed group `H` that contains `G` as a
normal subgroup. The rank of the bundle is the dimension of the space of the tuples of forms modulo
the invariant ones, and the dimension of the space of isometries modulo `H` is
`kn - k(k+1)/2 - dim 𝔥`. If the rank is larger, then the tuples of forms of degrees `d₁, …, dₘ` on
`E` without a common `G`-symmetric restriction form an open dense set. -/
theorem lemma_2_1_ii {m : ℕ} {d : Fin m → ℕ} (G : Subgroup (U ≃ₗᵢ[ℝ] U))
    {𝔥 : Submodule ℝ (U →L[ℝ] U)} (h𝔥 : 𝔥 ≤ 𝔬(U))
    (hexp : ∀ A ∈ 𝔥, ∃ h ∈ Subgroup.normalizer (G : Set (U ≃ₗᵢ[ℝ] U)), ∀ y, h y = exp A y)
    (hdim : finrank ℝ U * finrank ℝ E < ∑ i, finrank ℝ (Form U (d i) ⧸ invariantForms G (d i)) +
      finrank ℝ 𝔥 + finrank ℝ U * (finrank ℝ U + 1) / 2) :
    IsOpen {P : ∀ i, Form E (d i) | ¬HasCommonRestriction G P} ∧
      Dense {P : ∀ i, Form E (d i) | ¬HasCommonRestriction G P} := by
  let K : Submodule ℝ (∀ i, Form U (d i)) := Submodule.pi univ fun i => invariantForms G (d i)
  have hK {Q : ∀ i, Form U (d i)} : Q ∈ K ↔ ∀ i, IsInvariant G (Q i) := by
    simp [K, Submodule.mem_pi, mem_invariantForms]
  have h1 : finrank ℝ K + ∑ i, finrank ℝ (Form U (d i) ⧸ invariantForms G (d i)) =
      finrank ℝ (∀ i, Form U (d i)) := by
    exact finrank_pi_add_sum_quotient fun i => invariantForms G (d i)
  have h := isOpen_dense_no_restriction (E := E) K h𝔥 (fun A hA Q hQ => hK.2 fun i => by
    obtain ⟨h, hh, hA⟩ := hexp A hA
    have h2 := (hK.1 hQ i).comp_normalizer hh
    convert h2 using 1
    exact Form.ext fun y => congrArg (Q i) (hA y).symm) (by omega)
  simp only [hK] at h
  exact h

/-- Let `D` be a dense set of tuples of forms of even degrees `2r₁, …, 2rₘ`. Then every neighborhood
of `(|y|^{2r₁}, …, |y|^{2rₘ})` contains a tuple in `D` for which all sublevel sets `{Pᵢ ≤ 1}` are
smooth strictly convex bodies. -/
theorem exists_smoothConvexBodies {m : ℕ} {r : Fin m → ℕ} (hr : ∀ i, r i ≠ 0)
    {D : Set (∀ i, Form E (2 * r i))} (hD : Dense D) {N : Set (∀ i, Form E (2 * r i))}
    (hN : N ∈ 𝓝 fun i => roundForm E (r i)) :
    ∃ P ∈ D, P ∈ N ∧ ∀ i, IsSmoothConvexBody (P i) := by
  have h : ∀ᶠ P in 𝓝 fun i => roundForm E (r i), P ∈ N ∧ ∀ i, IsSmoothConvexBody (P i) := by
    refine Filter.Eventually.and hN (Filter.eventually_all.2 fun i => ?_)
    exact (continuous_apply i).continuousAt.eventually (eventually_isSmoothConvexBody (hr i))
  obtain ⟨P, hP, hPD⟩ := mem_closure_iff_nhds.1 (hD fun i => roundForm E (r i)) _ h
  exact ⟨P, hPD, hP⟩

end SymRestr

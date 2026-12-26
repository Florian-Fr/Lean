module

public import TopComb.GTheorem.Necessity

/-!
# Polytopes from vector configurations

Let `w_i`, `i ∈ S`, be finitely many vectors of a real vector space `E` on which a linear functional
`Q` is positive. The cone spanned by them meets the hyperplane `Q = 1` in the convex hull of the
points `w_i / Q(w_i)`, the polytope `coneSection Q w S`. Its proper faces are given by the linear
functionals that are nonnegative, but not all zero, on the vectors.

* `TopComb.SimplicialPolytopes.IsGenericConfiguration w S`: the vectors `w_i`, `i ∈ S`, on which
  such a functional vanishes are linearly independent.
* `TopComb.SimplicialPolytopes.isSimplicial_coneSection`: then the polytope is simplicial.
* `TopComb.SimplicialPolytopes.finrank_vectorSpan_coneSection`: the dimension of the polytope.
* `TopComb.SimplicialPolytopes.hNumber_boundaryComplex_coneSection`: **recognition of the boundary
  complex**. If each facet of a combinatorial sphere `K` of the right dimension is the set of zeros
  of such a functional, then `K` is isomorphic to the boundary complex of the polytope; in
  particular both have the same `h`-numbers. The proof uses that a combinatorial sphere contains no
  other combinatorial sphere of the same dimension.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex TopComb.Polytope

namespace TopComb.SimplicialPolytopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The section with the hyperplane `Q = 1` of the cone spanned by the vectors `w i`, `i ∈ S`. -/
noncomputable def coneSection (Q : E →ₗ[ℝ] ℝ) (w : ι → E) (S : Finset ι) : Set E :=
  convexHull ℝ ((fun i => (Q (w i))⁻¹ • w i) '' (S : Set ι))

/-- The vectors `w i`, `i ∈ S`, on which a linear functional vanishes that is nonnegative and not
identically zero on them are linearly independent. -/
def IsGenericConfiguration (w : ι → E) (S : Finset ι) : Prop :=
  ∀ l : E →ₗ[ℝ] ℝ, (∀ i ∈ S, 0 ≤ l (w i)) → (∃ i ∈ S, l (w i) ≠ 0) →
    LinearIndepOn ℝ w {i | i ∈ S ∧ l (w i) = 0}

variable {Q : E →ₗ[ℝ] ℝ} {w : ι → E} {S : Finset ι}

theorem isPolytope_coneSection : Convex.IsPolytope (coneSection Q w S) := by
  classical
  exact ⟨S.image fun i => (Q (w i))⁻¹ • w i, by rw [Finset.coe_image]; rfl⟩

theorem mem_coneSection {i : ι} (hi : i ∈ S) : (Q (w i))⁻¹ • w i ∈ coneSection Q w S :=
  subset_convexHull ℝ _ ⟨i, hi, rfl⟩

theorem convex_setOf_le (l : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x | c ≤ l x} :=
  convex_halfSpace_ge l.isLinear c

section

variable (hS : ∀ i ∈ S, 0 < Q (w i))
include hS

theorem map_eq_one_of_mem_coneSection {x : E} (hx : x ∈ coneSection Q w S) : Q x = 1 := by
  have h1 : ∀ i ∈ S, Q ((Q (w i))⁻¹ • w i) = 1 := fun i hi => by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hS i hi).ne']
  have h2 : coneSection Q w S ⊆ {x | Q x = 1} := by
    refine convexHull_min ?_ (convex_hyperplane Q.isLinear 1)
    rintro _ ⟨i, hi, rfl⟩
    exact h1 i hi
  exact h2 hx

theorem nonneg_of_mem_coneSection {l : E →ₗ[ℝ] ℝ} (hl : ∀ i ∈ S, 0 ≤ l (w i)) {x : E}
    (hx : x ∈ coneSection Q w S) : 0 ≤ l x := by
  have h2 : coneSection Q w S ⊆ {x | 0 ≤ l x} := by
    refine convexHull_min ?_ (convex_setOf_le l 0)
    rintro _ ⟨i, hi, rfl⟩
    change 0 ≤ l _
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr (hS i hi)).le (hl i hi)
  exact h2 hx

theorem map_smul_eq_zero_iff (l : E →ₗ[ℝ] ℝ) {i : ι} (hi : i ∈ S) :
    l ((Q (w i))⁻¹ • w i) = 0 ↔ l (w i) = 0 := by
  rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero (hS i hi).ne')]

theorem affineIndependent_normalized {T : Set ι} (hT : T ⊆ S) (h : LinearIndepOn ℝ w T) :
    AffineIndependent ℝ fun i : T => (Q (w i))⁻¹ • w i := by
  have h1 := LinearIndependent.units_smul h fun i : T =>
    Units.mk0 (Q (w i))⁻¹ (inv_ne_zero (hS i (hT i.2)).ne')
  exact h1.affineIndependent

/-- The section of the cone of a generic configuration is a simplicial polytope. -/
theorem isSimplicial_coneSection (hw : IsGenericConfiguration w S) :
    IsSimplicial (coneSection Q w S) := by
  intro G hG hGP
  rcases (coneSection Q w S ∩ G).eq_empty_or_nonempty with he | ⟨x₀, hx₀, hx₀G⟩
  · have : IsEmpty ↥((coneSection Q w S).extremePoints ℝ ∩ G) := by
      refine ⟨fun x => ?_⟩
      exact notMem_empty x.1 (he ▸ ⟨extremePoints_subset x.2.1, x.2.2⟩)
    exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨l, hl⟩ := hG ⟨x₀, hx₀G⟩
  have hmax := (hl ▸ hx₀G :).2
  -- the functional that vanishes on the face
  set f : E →ₗ[ℝ] ℝ := l x₀ • Q - l.toLinearMap with hf
  have hfx : ∀ x ∈ coneSection Q w S, f x = l x₀ - l x := fun x hx => by
    simp [hf, map_eq_one_of_mem_coneSection hS hx]
  have hnonneg : ∀ i ∈ S, 0 ≤ f (w i) := fun i hi => by
    have h1 := hfx _ (mem_coneSection hi)
    have h2 := hmax _ (mem_coneSection (Q := Q) (w := w) hi)
    rw [map_smul, smul_eq_mul] at h1
    have h3 : 0 ≤ (Q (w i))⁻¹ * f (w i) := by rw [h1]; linarith
    exact nonneg_of_mul_nonneg_right h3 (inv_pos.mpr (hS i hi))
  have hne : ∃ i ∈ S, f (w i) ≠ 0 := by
    by_contra h
    push Not at h
    refine hGP ((hG.subset).antisymm fun x hx => ?_)
    have h1 : 0 ≤ (-f) x := nonneg_of_mem_coneSection hS (fun i hi => by
      rw [LinearMap.neg_apply, h i hi, neg_zero]) hx
    rw [LinearMap.neg_apply, hfx x hx] at h1
    rw [hl]
    exact ⟨hx, fun y hy => (hmax y hy).trans (by linarith)⟩
  have hind := affineIndependent_normalized hS (T := {i | i ∈ S ∧ f (w i) = 0})
    (fun i hi => hi.1) (hw f hnonneg hne)
  refine hind.range.mono ?_
  rintro x ⟨hx, hxG⟩
  obtain ⟨i, hi, rfl⟩ := extremePoints_convexHull_subset hx
  refine ⟨⟨i, hi, (map_smul_eq_zero_iff hS f hi).mp ?_⟩, rfl⟩
  have hxP := mem_coneSection (Q := Q) (w := w) hi
  rw [hfx _ hxP]
  rw [hl] at hxG
  exact sub_eq_zero.mpr (le_antisymm (hxG.2 _ hx₀) (hmax _ hxP))

variable [FiniteDimensional ℝ E]

/-- The section of the cone has dimension `dim E - 1` if the vectors span `E`. -/
theorem finrank_vectorSpan_coneSection (hspan : Submodule.span ℝ (w '' S) = ⊤) {d : ℕ}
    (hd : Module.finrank ℝ E = d + 1) :
    Module.finrank ℝ (vectorSpan ℝ (coneSection Q w S)) = d := by
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := finrank_top ℝ E
    rw [← hspan, h, Finset.coe_empty, image_empty, Submodule.span_empty, finrank_bot] at this
    omega
  obtain ⟨i₀, hi₀⟩ := hSne
  set V := vectorSpan ℝ (coneSection Q w S) with hV
  have h1 : V ≤ LinearMap.ker Q := by
    rw [hV, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change Q (x - y) = 0
    rw [map_sub, map_eq_one_of_mem_coneSection hS hx, map_eq_one_of_mem_coneSection hS hy, sub_self]
  have h2 : (⊤ : Submodule ℝ E) ≤ V ⊔ Submodule.span ℝ {w i₀} := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have h3 : (Q (w i))⁻¹ • w i - (Q (w i₀))⁻¹ • w i₀ ∈ V :=
      vsub_mem_vectorSpan ℝ (mem_coneSection hi) (mem_coneSection hi₀)
    have h4 : w i = Q (w i) • ((Q (w i))⁻¹ • w i - (Q (w i₀))⁻¹ • w i₀) +
        (Q (w i) * (Q (w i₀))⁻¹) • w i₀ := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (hS i hi).ne', one_smul, sub_add_cancel]
    rw [h4]
    exact Submodule.add_mem_sup (V.smul_mem _ h3)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h3 := Submodule.finrank_mono h2
  have h4 := Submodule.finrank_add_le_finrank_add_finrank V (Submodule.span ℝ {w i₀})
  have h5 : Module.finrank ℝ (Submodule.span ℝ {w i₀}) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({w i₀} : Set E)
    simpa using this
  have h6 := Submodule.finrank_mono h1
  have h7 := LinearMap.finrank_range_add_finrank_ker Q
  have h8 : Module.finrank ℝ (LinearMap.range Q) = 1 := by
    have : LinearMap.range Q = ⊤ := LinearMap.range_eq_top.mpr
      (LinearMap.surjective fun h => (hS i₀ hi₀).ne' (by rw [h]; rfl))
    rw [this, finrank_top, Module.finrank_self]
  rw [finrank_top] at h3
  omega

/-- The points on a face that is given by a functional are vertices. -/
theorem mem_extremePoints_coneSection (hw : IsGenericConfiguration w S) {l : E →ₗ[ℝ] ℝ}
    (hl : ∀ i ∈ S, 0 ≤ l (w i)) (hne : ∃ i ∈ S, l (w i) ≠ 0) {i : ι} (hi : i ∈ S)
    (h0 : l (w i) = 0) :
    (Q (w i))⁻¹ • w i ∈ (coneSection Q w S).extremePoints ℝ ∩ {x | l x = 0} ∧
      Convex.IsFace (coneSection Q w S) {x ∈ coneSection Q w S | l x = 0} := by
  set P := coneSection Q w S with hP
  have hiP : (Q (w i))⁻¹ • w i ∈ P := mem_coneSection hi
  have hi0 : l ((Q (w i))⁻¹ • w i) = 0 := (map_smul_eq_zero_iff hS l hi).mpr h0
  have hface : Convex.IsFace P {x ∈ P | l x = 0} := by
    refine fun _ => ⟨(-l).toContinuousLinearMap, ?_⟩
    ext x
    simp only [mem_sep_iff, LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply,
      neg_le_neg_iff]
    refine and_congr_right fun hx => ⟨fun h y hy => ?_, fun h => ?_⟩
    · rw [h]
      exact nonneg_of_mem_coneSection hS hl hy
    · exact le_antisymm (hi0 ▸ h _ hiP) (nonneg_of_mem_coneSection hS hl hx)
  refine ⟨⟨?_, hi0⟩, hface⟩
  have h1 := Convex.IsFace.eq_convexHull_extremePoints isPolytope_coneSection hface
  have hind := affineIndependent_normalized hS (T := {i | i ∈ S ∧ l (w i) = 0})
    (fun i hi => hi.1) (hw l hl hne)
  set T : Set {i | i ∈ S ∧ l (w i) = 0} := {j | (Q (w j))⁻¹ • w j ∈ P.extremePoints ℝ}
  have h2 : (Q (w i))⁻¹ • w i ∈
      affineSpan ℝ ((fun j : {i | i ∈ S ∧ l (w i) = 0} => (Q (w j))⁻¹ • w j) '' T) := by
    have h3 : (Q (w i))⁻¹ • w i ∈ {x ∈ P | l x = 0} := ⟨hiP, hi0⟩
    rw [h1] at h3
    refine convexHull_subset_affineSpan _ (convexHull_mono ?_ h3)
    rintro x ⟨hx, -, hx0⟩
    obtain ⟨j, hj, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨⟨j, hj, (map_smul_eq_zero_iff hS l hj).mp hx0⟩, hx, rfl⟩
  exact (hind.mem_affineSpan_iff ⟨i, hi, h0⟩ T).mp h2

/-- **Recognition of the boundary complex.** Let `w` be a generic configuration that spans the space
`E` of dimension `n + 2`, and let `K` be a combinatorial sphere of dimension `n` such that each
facet of `K` is the set of zeros of a functional that is nonnegative and not identically zero on the
vectors. Then the boundary complex of the section of the cone has the `h`-numbers of `K`. -/
theorem hNumber_boundaryComplex_coneSection [DecidableEq ι] (hw : IsGenericConfiguration w S)
    (hspan : Submodule.span ℝ (w '' S) = ⊤) {n : ℕ} (hn : Module.finrank ℝ E = n + 2)
    {K : PreAbstractSimplicialComplex ι} (hK : IsCombinatorialSphere K n)
    (hfacet : ∀ σ ∈ K, σ.card = n + 1 → σ ⊆ S ∧ ∃ l : E →ₗ[ℝ] ℝ, (∀ i ∈ S, 0 ≤ l (w i)) ∧
      (∃ i ∈ S, l (w i) ≠ 0) ∧ ∀ i ∈ S, l (w i) = 0 ↔ i ∈ σ) (m j : ℕ) :
    (boundaryComplex (coneSection Q w S)).hNumber m j = K.hNumber m j := by
  classical
  set P := coneSection Q w S with hP
  have hpure : K.IsPure n := (isWeakPseudomanifold_iff.mp
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).1).1
  have hface : ∀ σ ∈ K, σ ⊆ S ∧ ∃ l : E →ₗ[ℝ] ℝ, (∀ i ∈ S, 0 ≤ l (w i)) ∧
      (∃ i ∈ S, l (w i) ≠ 0) ∧ ∀ i ∈ σ, l (w i) = 0 := by
    intro σ hσ
    obtain ⟨τ, hτ, hστ, hc⟩ := hpure.exists_coface hσ
    obtain ⟨h1, l, h2, h3, h4⟩ := hfacet τ hτ hc
    exact ⟨hστ.trans h1, l, h2, h3, fun i hi => (h4 i (h1 (hστ hi))).mpr (hστ hi)⟩
  -- the complex `K` on its set of vertices
  let κ := {a : ι // ({a} : Finset ι) ∈ K}
  let f : κ ↪ ι := Function.Embedding.subtype _
  let L : PreAbstractSimplicialComplex κ := (PreCx.toCx K).toPreAbstractSimplicialComplex
  have hL : L.map f = K := PreCx.toCx_map K
  let g : κ → E := fun a => (Q (w a.1))⁻¹ • w a.1
  have hg : Function.Injective g := by
    intro a b hab
    obtain ⟨τ, hτ, haτ, hc⟩ := hpure.exists_coface a.2
    obtain ⟨h1, l, h2, h3, h4⟩ := hfacet τ hτ hc
    have ha := h1 (haτ (Finset.mem_singleton_self _))
    have hb := (hface _ b.2).1 (Finset.mem_singleton_self _)
    have h5 := (h4 _ ha).mpr (haτ (Finset.mem_singleton_self _))
    have h6 : l (w b.1) = 0 := by
      refine (map_smul_eq_zero_iff hS l hb).mp ?_
      change l (g b) = 0
      rw [← hab]
      exact (map_smul_eq_zero_iff hS l ha).mpr h5
    have hind := affineIndependent_normalized hS (T := {i | i ∈ S ∧ l (w i) = 0})
      (fun i hi => hi.1) (hw l h2 h3)
    have := hind.injective (a₁ := ⟨a.1, ha, h5⟩) (a₂ := ⟨b.1, hb, h6⟩) hab
    exact Subtype.ext (Subtype.mk.inj this)
  have hsphere : IsCombinatorialSphere (L.map g) n :=
    (IsCombinatorialSphere.of_map f.injective (hL.symm ▸ hK)).map g hg
  have hle : L.map g ≤ boundaryComplex P := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
    obtain ⟨h1, l, h2, h3, h4⟩ := hface _ (PreCx.mem_toCx K |>.mp hτ)
    have h5 : ∀ a ∈ τ, a.1 ∈ τ.map f := fun a ha => Finset.mem_map_of_mem f ha
    have h6 := fun a ha => mem_extremePoints_coneSection hS hw h2 h3 (h1 (h5 a ha)) (h4 _ (h5 a ha))
    have hne : τ.Nonempty := (L.isRelLowerSet_faces hτ).1
    obtain ⟨a₀, ha₀⟩ := hne
    refine mem_boundaryComplex.mpr ⟨⟨g a₀, Finset.mem_image_of_mem g ha₀⟩, ?_, _, (h6 a₀ ha₀).2,
      fun h => ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact (h6 a ha).1.1
    · obtain ⟨i, hi, hi0⟩ := h3
      have : (Q (w i))⁻¹ • w i ∈ {x ∈ P | l x = 0} := h.symm ▸ mem_coneSection hi
      exact hi0 ((map_smul_eq_zero_iff hS l hi).mp this.2)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨mem_coneSection (h1 (h5 a ha)), (h6 a ha).1.2⟩
  have hP' := isCombinatorialSphere_boundaryComplex (isPolytope_coneSection (Q := Q) (w := w)
    (S := S)) (isSimplicial_coneSection hS hw) (Nat.succ_le_succ (Nat.zero_le n))
    (finrank_vectorSpan_coneSection hS hspan hn)
  have heq := eq_of_le_of_isCombinatorialSphere hle hsphere hP'
  rw [← heq, ← hL]
  exact (FaceNumbers.hNumber_map L ⟨g, hg⟩ m j).trans (FaceNumbers.hNumber_map L f m j).symm

end

end TopComb.SimplicialPolytopes

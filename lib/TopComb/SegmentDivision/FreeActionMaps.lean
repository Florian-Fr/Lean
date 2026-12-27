module

public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import TopComb.Index.FreeActionJoin
public import TopComb.SegmentDivision.Basic

/-!
# Equivariant maps of free spaces to spheres and off the diagonal of `ℝ^n`

Let a finite group `G` act on a sphere such that some equivariant self-map has degree zero. Then
every compact Hausdorff space with a free action of `G` has an equivariant map to the sphere. For
the symmetric group `𝔖_n` and the boundary of the simplex with the permutation action this gives
equivariant maps to `ℝ^n` whose values avoid the diagonal `{(u, …, u)}`.

* `TopComb.nullhomotopic_of_sphereDegree_eq_zero`: a self-map of degree zero of the unit sphere of a
  normed space of finite dimension is null-homotopic, in all dimensions `≥ 1` of the space;
* `TopComb.exists_equivariant_map_sphere_of_sphereDegree_eq_zero`: the statement for spheres,
  Lemma 5.2 of S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*,
  arXiv:1907.11183;
* `TopComb.SegmentDivision.exists_equivariant_map_forall_not_diagonal_of_nullhomotopic`: if some
  equivariant self-map of the boundary of the simplex `Δ^{n-1}` is null-homotopic, then every
  compact Hausdorff space with a free action of `𝔖_n` has an equivariant map to `ℝ^n` that avoids
  the diagonal. This is the reduction in the proof of Theorem 5.1 of arXiv:1907.11183, for all `n`.

The paper identifies the boundary of the simplex with the unit sphere of the orthogonal complement
of the diagonal. Here the maps to the boundary of the simplex are used directly: a point of the
boundary has a zero coordinate and the sum of its coordinates is `1`, so it is not on the diagonal.
-/

@[expose] public section

noncomputable section

open Metric

namespace TopComb

section Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A continuous self-map of degree zero of the unit sphere of a normed space of finite dimension
`≥ 1` is null-homotopic. In dimension at least two this is a case of the Hopf theorem. In dimension
one the sphere has two points, and the maps of degree zero are the two constant maps. -/
theorem nullhomotopic_of_sphereDegree_eq_zero {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : f.sphereDegree = 0) : f.Nullhomotopic := by
  rcases Nat.lt_or_ge (Module.finrank ℝ E) 2 with h | h
  · have hE : Module.finrank ℝ E = 1 := by
      have := Module.finrank_pos (R := ℝ) (M := E)
      omega
    obtain ⟨p₀, hp₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
    let p : sphere (0 : E) 1 := ⟨p₀, hp₀⟩
    have hpair (y : sphere (0 : E) 1) : y = p ∨ y = -p := by
      rcases (TauCeti.sphere_eq_pair_of_finrank_eq_one hE p.2).subset y.2 with hy | hy
      · exact Or.inl (Subtype.ext hy)
      · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hy))
    have hinv : f (-p) = f p := by
      by_contra hne
      have hff : f.comp f = ContinuousMap.id _ := by
        ext x : 1
        rcases hpair (f p) with hfp | hfp <;> rcases hpair (f (-p)) with hfm | hfm <;>
          rcases hpair x with rfl | rfl <;> simp_all
      have h1 := congrArg ContinuousMap.sphereDegree hff
      simp [hf] at h1
    refine ⟨f p, ?_⟩
    have hc : f = ContinuousMap.const _ (f p) := by
      ext x : 1
      rcases hpair x with rfl | rfl
      · rfl
      · exact hinv
    exact hc ▸ .refl _
  · exact (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero h).2 hf

/-- **Equivariant maps to spheres.** Let `S` be the unit sphere of a real normed space of finite
dimension `≥ 1`, with an arbitrary continuous action of a finite group `G`. If there is an
equivariant map `f : S → S` of degree zero, then every compact Hausdorff space `X` with a free
continuous action of `G` has a continuous equivariant map to `S`. This is Lemma 5.2 of
arXiv:1907.11183. For the sphere `S⁰` the degree is the degree on reduced homology. -/
theorem exists_equivariant_map_sphere_of_sphereDegree_eq_zero {G : Type*} [Group G] [Finite G]
    [MulAction G (sphere (0 : E) 1)] [ContinuousConstSMul G (sphere (0 : E) 1)]
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ (g : G) (y : sphere (0 : E) 1), f (g • y) = g • f y) (hdeg : f.sphereDegree = 0)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∃ F : C(X, sphere (0 : E) 1), ∀ (g : G) (x : X), F (g • x) = g • F x :=
  exists_equivariant_map_of_free_of_nullhomotopic hfree f hf
    (nullhomotopic_of_sphereDegree_eq_zero hdeg)

end Sphere

namespace SegmentDivision

variable {n : ℕ}

/-- The boundary of the simplex is invariant under permutations of the coordinates. -/
theorem comp_perm_symm_mem_simplexBoundary (π : Equiv.Perm (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ simplexBoundary n) : x ∘ π.symm ∈ simplexBoundary n := by
  obtain ⟨⟨h0, h1⟩, i, hi⟩ := hx
  refine ⟨⟨fun j => h0 _, ?_⟩, π i, by simpa using hi⟩
  rw [← h1]
  exact Equiv.sum_comp π.symm x

/-- The action of the symmetric group on the boundary of the simplex by permutations of the
coordinates, `(π • x) i = x (π⁻¹ i)`. -/
abbrev simplexBoundaryAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (simplexBoundary n) where
  smul π x := ⟨(x : Fin n → ℝ) ∘ π.symm, comp_perm_symm_mem_simplexBoundary π x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A point of the boundary of the simplex is not on the diagonal of `ℝ^n`. -/
theorem not_exists_forall_eq_of_mem_simplexBoundary {x : Fin n → ℝ} (hx : x ∈ simplexBoundary n) :
    ¬ ∃ u, ∀ i, x i = u := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨-, h1⟩, i, hi⟩ := hx
  have h : ∀ j, x j = 0 := fun j => by rw [hu j, ← hu i, hi]
  simp [h] at h1

/-- **Equivariant maps off the diagonal.** Suppose that the boundary of the simplex `Δ^{n-1}` has a
null-homotopic self-map `f` that commutes with the permutations of the coordinates. Then every
compact Hausdorff space `X` with a free continuous action of the symmetric group `𝔖_n` has a
continuous equivariant map `F` to `ℝ^n` with the permutation action such that no value of `F` is on
the diagonal. This is the reduction in the proof of Theorem 5.1 of arXiv:1907.11183, for all `n`. -/
theorem exists_equivariant_map_forall_not_diagonal_of_nullhomotopic
    (f : C(simplexBoundary n, simplexBoundary n)) (hnull : f.Nullhomotopic)
    (hf : ∀ (π : Equiv.Perm (Fin n)) (x : simplexBoundary n)
      (h : (x : Fin n → ℝ) ∘ π.symm ∈ simplexBoundary n),
      (f ⟨(x : Fin n → ℝ) ∘ π.symm, h⟩ : Fin n → ℝ) = (f x : Fin n → ℝ) ∘ π.symm)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction (Equiv.Perm (Fin n)) X]
    [ContinuousConstSMul (Equiv.Perm (Fin n)) X]
    (hfree : ∀ (π : Equiv.Perm (Fin n)) (x : X), π • x = x → π = 1) :
    ∃ F : X → Fin n → ℝ, Continuous F ∧
      (∀ (π : Equiv.Perm (Fin n)) (x : X), F (π • x) = F x ∘ π.symm) ∧
      ∀ x, ¬ ∃ u, ∀ i, F x i = u := by
  let _ : MulAction (Equiv.Perm (Fin n)) (simplexBoundary n) := simplexBoundaryAction n
  have : ContinuousConstSMul (Equiv.Perm (Fin n)) (simplexBoundary n) := ⟨fun π =>
    Continuous.subtype_mk (f := fun x : simplexBoundary n => (x : Fin n → ℝ) ∘ π.symm)
      (continuous_pi fun i => (continuous_apply (π.symm i)).comp continuous_subtype_val) _⟩
  obtain ⟨F, hF⟩ := exists_equivariant_map_of_free_of_nullhomotopic hfree f
    (fun π x => Subtype.ext (hf π x (comp_perm_symm_mem_simplexBoundary π x.2))) hnull
  exact ⟨fun x => F x, continuous_subtype_val.comp F.continuous,
    fun π x => congrArg Subtype.val (hF π x),
    fun x => not_exists_forall_eq_of_mem_simplexBoundary (F x).2⟩

end SegmentDivision

end TopComb

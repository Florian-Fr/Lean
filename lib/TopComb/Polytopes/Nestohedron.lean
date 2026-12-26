module

public import TopComb.Polytopes.BuildingSet
public import TopComb.Polytopes.Levels
public import TopComb.Polytopes.TightFaces

/-!
# Nestohedra

For a building set `ℬ` on a finite set `ι` the **nestohedron** is the Minkowski sum of the simplices
`conv {e_i | i ∈ J}`, `J ∈ ℬ`, in `ι → ℝ`. If `ι ∈ ℬ`, its nonempty faces correspond to the nested
sets, with the opposite order: the face of `N` is given by the equations
`∑ i ∈ I, x i = |{J ∈ ℬ | J ⊆ I}|` for `I ∈ N`.

* `TopComb.Polytopes.IsBuildingSet.tightSystem`: the description of the faces.
* `TopComb.Polytopes.IsBuildingSet.affineDim_nestohedron`: the dimension is `|ι| - 1`.
* `TopComb.Polytopes.IsBuildingSet.nonempty_homeomorph_sphere_nestedSetComplex`: **the complex of the
  nested sets of proper members of `ℬ` is a sphere** of dimension `|ι| - 2`, for `|ι| ≥ 2`.
* `TopComb.Polytopes.IsBuildingSet.ncard_extremePoints_nestohedron`: the vertices correspond to the
  nested sets with `|ι| - 1` proper members.

These results assume `ι ∈ ℬ`. If `ℬ` consists of all nonempty sets, this polytope has the faces of a
permutohedron; if `ℬ` consists of the intervals of a path, it is Loday's associahedron
(`TopComb.Polytopes.Associahedron`).

## References

* A. Postnikov, *Permutohedra, associahedra, and beyond*, 2009.
* E. M. Feichtner and B. Sturmfels, *Matroid polytopes, nested sets and Bergman fans*, 2005.
-/

@[expose] public section

open Set Convex
open scoped Pointwise

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The simplex spanned by the standard basis vectors `e_i`, `i ∈ J`. -/
noncomputable def coordSimplex (J : Finset ι) : Set (ι → ℝ) :=
  convexHull ℝ ((J.image fun i => Pi.single i (1 : ℝ) : Finset (ι → ℝ)) : Set (ι → ℝ))

/-- The sum of the coordinates in `I`. -/
def coordSum (I : Finset ι) : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ I, LinearMap.proj i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem coordSum_apply (I : Finset ι) (x : ι → ℝ) : coordSum I x = ∑ i ∈ I, x i := by
  simp [coordSum]

theorem single_mem_coordSimplex {J : Finset ι} {j : ι} (hj : j ∈ J) :
    Pi.single j (1 : ℝ) ∈ coordSimplex J :=
  subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))

theorem mem_coordSimplex_bounds {J : Finset ι} {x : ι → ℝ} (hx : x ∈ coordSimplex J) :
    (∀ i, 0 ≤ x i) ∧ ∑ i ∈ J, x i = 1 ∧ ∑ i, x i = 1 := by
  have hconv : Convex ℝ {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i ∈ J, x i = 1 ∧ ∑ i, x i = 1} := by
    rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hx1, hy1, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hx2, hy2, mul_one, hab]
  refine convexHull_min ?_ hconv hx
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  refine ⟨fun i => ?_, by simp [hj], by simp⟩
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The **nestohedron** of `ℬ`: the Minkowski sum of the simplices of the members of `ℬ`. -/
noncomputable def nestohedron (ℬ : Finset (Finset ι)) : Set (ι → ℝ) := ∑ J ∈ ℬ, coordSimplex J

theorem mem_nestohedron {ℬ : Finset (Finset ι)} {x : ι → ℝ} :
    x ∈ nestohedron ℬ ↔ ∃ p : Finset ι → ι → ℝ, (∀ J ∈ ℬ, p J ∈ coordSimplex J) ∧
      ∑ J ∈ ℬ, p J = x := by
  rw [nestohedron, Set.mem_finsetSum]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, fun J hJ => hp hJ, h⟩, fun ⟨p, hp, h⟩ => ⟨p, fun hJ => hp _ hJ, h⟩⟩

theorem isPolytope_nestohedron (ℬ : Finset (Finset ι)) : IsPolytope (nestohedron ℬ) := by
  rw [nestohedron]
  induction ℬ using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← Set.singleton_zero, ← convexHull_singleton (𝕜 := ℝ),
      ← Finset.coe_singleton]
    exact isPolytope_convexHull_finset _
  | insert J ℬ hJ ih =>
    rw [Finset.sum_insert hJ]
    exact (isPolytope_convexHull_finset _).add ih

/-- The proper members of `ℬ`. -/
abbrev Tube (ℬ : Finset (Finset ι)) : Type _ := {I : Finset ι // I ∈ ℬ ∧ I ≠ Finset.univ}

/-- The number of the members of `ℬ` in `I`, as a real number. -/
def tubeBound (ℬ : Finset (Finset ι)) (I : Finset ι) : ℝ := ((ℬ.filter (· ⊆ I)).card : ℝ)

/-- The nested sets of proper members of `ℬ`. -/
def nestedSets (ℬ : Finset (Finset ι)) : Set (Finset (Tube ℬ)) :=
  {N | IsNested ℬ (N.image Subtype.val)}

theorem nestedSets_of_subset {ℬ : Finset (Finset ι)} :
    ∀ N ∈ nestedSets ℬ, ∀ M ⊆ N, M ∈ nestedSets ℬ := fun _ hN _ hM =>
  hN.mono (Finset.image_subset_image hM)

/-- The bound for the coordinate sums, with the case of equality. -/
theorem tubeBound_le {ℬ : Finset (Finset ι)} {p : Finset ι → ι → ℝ}
    (hp : ∀ J ∈ ℬ, p J ∈ coordSimplex J) (I : Finset ι) :
    tubeBound ℬ I ≤ coordSum I (∑ J ∈ ℬ, p J) ∧
      (coordSum I (∑ J ∈ ℬ, p J) = tubeBound ℬ I ↔
        ∀ J ∈ ℬ, ¬J ⊆ I → ∑ i ∈ I, p J i = 0) := by
  have h1 : coordSum I (∑ J ∈ ℬ, p J) = ∑ J ∈ ℬ, ∑ i ∈ I, p J i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun J _ => coordSum_apply I _
  have h2 : tubeBound ℬ I = ∑ J ∈ ℬ, if J ⊆ I then (1 : ℝ) else 0 := by
    rw [tubeBound, Finset.sum_boole]
  have h3 : ∀ J ∈ ℬ, (if J ⊆ I then (1 : ℝ) else 0) ≤ ∑ i ∈ I, p J i := by
    intro J hJ
    obtain ⟨h0, hsum, -⟩ := mem_coordSimplex_bounds (hp J hJ)
    split_ifs with hJI
    · rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hJI fun i _ _ => h0 i
    · exact Finset.sum_nonneg fun i _ => h0 i
  have h4 : ∀ J ∈ ℬ, J ⊆ I → ∑ i ∈ I, p J i = 1 := by
    intro J hJ hJI
    obtain ⟨h0, hsum, htot⟩ := mem_coordSimplex_bounds (hp J hJ)
    refine le_antisymm ?_ ?_
    · rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => h0 i
    · rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hJI fun i _ _ => h0 i
  rw [h1, h2]
  refine ⟨Finset.sum_le_sum h3, ?_⟩
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le h3]
  refine forall₂_congr fun J hJ => ?_
  by_cases hJI : J ⊆ I
  · simp [hJI, h4 J hJ hJI]
  · simp [hJI, eq_comm]

/-- The sum of all coordinates of a point of the nestohedron is the number of the members of `ℬ`. -/
theorem sum_of_mem_nestohedron {ℬ : Finset (Finset ι)} {x : ι → ℝ} (hx : x ∈ nestohedron ℬ) :
    ∑ i, x i = ℬ.card := by
  obtain ⟨p, hp, rfl⟩ := mem_nestohedron.1 hx
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun J hJ => (mem_coordSimplex_bounds (hp J hJ)).2.2]
  simp

namespace IsBuildingSet

variable {ℬ : Finset (Finset ι)}

private theorem exists_mem_tightFace (hℬ : IsBuildingSet ℬ) {N : Finset (Tube ℬ)}
    (hN : N ∈ nestedSets ℬ) {J₀ : Finset ι} (hJ₀ : J₀ ∈ ℬ) {j₀ : ι}
    (hj₀ : j₀ ∈ free (N.image Subtype.val) J₀) :
    ∃ x ∈ tightFace (nestohedron ℬ) (fun t : Tube ℬ => coordSum t.1) (fun t => tubeBound ℬ t.1) N,
      ∀ I : Finset ι, ¬J₀ ⊆ I → j₀ ∈ I → coordSum I x ≠ tubeBound ℬ I := by
  have : Nonempty ι := ⟨j₀⟩
  choose! f hf using fun J (hJ : J ∈ ℬ) => hℬ.free_nonempty hN hJ
  let q : Finset ι → ι := fun J => if J = J₀ then j₀ else f J
  have hq : ∀ J ∈ ℬ, q J ∈ free (N.image Subtype.val) J := fun J hJ => by
    by_cases h : J = J₀
    · simp [q, h, hj₀]
    · simp [q, h, hf J hJ]
  have hp : ∀ J ∈ ℬ, (Pi.single (q J) (1 : ℝ) : ι → ℝ) ∈ coordSimplex J := fun J hJ =>
    single_mem_coordSimplex (mem_free.1 (hq J hJ)).1
  refine ⟨∑ J ∈ ℬ, Pi.single (q J) (1 : ℝ), ⟨mem_nestohedron.2 ⟨_, hp, rfl⟩, ?_⟩, ?_⟩
  · intro t ht
    refine (tubeBound_le hp t.1).2.2 fun J hJ hJt => ?_
    refine Finset.sum_eq_zero fun i hi => Pi.single_eq_of_ne (fun h => hJt ?_) _
    exact (mem_free.1 (hq J hJ)).2 t.1 (Finset.mem_image_of_mem _ ht) (h ▸ hi)
  · intro I hJI hjI h
    have h1 := (tubeBound_le hp I).2.1 h J₀ hJ₀ hJI
    simp [q, hjI] at h1

/-- **The faces of a nestohedron correspond to the nested sets.** -/
theorem tightSystem (hℬ : IsBuildingSet ℬ) (huniv : Finset.univ ∈ ℬ) :
    TightSystem (nestohedron ℬ) (fun t : Tube ℬ => coordSum t.1) (fun t => tubeBound ℬ t.1)
      (nestedSets ℬ) where
  isPolytope := isPolytope_nestohedron ℬ
  le t x hx := by
    obtain ⟨p, hp, rfl⟩ := mem_nestohedron.1 hx
    exact (tubeBound_le hp t.1).1
  nonempty N hN := by
    obtain ⟨j, hj⟩ := hℬ.free_nonempty hN huniv
    obtain ⟨x, hx, -⟩ := hℬ.exists_mem_tightFace hN huniv hj
    exact ⟨x, hx⟩
  exists_ne N hN t ht := by
    obtain ⟨J, hJ, hJt, i, hi, hiJ⟩ := hℬ.exists_free huniv hN t.2.1 (fun h => ht (by
      obtain ⟨s, hs, hst⟩ := Finset.mem_image.1 h
      exact Subtype.ext hst ▸ hs)) t.2.2
    obtain ⟨x, hx, hne⟩ := hℬ.exists_mem_tightFace hN hJ hiJ
    exact ⟨x, hx, hne t.1 hJt hi⟩
  exists_eq l := by
    obtain ⟨r, μ, hμ, hl⟩ := exists_levels_functional l
    let C := levels fun i => l (Pi.single i 1)
    let N : Finset (Tube ℬ) := (C.biUnion (components ℬ)).subtype _
    have hprop : ∀ I ∈ C.biUnion (components ℬ), I ∈ ℬ ∧ I ≠ Finset.univ := by
      intro I hI
      obtain ⟨A, hA, hIA⟩ := Finset.mem_biUnion.1 hI
      obtain ⟨h1, h2, -⟩ := mem_components.1 hIA
      refine ⟨h1, fun h => (mem_levels.1 hA).2.1 (Finset.univ_subset_iff.1 (h ▸ h2))⟩
    have hNim : N.image Subtype.val = C.biUnion (components ℬ) := by
      ext I
      simp only [N, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right]
      exact ⟨fun h => h.1, fun h => ⟨h, hprop I h⟩⟩
    refine ⟨N, ?_, fun t => ∑ A ∈ C, if t.1 ∈ components ℬ A then μ A else 0, r * ℬ.card, ?_, ?_⟩
    · change IsNested ℬ _
      rw [hNim]
      exact isNested_biUnion_components hℬ (isChain_levels _)
    · intro t ht
      obtain ⟨A, hA, htA⟩ := Finset.mem_biUnion.1 (Finset.mem_subtype.1 ht)
      refine Finset.sum_pos' (fun B hB => ?_) ⟨A, hA, ?_⟩
      · split_ifs
        · exact (hμ B hB).le
        · exact le_rfl
      · rw [ite_eq_left htA]
        exact hμ A hA
    · intro x hx
      have hcomp : ∀ A, ∑ I ∈ components ℬ A, ∑ i ∈ I, x i = ∑ i ∈ A, x i := by
        intro A
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i
          rw [Finset.mem_biUnion]
          constructor
          · rintro ⟨I, hI, hiI⟩
            exact (mem_components.1 hI).2.1 hiI
          · intro hi
            obtain ⟨I, hI, -⟩ := hℬ.existsUnique_components hi
            exact ⟨I, hI⟩
        · intro I hI J hJ hne
          refine Finset.disjoint_left.2 fun i hiI hiJ => hne ?_
          exact (hℬ.existsUnique_components ((mem_components.1 hI).2.1 hiI)).unique ⟨hI, hiI⟩
            ⟨hJ, hiJ⟩
      have h2 : ∑ t ∈ N, (∑ A ∈ C, if t.1 ∈ components ℬ A then μ A else 0) * coordSum t.1 x =
          ∑ A ∈ C, μ A * ∑ i ∈ A, x i := by
        rw [← Finset.sum_image (s := N) (g := Subtype.val) (f := fun I : Finset ι =>
          (∑ A ∈ C, if I ∈ components ℬ A then μ A else 0) * coordSum I x)
          (fun _ _ _ _ h => Subtype.ext h), hNim]
        simp only [Finset.sum_mul, coordSum_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [← hcomp A, Finset.mul_sum, ← Finset.sum_subset
          (Finset.subset_biUnion_of_mem (components ℬ) hA)
          (fun I _ hI => by rw [ite_eq_right hI, zero_mul])]
        exact Finset.sum_congr rfl fun I hI => by rw [ite_eq_left hI]
      change l x = r * ℬ.card - ∑ t ∈ N, (∑ A ∈ C, if t.1 ∈ components ℬ A then μ A else 0) *
        coordSum t.1 x
      rw [h2, hl x, sum_of_mem_nestohedron hx]

/-- **The dimension of the nestohedron** is `|ι| - 1`. -/
theorem affineDim_nestohedron (hℬ : IsBuildingSet ℬ) (huniv : Finset.univ ∈ ℬ) :
    affineDim (nestohedron ℬ) = Fintype.card ι - 1 := by
  have hne := hℬ.nonempty _ huniv
  have : Nonempty ι := ⟨hne.choose⟩
  choose! f hf using hℬ.nonempty
  let x : ι → ι → ℝ := fun i => ∑ J ∈ ℬ, Pi.single (if J = Finset.univ then i else f J) (1 : ℝ)
  have hx : ∀ i, x i ∈ nestohedron ℬ := fun i => mem_nestohedron.2 ⟨_, fun J hJ => by
    refine single_mem_coordSimplex ?_
    split_ifs with h
    · exact h ▸ Finset.mem_univ i
    · exact hf J hJ, rfl⟩
  have hrest : ∀ i, ∑ J ∈ ℬ.erase Finset.univ,
      (Pi.single (if J = Finset.univ then i else f J) (1 : ℝ) : ι → ℝ) =
        ∑ J ∈ ℬ.erase Finset.univ, Pi.single (f J) 1 := fun i =>
    Finset.sum_congr rfl fun J hJ => by rw [ite_eq_right (Finset.ne_of_mem_erase hJ)]
  have hdiff : ∀ i j, x i - x j = Pi.single i 1 - Pi.single j 1 := fun i j => by
    simp only [x]
    rw [← Finset.add_sum_erase _ _ huniv, ← Finset.add_sum_erase _ _ huniv, ite_eq_left rfl,
      ite_eq_left rfl, hrest i, hrest j, add_sub_add_right_eq_sub]
  have hker : vectorSpan ℝ (nestohedron ℬ) = LinearMap.ker (coordSum (Finset.univ : Finset ι)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, coordSum_apply,
        sum_of_mem_nestohedron ha, sum_of_mem_nestohedron hb, sub_self]
    · rw [LinearMap.mem_ker, coordSum_apply] at hv
      obtain ⟨j⟩ := this
      have hv' : v = ∑ i, v i • (x i - x j) := by
        simp only [hdiff, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul,
          sub_zero]
        exact (Finset.sum_congr rfl fun i _ => by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]).trans
          (Finset.univ_sum_single v) |>.symm
      rw [hv']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ (hx i) (hx j))
  have hsurj : LinearMap.range (coordSum (Finset.univ : Finset ι)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r => ⟨Pi.single hne.choose r, ?_⟩
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (coordSum (Finset.univ : Finset ι))
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  rw [affineDim, hker]
  omega

/-- The complex of the nonempty **nested sets** of proper members of a building set `ℬ` of subsets
of a finite set. For building sets of lattices see `TopComb.MatroidGeometry.nestedSetComplex`. -/
def nestedSetComplex (hℬ : IsBuildingSet ℬ) : AbstractSimplicialComplex (Tube ℬ) where
  faces := {N | N.Nonempty ∧ N ∈ nestedSets ℬ}
  isRelLowerSet_faces := fun N hN =>
    ⟨hN.1, fun M hM hMne => ⟨hMne, nestedSets_of_subset N hN.2 M hM⟩⟩
  singleton_mem I := ⟨Finset.singleton_nonempty I, by
    change IsNested ℬ _
    rw [Finset.image_singleton]
    exact isNested_singleton hℬ I.2.1⟩

theorem mem_nestedSetComplex (hℬ : IsBuildingSet ℬ) {N : Finset (Tube ℬ)} :
    N ∈ hℬ.nestedSetComplex ↔ N.Nonempty ∧ N ∈ nestedSets ℬ := Iff.rfl

theorem empty_mem_nestedSets (hℬ : IsBuildingSet ℬ) : ∅ ∈ nestedSets ℬ := by
  change IsNested ℬ _
  rw [Finset.image_empty]
  exact isNested_empty hℬ

/-- **The nested set complex is a sphere** of dimension `|ι| - 2`, if `|ι| ≥ 2` and the building set
contains the whole set `ι`. -/
theorem nonempty_homeomorph_sphere_nestedSetComplex (hℬ : IsBuildingSet ℬ)
    (huniv : Finset.univ ∈ ℬ) {d : ℕ} (hd : Fintype.card ι = d + 2) :
    Nonempty (hℬ.nestedSetComplex.Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  refine (hℬ.tightSystem huniv).nonempty_homeomorph_sphere (fun N => ?_) (by
    rw [hℬ.affineDim_nestohedron huniv, hd]
    rfl)
  rw [mem_nestedSetComplex]
  constructor
  · intro h
    rcases N.eq_empty_or_nonempty with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', h⟩
  · rintro (rfl | h)
    · exact hℬ.empty_mem_nestedSets
    · exact h.2

/-- **The face of a nested set** `N` has the dimension `|ι| - 1 - |N|`. -/
theorem affineDim_tightFace_add_card (hℬ : IsBuildingSet ℬ) (huniv : Finset.univ ∈ ℬ)
    {N : Finset (Tube ℬ)} (hN : N ∈ nestedSets ℬ) :
    affineDim (tightFace (nestohedron ℬ) (fun t : Tube ℬ => coordSum t.1)
      (fun t => tubeBound ℬ t.1) N) + N.card = Fintype.card ι - 1 := by
  rw [(hℬ.tightSystem huniv).affineDim_add_card nestedSets_of_subset hN,
    hℬ.affineDim_nestohedron huniv]

/-- **The number of vertices of the nestohedron** is the number of the nested sets with `|ι| - 1`
proper members. -/
theorem ncard_extremePoints_nestohedron (hℬ : IsBuildingSet ℬ) (huniv : Finset.univ ∈ ℬ) :
    ((nestohedron ℬ).extremePoints ℝ).ncard =
      {N ∈ nestedSets ℬ | N.card = Fintype.card ι - 1}.ncard := by
  rw [(hℬ.tightSystem huniv).ncard_extremePoints nestedSets_of_subset,
    hℬ.affineDim_nestohedron huniv]

end IsBuildingSet

end TopComb.Polytopes

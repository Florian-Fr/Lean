module

public import TopComb.SymmetricSpheres.LowerBounds

/-!
# Spheres and polytopes with a separated involution

The bounds of `TopComb.SymmetricSpheres.LowerBounds` for triangulated spheres on arbitrary vertex
sets and for centrally symmetric simplicial polytopes.

* `TopComb.SymmetricSpheres.IsSeparatedInvolution`: a map `s` of the vertices is an involution that
  maps faces to faces, and no vertex `u` is joined or equal to both `v` and `s v`.
* `TopComb.SymmetricSpheres.exists_isMSequence_of_homeomorph_sphere`,
  `TopComb.SymmetricSpheres.choose_sub_choose_le_of_homeomorph_sphere`: triangulated spheres.
* `TopComb.SymmetricSpheres.exists_isMSequence_boundaryComplex`,
  `TopComb.SymmetricSpheres.choose_sub_choose_le_boundaryComplex`: centrally symmetric simplicial
  polytopes such that no vertex is joined to two opposite vertices.

R. P. Stanley, *On the number of faces of centrally-symmetric simplicial polytopes*, Graphs and
Combinatorics 3 (1987), 55–66, proved the bounds for all centrally symmetric simplicial polytopes.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.GTheorem
  TopComb.Polytope TopComb.Smith

namespace TopComb.SymmetricSpheres

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {s : ι → ι} {d : ℕ}

variable (K s) in
/-- **Separated involutions.** The map `s` is an involution on the vertices of `K` that maps faces
to faces, and there are no vertices `u`, `v` such that both `{u, v}` and `{u, s v}` are faces. For
`u = v` this says that `s` has no fixed vertices and that no vertex is joined to its image. -/
structure IsSeparatedInvolution : Prop where
  /-- The map is an involution of the vertices. -/
  apply_apply : ∀ v, {v} ∈ K → s (s v) = v
  /-- The images of faces are faces. -/
  image_mem : ∀ σ ∈ K, σ.image s ∈ K
  /-- No vertex is joined or equal to a vertex and to its image. -/
  notMem : ∀ u v, {u, v} ∈ K → {u, s v} ∉ K

/-- A finite complex with a separated involution is isomorphic to a complex on `n` vertices with a
simplicial action of a group with two elements that satisfies the edge condition and has no fixed
vertices. -/
theorem IsSeparatedInvolution.exists_model (hs : IsSeparatedInvolution K s) (hK : K.faces.Finite)
    (hne : K ≠ ⊥) : ∃ (n : ℕ) (f : Fin n ↪ ι) (L : AbstractSimplicialComplex (Fin n))
      (G : Subgroup (Equiv.Perm (Fin n))), L.toPreAbstractSimplicialComplex.map f = K ∧
        Nat.card G = 2 ∧ L.IsSimplicialAction G ∧ EdgeCondition L G ∧
          ∀ (g : G) (v : Fin n), g • v = v → g = 1 := by
  have hfin : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    (hK.preimage Finset.singleton_injective.injOn).to_subtype
  let e := Finite.equivFin {a : ι // ({a} : Finset ι) ∈ K}
  let f : Fin (Nat.card {a : ι // ({a} : Finset ι) ∈ K}) ↪ ι :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ i, {f i} ∈ K := fun i => (e.symm i).2
  have hf' : ∀ a, {a} ∈ K → ∃ i, f i = a := fun a ha =>
    ⟨e ⟨a, ha⟩, congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)⟩
  let L : AbstractSimplicialComplex (Fin (Nat.card {a : ι // ({a} : Finset ι) ∈ K})) :=
    { faces := {σ | σ.image f ∈ K}
      isRelLowerSet_faces := fun σ hσ => ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces hσ).1,
        fun τ hτ hτne => (K.isRelLowerSet_faces hσ).2 (Finset.image_subset_image hτ)
          (hτne.image f)⟩
      singleton_mem := fun i => by
        change ({i} : Finset _).image f ∈ K
        rw [Finset.image_singleton]
        exact hf i }
  have hL : ∀ σ, σ ∈ L ↔ σ.image f ∈ K := fun σ => Iff.rfl
  have hsv : ∀ i, ∃ j, f j = s (f i) := fun i => hf' _ (by
    simpa using hs.image_mem _ (hf i))
  choose t ht using hsv
  have htt : Function.Involutive t := fun i =>
    f.injective (by rw [ht, ht, hs.apply_apply _ (hf i)])
  let T : Equiv.Perm (Fin (Nat.card {a : ι // ({a} : Finset ι) ∈ K})) := htt.toPerm
  have hTt : ∀ i, T i = t i := fun i => rfl
  have hpair : ∀ i j, (∃ σ ∈ L, i ∈ σ ∧ j ∈ σ) → {f i, f j} ∈ K := by
    rintro i j ⟨σ, hσ, hi, hj⟩
    refine (K.isRelLowerSet_faces ((hL σ).mp hσ)).2 ?_ (Finset.insert_nonempty _ _)
    exact Finset.insert_subset (Finset.mem_image_of_mem f hi)
      (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem f hj))
  have hTne : ∀ i, T i ≠ i := fun i hi => by
    refine hs.notMem (f i) (f i) (by simpa using hf i) ?_
    rw [← ht, ← hTt, hi]
    simpa using hf i
  have hT2 : T ^ 2 = 1 := Equiv.ext fun i => by
    rw [pow_two]
    exact htt i
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hσ).1
  obtain ⟨i₀, -⟩ := hf' a (singleton_mem_of_mem hσ ha)
  have hT1 : T ≠ 1 := fun h => hTne i₀ (by rw [h]; rfl)
  have hG : ∀ g : Subgroup.zpowers T, g = 1 ∨ (g : Equiv.Perm _) = T := by
    rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hT2' : T ^ (2 : ℤ) = 1 := by exact_mod_cast hT2
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact .inl (Subtype.ext (by simp [zpow_mul, hT2']))
    · exact .inr (by simp [zpow_add, zpow_mul, hT2'])
  refine ⟨_, f, L, Subgroup.zpowers T, SetLike.ext fun τ => ?_, ?_, ⟨fun g σ hσ => ?_⟩, ?_, ?_⟩
  · rw [mem_map_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact hσ
    · intro hτ
      have h1 : (univ.filter fun i => f i ∈ τ).image f = τ := by
        ext a
        rw [Finset.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        · intro ha
          obtain ⟨i, rfl⟩ := hf' a (singleton_mem_of_mem hτ ha)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      exact ⟨_, (hL _).mpr (h1.symm ▸ hτ), h1⟩
  · rw [Nat.card_zpowers]
    exact orderOf_eq_prime hT2 hT1
  · rcases hG g with rfl | hg
    · simpa [Finset.map_eq_image] using hσ
    · rw [Finset.map_eq_image, hL, Finset.image_image]
      have h1 := hs.image_mem _ ((hL σ).mp hσ)
      rw [Finset.image_image] at h1
      convert h1 using 1
      refine Finset.image_congr fun i _ => ?_
      change f ((g : Equiv.Perm _) i) = s (f i)
      rw [hg, hTt, ht]
  · intro g u v huv hguv
    rcases hG g with rfl | hg
    · exact .inl (one_smul _ u)
    · refine absurd ?_ (hs.notMem (f v) (f u) ?_)
      · have h1 := hpair _ _ hguv
        change {f ((g : Equiv.Perm _) u), f v} ∈ K at h1
        rwa [hg, hTt, ht, Finset.pair_comm] at h1
      · rw [Finset.pair_comm]
        exact hpair _ _ huv
  · intro g v hv
    refine (hG g).resolve_right fun hg => hTne v ?_
    rw [← hg]
    exact hv

/-- The image of a homology sphere under an isomorphism to a complex on `n` vertices. -/
private theorem exists_isMSequence_aux (hs : IsSeparatedInvolution K s) (hK : K.faces.Finite)
    (hne : K ≠ ⊥) (hd : d ≠ 0) (hL : ∀ (n : ℕ) (f : Fin n ↪ ι) (L : PreAbstractSimplicialComplex
      (Fin n)), L.map f = K → IsGorensteinStar (ZMod 2) L d) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧ g 0 = 1 ∧
      2 * (g 1 : ℤ) = K.hNumber (d + 1) 1 - (d + 1) - 2 ∧
      (∀ i, 1 ≤ i → 2 * (i + 1) ≤ d + 1 → 2 * (g (i + 1) : ℤ) =
        (K.hNumber (d + 1) (i + 1) - ((d + 1).choose (i + 1) : ℤ)) -
          (K.hNumber (d + 1) i - ((d + 1).choose i : ℤ))) ∧
      ∀ i, d + 1 < 2 * i → g i = 0 := by
  obtain ⟨n, f, L, G, rfl, hG, hsim, hE, hfree⟩ := hs.exists_model hK hne
  simp only [FaceNumbers.hNumber_map]
  exact exists_isMSequence_of_card_eq_two hd hG hE hfree (hL n f _ rfl)

/-- The inequalities that follow from the M-sequence. -/
private theorem choose_sub_choose_le_aux {h : ℕ → ℤ} (h0 : h 0 = 1) (hex : ∃ g : ℕ → ℕ,
    IsMSequence g ∧ g 0 = 1 ∧ 2 * (g 1 : ℤ) = h 1 - (d + 1) - 2 ∧
      (∀ i, 1 ≤ i → 2 * (i + 1) ≤ d + 1 → 2 * (g (i + 1) : ℤ) =
        (h (i + 1) - ((d + 1).choose (i + 1) : ℤ)) - (h i - ((d + 1).choose i : ℤ))) ∧
      ∀ i, d + 1 < 2 * i → g i = 0) {i : ℕ} (hi : 2 * (i + 1) ≤ d + 1) :
    ((d + 1).choose (i + 1) : ℤ) - ((d + 1).choose i : ℤ) ≤ h (i + 1) - h i := by
  obtain ⟨g, -, -, h1, h2, -⟩ := hex
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [zero_add, Nat.choose_one_right, Nat.choose_zero_right, h0]
    push_cast
    have := Int.natCast_nonneg (g 1)
    linarith
  · have := h2 i hi0 hi
    have := Int.natCast_nonneg (g (i + 1))
    linarith

/-- **An M-sequence for homology spheres with a separated involution.** Let `K` be a homology sphere
of dimension `d ≥ 1` over the field with two elements, on a finite set of vertices, with a separated
involution. With `D = d + 1` the numbers `g_0 = 1`, `g_1 = (h_1 - D - 2) / 2`,
`g_i = ((h_i - binom D i) - (h_{i-1} - binom D (i - 1))) / 2` for `2 ≤ i ≤ D / 2`, and `0` for
`i > D / 2` are an M-sequence. -/
theorem exists_isMSequence_of_isGorensteinStar [Finite ι] (hs : IsSeparatedInvolution K s)
    (hd : d ≠ 0) (hK : IsGorensteinStar (ZMod 2) K d) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧ g 0 = 1 ∧
      2 * (g 1 : ℤ) = K.hNumber (d + 1) 1 - (d + 1) - 2 ∧
      (∀ i, 1 ≤ i → 2 * (i + 1) ≤ d + 1 → 2 * (g (i + 1) : ℤ) =
        (K.hNumber (d + 1) (i + 1) - ((d + 1).choose (i + 1) : ℤ)) -
          (K.hNumber (d + 1) i - ((d + 1).choose i : ℤ))) ∧
      ∀ i, d + 1 < 2 * i → g i = 0 :=
  exists_isMSequence_aux hs (Set.toFinite _) hK.ne_bot hd fun _ f _ hf =>
    (isGorensteinStar_map_iff f.injective).mp (hf ▸ hK)

/-- **An M-sequence for triangulated spheres with a separated involution.** For a triangulation `K`
of the sphere of dimension `d ≥ 1` with a separated involution and `D = d + 1` the numbers
`g_0 = 1`, `g_1 = (h_1 - D - 2) / 2`,
`g_i = ((h_i - binom D i) - (h_{i-1} - binom D (i - 1))) / 2` for `2 ≤ i ≤ D / 2`, and `0` for
`i > D / 2` are an M-sequence. -/
theorem exists_isMSequence_of_homeomorph_sphere (hs : IsSeparatedInvolution K s)
    (hK : K.faces.Finite) (hd : d ≠ 0)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧ g 0 = 1 ∧
      2 * (g 1 : ℤ) = K.hNumber (d + 1) 1 - (d + 1) - 2 ∧
      (∀ i, 1 ≤ i → 2 * (i + 1) ≤ d + 1 → 2 * (g (i + 1) : ℤ) =
        (K.hNumber (d + 1) (i + 1) - ((d + 1).choose (i + 1) : ℤ)) -
          (K.hNumber (d + 1) i - ((d + 1).choose i : ℤ))) ∧
      ∀ i, d + 1 < 2 * i → g i = 0 := by
  refine exists_isMSequence_aux hs hK (FaceNumbers.ne_bot_of_homeomorph_sphere e) hd ?_
  rintro n f L rfl
  exact LocalHomology.isGorensteinStar_of_homeomorph_sphere
    ((Nerve.relabelHomeomorph L f).trans e)

/-- **Lower bounds for the `h`-numbers of a sphere with a separated involution**:
`h_{i+1} - h_i ≥ binom D (i + 1) - binom D i` for `i + 1 ≤ D / 2`, where `D = d + 1` and `K` is a
triangulation of the sphere of dimension `d`. For the boundary complexes of centrally symmetric
simplicial polytopes these are bounds of R. P. Stanley (1987). -/
theorem choose_sub_choose_le_of_homeomorph_sphere (hs : IsSeparatedInvolution K s)
    (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {i : ℕ}
    (hi : 2 * (i + 1) ≤ d + 1) :
    ((d + 1).choose (i + 1) : ℤ) - ((d + 1).choose i : ℤ) ≤
      K.hNumber (d + 1) (i + 1) - K.hNumber (d + 1) i :=
  choose_sub_choose_le_aux (h := K.hNumber (d + 1)) (hNumber_zero ..)
    (exists_isMSequence_of_homeomorph_sphere hs hK (by omega) e) hi

/-! ### Polytopes -/

section Polytope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {P : Set E}

/-- Let `P` be a centrally symmetric polytope such that no vertex lies in a proper face with a
vertex `v` and in a proper face with `-v`. Then `v ↦ -v` is a separated involution of the boundary
complex. -/
theorem isSeparatedInvolution_neg (hsymm : ∀ x ∈ P, -x ∈ P)
    (hsep : ∀ u v, {u, v} ∈ boundaryComplex P → {u, -v} ∉ boundaryComplex P) :
    IsSeparatedInvolution (boundaryComplex P) (fun v => -v) where
  apply_apply v _ := neg_neg v
  image_mem σ hσ := by
    obtain ⟨hne, hV, F, hF, hFP, hσF⟩ := mem_boundaryComplex.mp hσ
    have hP : (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) '' P = P := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hsymm y hy
      · exact fun hx => ⟨-x, hsymm x hx, neg_neg x⟩
    have hF' := hF.image_affineEquiv (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv
    refine mem_boundaryComplex.mpr ⟨hne.image _, ?_, (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) '' F, ?_, ?_,
      ?_⟩
    · rw [← hP, ← image_extremePoints, Finset.coe_image]
      exact Set.image_mono hV
    · change Convex.IsFace ((LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) '' P) _ at hF'
      rwa [hP] at hF'
    · intro h
      exact hFP ((LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).injective.image_injective (h.trans hP.symm))
    · rw [Finset.coe_image]
      exact Set.image_mono hσF
  notMem := hsep

/-- **An M-sequence for centrally symmetric simplicial polytopes without a vertex that is joined to
two opposite vertices.** Let `P` be such a polytope of dimension `d ≥ 2`. The numbers `g_0 = 1`,
`g_1 = (h_1 - d - 2) / 2`, `g_i = ((h_i - binom d i) - (h_{i-1} - binom d (i - 1))) / 2` for
`2 ≤ i ≤ d / 2`, and `0` for `i > d / 2` are an M-sequence. -/
theorem exists_isMSequence_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd2 : 2 ≤ d) (hd : finrank ℝ (vectorSpan ℝ P) = d) (hsymm : ∀ x ∈ P, -x ∈ P)
    (hsep : ∀ u v, {u, v} ∈ boundaryComplex P → {u, -v} ∉ boundaryComplex P) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧ g 0 = 1 ∧
      2 * (g 1 : ℤ) = (boundaryComplex P).hNumber d 1 - d - 2 ∧
      (∀ i, 1 ≤ i → 2 * (i + 1) ≤ d → 2 * (g (i + 1) : ℤ) =
        ((boundaryComplex P).hNumber d (i + 1) - (d.choose (i + 1) : ℤ)) -
          ((boundaryComplex P).hNumber d i - (d.choose i : ℤ))) ∧
      ∀ i, d < 2 * i → g i = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
    (isCombinatorialSphere_boundaryComplex hP hsimp (by omega) hd)
  have h := exists_isMSequence_of_homeomorph_sphere (isSeparatedInvolution_neg hsymm hsep)
    (finite_boundaryComplex hP) (by omega) e
  exact_mod_cast h

/-- **Lower bounds for centrally symmetric simplicial polytopes without a vertex that is joined to
two opposite vertices**: `h_{i+1} - h_i ≥ binom d (i + 1) - binom d i` for `i + 1 ≤ d / 2`. R. P.
Stanley (1987) proved these bounds for all centrally symmetric simplicial polytopes. -/
theorem choose_sub_choose_le_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : finrank ℝ (vectorSpan ℝ P) = d) (hsymm : ∀ x ∈ P, -x ∈ P)
    (hsep : ∀ u v, {u, v} ∈ boundaryComplex P → {u, -v} ∉ boundaryComplex P) {i : ℕ}
    (hi : 2 * (i + 1) ≤ d) : (d.choose (i + 1) : ℤ) - (d.choose i : ℤ) ≤
      (boundaryComplex P).hNumber d (i + 1) - (boundaryComplex P).hNumber d i := by
  have h := exists_isMSequence_boundaryComplex hP hsimp (by omega) hd hsymm hsep
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact choose_sub_choose_le_aux (h := (boundaryComplex P).hNumber (n + 1)) (hNumber_zero ..)
    (by exact_mod_cast h) hi

end Polytope

end TopComb.SymmetricSpheres

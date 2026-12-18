module

public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Finitely many components of the strata near an orbit

Lemma IV.3.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 182: for a compact Lie group `G` acting locally smoothly on `X`, every point (hence
every orbit) has an invariant open neighbourhood `U` such that, for every subgroup `K`, the part
`U ∩ X_(K)` of the stratum of type `G/K` has only finitely many connected components.

## Main results

* `IsFiniteUnionPreconnected`: a set is a finite union of preconnected sets; such a set has
  finitely many connected components (`IsFiniteUnionPreconnected.finite_connectedComponents`);
* `isFiniteUnionPreconnected_orthogonal`: for a continuous orthogonal representation of a compact
  Lie group `K` on `ℝᵐ`, each set of points of a given orbit type is a finite union of
  preconnected sets;
* `IsLocallySmooth.exists_finite_connectedComponents`: Lemma IV.3.4.

## Method

The orthogonal case is proved by induction on `m`, following the book: the unit sphere carries
linear slices of dimension less than `m`, so by induction each stratum of a tube `K(S)` over such
a slice is a finite union of preconnected sets (an image of `K × W` with `K` having finitely many
components); finitely many such tubes cover the compact sphere, and each stratum of `ℝᵐ` other
than the origin is the image of the corresponding stratum of the sphere times `(0, ∞)`. The same
tube argument then gives the result near any orbit of a locally smooth action.
-/

@[expose] public section

open Set Topology MulAction Function

open scoped Pointwise

namespace TopComb

/-! ### Finite unions of preconnected sets -/

section FiniteUnion

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set is a finite union of preconnected sets. -/
def IsFiniteUnionPreconnected (A : Set X) : Prop :=
  ∃ F : Set (Set X), F.Finite ∧ (∀ P ∈ F, IsPreconnected P) ∧ ⋃₀ F = A

/-- A preconnected set is a finite union of preconnected sets. -/
theorem isFiniteUnionPreconnected_of_isPreconnected {A : Set X} (hA : IsPreconnected A) :
    IsFiniteUnionPreconnected A :=
  ⟨{A}, finite_singleton A, fun _ hP => (mem_singleton_iff.1 hP) ▸ hA, sUnion_singleton A⟩

/-- A finite union of finite unions of preconnected sets is one. -/
theorem IsFiniteUnionPreconnected.iUnion {ι : Type*} [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsFiniteUnionPreconnected (A i)) : IsFiniteUnionPreconnected (⋃ i, A i) := by
  choose F hF hP hU using hA
  refine ⟨⋃ i, F i, finite_iUnion hF, fun P hP' => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hP'
    exact hP i P hi
  · rw [sUnion_iUnion]
    exact iUnion_congr hU

/-- A finite union of finite unions of preconnected sets is one. -/
theorem IsFiniteUnionPreconnected.biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {A : ι → Set X} (hA : ∀ i ∈ s, IsFiniteUnionPreconnected (A i)) :
    IsFiniteUnionPreconnected (⋃ i ∈ s, A i) := by
  have := hs.to_subtype
  rw [biUnion_eq_iUnion]
  exact IsFiniteUnionPreconnected.iUnion fun i => hA i i.2

/-- The union of two finite unions of preconnected sets is one. -/
theorem IsFiniteUnionPreconnected.union {A B : Set X} (hA : IsFiniteUnionPreconnected A)
    (hB : IsFiniteUnionPreconnected B) : IsFiniteUnionPreconnected (A ∪ B) := by
  rw [union_eq_iUnion]
  exact IsFiniteUnionPreconnected.iUnion fun b => by cases b <;> assumption

/-- The image of a finite union of preconnected sets under a map continuous on it. -/
theorem IsFiniteUnionPreconnected.image {A : Set X} (hA : IsFiniteUnionPreconnected A)
    {f : X → Y} (hf : ContinuousOn f A) : IsFiniteUnionPreconnected (f '' A) := by
  obtain ⟨F, hF, hP, rfl⟩ := hA
  refine ⟨(f '' ·) '' F, hF.image _, ?_, ?_⟩
  · rintro _ ⟨P, hPF, rfl⟩
    exact (hP P hPF).image f (hf.mono (subset_sUnion_of_mem hPF))
  · simp only [sUnion_image, image_sUnion]

/-- The product of two finite unions of preconnected sets is one. -/
theorem IsFiniteUnionPreconnected.prod {A : Set X} {B : Set Y} (hA : IsFiniteUnionPreconnected A)
    (hB : IsFiniteUnionPreconnected B) : IsFiniteUnionPreconnected (A ×ˢ B) := by
  obtain ⟨F, hF, hP, rfl⟩ := hA
  obtain ⟨F', hF', hP', rfl⟩ := hB
  refine ⟨(fun p : Set X × Set Y => p.1 ×ˢ p.2) '' (F ×ˢ F'), (hF.prod hF').image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hP _ hp.1).prod (hP' _ hp.2)
  · ext ⟨x, y⟩
    simp only [sUnion_image, mem_iUnion, mem_prod, mem_sUnion, exists_prop, Prod.exists]
    exact ⟨fun ⟨P, Q, ⟨hPF, hQF⟩, hx, hy⟩ => ⟨⟨P, hPF, hx⟩, ⟨Q, hQF, hy⟩⟩,
      fun ⟨⟨P, hPF, hx⟩, ⟨Q, hQF, hy⟩⟩ => ⟨P, Q, ⟨hPF, hQF⟩, hx, hy⟩⟩

/-- A subsingleton is a finite union of preconnected sets. -/
theorem isFiniteUnionPreconnected_of_subsingleton {A : Set X} (hA : A.Subsingleton) :
    IsFiniteUnionPreconnected A :=
  isFiniteUnionPreconnected_of_isPreconnected (Set.Subsingleton.isPreconnected hA)

/-- A compact, locally connected space is a finite union of preconnected sets. -/
theorem isFiniteUnionPreconnected_univ [CompactSpace X] [LocallyConnectedSpace X] :
    IsFiniteUnionPreconnected (univ : Set X) := by
  refine ⟨range fun c : ConnectedComponents X => ConnectedComponents.mk ⁻¹' {c},
    finite_range _, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    show IsPreconnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isPreconnected_connectedComponent
  · rw [sUnion_range, ← preimage_iUnion, iUnion_of_singleton, preimage_univ]

/-- **Finitely many components.** A finite union of preconnected sets has only finitely many
connected components. -/
theorem IsFiniteUnionPreconnected.finite_connectedComponents {A : Set X}
    (hA : IsFiniteUnionPreconnected A) : Finite (ConnectedComponents A) := by
  obtain ⟨F, hF, hP, rfl⟩ := hA
  have := hF.to_subtype
  set r := surjInv (ConnectedComponents.surjective_coe (α := ⋃₀ F))
  have hr : ∀ c, ConnectedComponents.mk (r c) = c :=
    surjInv_eq (ConnectedComponents.surjective_coe (α := ⋃₀ F))
  have hmem : ∀ c, ∃ P ∈ F, ((r c : ⋃₀ F) : X) ∈ P := fun c => mem_sUnion.1 (r c).2
  choose P hPF hrP using hmem
  refine Finite.of_injective (fun c => (⟨P c, hPF c⟩ : F)) fun c c' hcc => ?_
  have hPc : P c = P c' := congrArg Subtype.val hcc
  -- the piece `P c`, seen in the subspace `⋃₀ F`, is preconnected
  set Q : Set (⋃₀ F) := Subtype.val ⁻¹' P c
  have hQ : IsPreconnected Q := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact subset_sUnion_of_mem (hPF c))]
    exact hP _ (hPF c)
  have hc : r c ∈ Q := hrP c
  have hc' : r c' ∈ Q := by
    change ((r c' : ⋃₀ F) : X) ∈ P c
    rw [hPc]
    exact hrP c'
  rw [← hr c, ← hr c']
  exact ConnectedComponents.coe_eq_coe'.2 (hQ.subset_connectedComponent hc' hc)

end FiniteUnion

/-! ### Strata of a tube -/

section Tube

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **Strata of a linear tube.** Let `S` be a linear slice of dimension `m` at `x` for an action
of a compact Lie group `G`, and suppose that for every continuous orthogonal representation of
`G_x` on `ℝᵐ` each set of points of one orbit type is a finite union of preconnected sets. Then
for every orbit type `T` of `G`, the points of type `T` of the tube `G(S)` form a finite union
of preconnected sets. -/
theorem IsLinearSliceOfDim.isFiniteUnionPreconnected
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {x : X} {S : Set X} {m : ℕ}
    (hS : IsLinearSliceOfDim G x S m)
    (hQ : ∀ ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ, Continuous ρ →
      ∀ T : OrbitType (stabilizer G x), letI := orthogonalMulAction ρ
      IsFiniteUnionPreconnected {v : EuclideanSpace ℝ (Fin m) | orbitTypeOf _ v = T})
    (T : OrbitType G) :
    IsFiniteUnionPreconnected ((univ : Set G) • S ∩ {y | orbitTypeOf G y = T}) := by
  have := hG.isTopologicalGroup
  have := compactSpace_stabilizer (G := G) x
  set K := stabilizer G x
  obtain ⟨hsl, ρ, e, hρ, he⟩ := hS
  let _ := orthogonalMulAction ρ
  have he' : ∀ (k : K) (v : EuclideanSpace ℝ (Fin m)), (e.symm (k • v) : X) = (k : G) • e.symm v :=
    he
  have htype : ∀ v : EuclideanSpace ℝ (Fin m),
      orbitTypeOf G (e.symm v : X) = orbitTypeMap K.subtype (orbitTypeOf K v) := fun v => by
    rw [orbitTypeOf, stabilizer_coe_symm e hsl he' v]
    rfl
  set R : Set (OrbitType K) :=
    range (orbitTypeOf K : EuclideanSpace ℝ (Fin m) → OrbitType K) ∩
      {T' | orbitTypeMap K.subtype T' = T}
  have hR : R.Finite :=
    (finite_range_orbitTypeOf_orthogonalMulAction ρ (isFiniteDimRealLieGroup_stabilizer hG x)
      hρ).subset inter_subset_left
  set W := ⋃ T' ∈ R, {v : EuclideanSpace ℝ (Fin m) | orbitTypeOf K v = T'}
  have hW : IsFiniteUnionPreconnected W :=
    IsFiniteUnionPreconnected.biUnion hR fun T' _ => hQ ρ hρ T'
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hG
  have hc : Continuous fun p : G × EuclideanSpace ℝ (Fin m) => p.1 • (e.symm p.2 : X) :=
    continuous_fst.smul (continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd))
  have heq : (univ : Set G) • S ∩ {y | orbitTypeOf G y = T} =
      (fun p : G × EuclideanSpace ℝ (Fin m) => p.1 • (e.symm p.2 : X)) '' (univ ×ˢ W) := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyT⟩
      obtain ⟨g, v, rfl⟩ := exists_eq_smul_coe_symm (G := G) e hy
      refine ⟨(g, v), ⟨mem_univ g, ?_⟩, rfl⟩
      have hT : orbitTypeMap K.subtype (orbitTypeOf K v) = T := by
        rw [← htype, ← orbitTypeOf_smul (G := G) g]
        exact hyT
      exact mem_biUnion (x := orbitTypeOf K v) ⟨mem_range_self v, hT⟩ rfl
    · rintro _ ⟨⟨g, v⟩, ⟨-, hv⟩, rfl⟩
      obtain ⟨T', ⟨-, hT'⟩, hvT'⟩ := mem_iUnion₂.1 hv
      refine ⟨smul_mem_smul (mem_univ g) (e.symm v).2, ?_⟩
      change orbitTypeOf G (g • (e.symm v : X)) = T
      rw [orbitTypeOf_smul, htype, show orbitTypeOf K v = T' from hvT']
      exact hT'
  rw [heq]
  exact (isFiniteUnionPreconnected_univ.prod hW).image hc.continuousOn

end Tube

/-! ### Orthogonal representations -/

universe u

/-- **Strata of an orthogonal representation.** For a continuous orthogonal representation of a
compact Lie group `K` on `ℝᵐ`, the points of any one orbit type form a finite union of
preconnected sets. The proof is by induction on `m` over all compact Lie groups, through the
linear slices on the unit sphere. -/
theorem isFiniteUnionPreconnected_orthogonal : ∀ (m : ℕ) (K : Type u) [Group K]
    [TopologicalSpace K] [CompactSpace K], TopologicalGroup.IsFiniteDimRealLieGroup K →
    ∀ ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ, Continuous ρ → ∀ T : OrbitType K,
      letI := orthogonalMulAction ρ
      IsFiniteUnionPreconnected {v : EuclideanSpace ℝ (Fin m) | orbitTypeOf K v = T} := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro K _ _ _ hK ρ hρ T
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := continuousSMul_orthogonalMulAction ρ hρ
  set h := isLinearIsometricAction_orthogonalMulAction ρ with hh
  by_cases h0 : ∀ v : EuclideanSpace ℝ (Fin m), v = 0
  · exact isFiniteUnionPreconnected_of_subsingleton fun v _ w _ => (h0 v).trans (h0 w).symm
  push Not at h0
  obtain ⟨v₀, hv₀⟩ := h0
  have : Nonempty h.sphere := ⟨⟨_, h.inv_norm_smul_mem_sphere hv₀⟩⟩
  -- the stratum of type `T` on the unit sphere
  have hsph : IsFiniteUnionPreconnected {s : h.sphere | orbitTypeOf K s = T} := by
    choose S k hk hS using exists_isLinearSliceOfDim_orthogonalSphere ρ hK hρ
    have hU : ∀ s, IsOpen ((univ : Set K) • S s) := fun s =>
      ((isSlice_iff (hS s).1.mem).1 (hS s).1).2.1
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun s => (univ : Set K) • S s) hU
      fun s _ => mem_iUnion.2 ⟨s, subset_saturation (S s) (hS s).1.mem⟩
    have heq : {s : h.sphere | orbitTypeOf K s = T} =
        ⋃ s ∈ (t : Set h.sphere), (univ : Set K) • S s ∩ {s | orbitTypeOf K s = T} := by
      refine Subset.antisymm (fun s hs => ?_) (iUnion₂_subset fun _ _ => inter_subset_right)
      obtain ⟨s', hs', hss'⟩ := mem_iUnion₂.1 (ht (mem_univ s))
      exact mem_biUnion hs' ⟨hss', hs⟩
    rw [heq]
    refine IsFiniteUnionPreconnected.biUnion t.finite_toSet fun s _ => ?_
    have := compactSpace_stabilizer (G := K) s
    exact (hS s).isFiniteUnionPreconnected hK
      (IH (k s) (hk s) _ (isFiniteDimRealLieGroup_stabilizer hK s)) T
  -- the stratum on `ℝᵐ`: the origin, and the rays over the stratum on the sphere
  have hray : ∀ (s : h.sphere) {r : ℝ}, 0 < r →
      orbitTypeOf K (r • (s : EuclideanSpace ℝ (Fin m))) = orbitTypeOf K s := by
    intro s r hr
    have hne : r • (s : EuclideanSpace ℝ (Fin m)) ≠ 0 :=
      smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [h.norm_coe_sphere]; exact one_ne_zero))
    rw [orbitTypeOf, orbitTypeOf, ← h.stabilizer_sphereProj hne, h.sphereProj_coe_smul s hr]
  have heq : {v : EuclideanSpace ℝ (Fin m) | orbitTypeOf K v = T} =
      ({v | v = 0 ∧ orbitTypeOf K v = T}) ∪
        (fun p : h.sphere × ℝ => p.2 • (p.1 : EuclideanSpace ℝ (Fin m))) ''
          ({s : h.sphere | orbitTypeOf K s = T} ×ˢ Ioi 0) := by
    refine Subset.antisymm (fun v hv => ?_) (union_subset (fun v hv => hv.2) ?_)
    · rcases eq_or_ne v 0 with h0 | h0
      · exact Or.inl ⟨h0, hv⟩
      · refine Or.inr ⟨(h.sphereProj v, ‖v‖), ⟨?_, norm_pos_iff.2 h0⟩, h.norm_smul_sphereProj v⟩
        change OrbitType.mk _ = T
        rw [h.stabilizer_sphereProj h0]
        exact hv
    · rintro _ ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
      change orbitTypeOf K (r • (s : EuclideanSpace ℝ (Fin m))) = T
      rw [hray s hr]
      exact hs
  rw [heq]
  refine IsFiniteUnionPreconnected.union
    (isFiniteUnionPreconnected_of_subsingleton fun v hv w hw => hv.1.trans hw.1.symm) ?_
  exact (hsph.prod (isFiniteUnionPreconnected_of_isPreconnected isPreconnected_Ioi)).image
    ((continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).continuousOn)

/-! ### Lemma IV.3.4 -/

section Theorem

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **Finitely many components of the strata near an orbit** (Bredon, *Introduction to Compact
Transformation Groups*, Lemma IV.3.4 (p. 182)). Let a compact Lie group `G` act locally smoothly
on `X`. Then every point `x` has an invariant open neighbourhood `U` such that for every subgroup
`K` of `G`, the set `U ∩ X_(K)` of points of `U` of type `G/K` has only finitely many connected
components. -/
theorem IsLocallySmooth.exists_finite_connectedComponents
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∀ (g : G), ∀ y ∈ U, g • y ∈ U) ∧
      ∀ K : Subgroup G, Finite (ConnectedComponents (U ∩ pointsOfType G K : Set X)) := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, hS⟩ := isLinearSlice_iff_exists_isLinearSliceOfDim.1 hS
  have := compactSpace_stabilizer (G := G) x
  refine ⟨(univ : Set G) • S, ((isSlice_iff hS.1.mem).1 hS.1).2.1,
    subset_saturation S hS.1.mem, fun g y hy => (saturation G S).smul_mem g hy, fun K => ?_⟩
  exact (hS.isFiniteUnionPreconnected hG (isFiniteUnionPreconnected_orthogonal m _
    (isFiniteDimRealLieGroup_stabilizer hG x)) (OrbitType.mk K)).finite_connectedComponents

end Theorem

end TopComb

module

public import TopComb.ChernCharacter.ProjectiveBundleSpaces
public import TopComb.TransformationGroups.OrbitSpace

/-!
# The splitting principle

Let `E` be a complex vector bundle of rank `r` over an arbitrary space `X`, given as a family of
projections of `V`. There are a space `Y`, a map `f : Y → X` that is injective in cohomology with
coefficients in any commutative ring, and a decomposition of `f^*E` into `r` line bundles in `V`.
The space `Y` is compact, a Hausdorff space, connected or path connected if `X` is, and has
finite-dimensional cohomology with coefficients in a field if `X` has.

* `IsSplittingMap`: the properties of the map `f`, preserved by compositions;
* `ComplexProjectionBundle.HasRank.isSplittingMap_toBase`: the projection of a projective bundle;
* `ComplexProjectionBundle.HasRank.exists_isLineSum`: **the splitting principle**;
* `ComplexProjectionBundle.exists_isLineSum_pair`: the same for two bundles.

Identities between characteristic classes follow by `IsSplittingMap.evenMap_injective` and
`IsLineSum.chernPoly_eq`, `IsLineSum.evenPowerSum_eq`, `IsLineSum.classSeries_eq`.
See A. Hatcher, *Vector Bundles and K-Theory*, Section 3.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Topology

namespace TopComb

/-- **Splitting maps**: surjective maps `f : Y → X` that are injective in cohomology, with
topological properties of `X` that carry over to `Y`. -/
structure IsSplittingMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y, X)) :
    Prop where
  surjective : Function.Surjective f
  injective : ∀ (K : Type) [CommRing K] (n : ℕ),
    Function.Injective (cohomologyMap (K := K) (TopCat.ofHom f) n)
  compactSpace : CompactSpace X → CompactSpace Y
  t2Space : T2Space X → T2Space Y
  connectedSpace : ConnectedSpace X → ConnectedSpace Y
  pathConnectedSpace : PathConnectedSpace X → PathConnectedSpace Y
  finiteDimensional : ∀ (K : Type) [Field K],
    (∀ n, FiniteDimensional K (CohomologyGroup K (TopCat.of X) n)) →
      ∀ n, FiniteDimensional K (CohomologyGroup K (TopCat.of Y) n)

namespace IsSplittingMap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem id : IsSplittingMap (.id X) where
  surjective := Function.surjective_id
  injective _ _ n a b h :=
    (cohomologyMap_id n a).symm.trans (h.trans (cohomologyMap_id n b))
  compactSpace := _root_.id
  t2Space := _root_.id
  connectedSpace := _root_.id
  pathConnectedSpace := _root_.id
  finiteDimensional _ _ h := h

theorem comp {f : C(Y, X)} {g : C(Z, Y)} (hf : IsSplittingMap f) (hg : IsSplittingMap g) :
    IsSplittingMap (f.comp g) where
  surjective := hf.surjective.comp hg.surjective
  injective K _ n a b h := by
    have h₁ (c) : cohomologyMap (K := K) (TopCat.ofHom (f.comp g)) n c =
        cohomologyMap (TopCat.ofHom g) n (cohomologyMap (TopCat.ofHom f) n c) :=
      cohomologyMap_comp (TopCat.ofHom g) (TopCat.ofHom f) n c
    rw [h₁, h₁] at h
    exact hf.injective K n (hg.injective K n h)
  compactSpace h := hg.compactSpace (hf.compactSpace h)
  t2Space h := hg.t2Space (hf.t2Space h)
  connectedSpace h := hg.connectedSpace (hf.connectedSpace h)
  pathConnectedSpace h := hg.pathConnectedSpace (hf.pathConnectedSpace h)
  finiteDimensional K _ h := hg.finiteDimensional K (hf.finiteDimensional K h)

/-- A splitting map is injective on the even cohomology. -/
theorem evenMap_injective {f : C(Y, X)} (hf : IsSplittingMap f) (K : Type) [CommRing K] :
    Function.Injective (evenMap (K := K) (TopCat.ofHom f)) := fun x y h ↦
  EvenCohomology.ext fun i ↦ hf.injective K (2 * i) (by
    have h₁ := congrArg (fun z ↦ z.val (2 * i)) h
    simp only [val_evenMap, cohomologyRingMap_apply] at h₁
    exact h₁)

end IsSplittingMap

namespace ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {E : ComplexProjectionBundle X V} {r : ℕ}

/-! ### The projective bundle -/

/-- The unit sphere bundle over a compact space is compact. -/
theorem compactSpace_sph (E : ComplexProjectionBundle X V) [CompactSpace X] :
    CompactSpace E.Sph := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have h : IsCompact {z : X × V | E.pr z.1 z.2 = z.2 ∧ ‖z.2‖ = 1} := by
    refine (isCompact_univ.prod (isCompact_sphere (0 : V) 1)).of_isClosed_subset ?_ ?_
    · have h1 : Continuous fun z : X × V ↦ E.pr z.1 z.2 :=
        (E.pr.continuous.comp continuous_fst).clm_apply continuous_snd
      exact (isClosed_eq h1 continuous_snd).inter (isClosed_eq continuous_snd.norm continuous_const)
    · exact fun z hz ↦ ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 hz.2⟩
  exact isCompact_iff_compactSpace.1 h

omit [FiniteDimensional ℂ V] in
/-- The unit vectors of a fibre of positive dimension form a connected set. -/
theorem HasRank.isConnected_pt_preimage (hr : E.HasRank (r + 1)) (x : X) :
    IsConnected (Sph.pt ⁻¹' {x} : Set E.Sph) := by
  have h₁ : 1 < Module.rank ℝ (E.fiber x) := by
    have hd : 0 < finrank ℂ (E.fiber x) := by rw [hr x]; exact r.succ_pos
    have : FiniteDimensional ℂ (E.fiber x) := FiniteDimensional.of_finrank_pos hd
    have : FiniteDimensional ℝ (E.fiber x) := FiniteDimensional.complexToReal _
    have h₂ := finrank_real_of_complex (E.fiber x)
    rw [← finrank_eq_rank]
    exact_mod_cast (by omega : 1 < finrank ℝ (E.fiber x))
  have h₂ := isConnected_sphere h₁ (0 : E.fiber x) zero_le_one
  have : ConnectedSpace (Metric.sphere (0 : E.fiber x) 1) := isConnected_iff_connectedSpace.1 h₂
  let s : Metric.sphere (0 : E.fiber x) 1 → E.Sph := fun v ↦
    .of x v.1.1 v.1.2 (mem_sphere_zero_iff_norm.1 v.2)
  have hs : Continuous s := Sph.continuous_iff.2
    ⟨continuous_const, continuous_subtype_val.comp continuous_subtype_val⟩
  have h₃ : Sph.pt ⁻¹' {x} = Set.range s := by
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain rfl : z.pt = x := hz
      exact ⟨⟨⟨z.vec, z.vec_mem⟩, mem_sphere_zero_iff_norm.2 z.norm_vec⟩, Sph.ext rfl rfl⟩
    · rintro ⟨v, rfl⟩
      rfl
  rw [h₃]
  exact isConnected_range hs

omit [FiniteDimensional ℂ V] in
/-- The unit sphere bundle of a bundle of positive rank over a connected space is connected. -/
theorem HasRank.connectedSpace_sph (hr : E.HasRank (r + 1)) [ConnectedSpace X] :
    ConnectedSpace E.Sph := by
  have hq : IsOpenQuotientMap (Sph.pt : E.Sph → X) :=
    ⟨hr.pt_surjective, Sph.continuous_pt, Sph.isOpenMap_pt⟩
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨z₀, -⟩ := hr.pt_surjective x₀
  have : PreconnectedSpace E.Sph := preconnectedSpace_of_forall_constant fun f hf z w ↦ by
    have h : Function.FactorsThrough f (Sph.pt : E.Sph → X) := fun a b hab ↦
      (hr.isConnected_pt_preimage b.pt).isPreconnected.constant hf.continuousOn hab rfl
    let f' : C(X, Bool) := hq.isQuotientMap.lift (f := ⟨Sph.pt, Sph.continuous_pt⟩) ⟨f, hf⟩ h
    have h' (a : E.Sph) : f' a.pt = f a := DFunLike.congr_fun
      (hq.isQuotientMap.lift_comp (f := ⟨Sph.pt, Sph.continuous_pt⟩) ⟨f, hf⟩ h) a
    rw [← h', ← h']
    exact (isPreconnected_univ (α := X)).constant f'.continuous.continuousOn (Set.mem_univ _)
      (Set.mem_univ _)
  exact { toNonempty := ⟨z₀⟩ }

/-- **The projection of the projective bundle** of a bundle of positive rank is injective in
cohomology. -/
theorem HasRank.isSplittingMap_toBase (hr : E.HasRank (r + 1)) : IsSplittingMap E.toBase where
  surjective x := by
    obtain ⟨z, rfl⟩ := hr.pt_surjective x
    exact ⟨E.line z, E.toBase_line z⟩
  injective K _ n a b h := by
    have h₁ : Function.Injective (cohomologyRingMap (K := K) (TopCat.ofHom E.toBase)) := by
      intro x y hxy
      have h₂ := (hr.bijective_sum_taut K).1 (a₁ := Pi.single 0 x) (a₂ := Pi.single 0 y) ?_
      · simpa using congrFun h₂ 0
      · simp only
        rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0, Pi.single_eq_same, Pi.single_eq_same,
          hxy]
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, map_zero, zero_mul]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, map_zero, zero_mul]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
    refine DirectSum.of_injective n (h₁ ?_)
    exact (cohomologyRingMap_of _ n a).trans
      ((congrArg _ h).trans (cohomologyRingMap_of _ n b).symm)
  compactSpace _ := by
    have := E.compactSpace_sph
    exact E.isOrbitMap_line.surjective.compactSpace E.line.continuous
  t2Space _ := by
    have : T2Space E.Sph := inferInstanceAs (T2Space {_z : X × V // _})
    exact t2Space_orbitRel_quotient
  connectedSpace _ := by
    have := hr.connectedSpace_sph
    exact E.isOrbitMap_line.surjective.connectedSpace E.line.continuous
  pathConnectedSpace _ := by
    have := hr.pathConnectedSpace_sph
    exact E.isOrbitMap_line.surjective.pathConnectedSpace E.line.continuous
  finiteDimensional K _ h := hr.finiteDimensional_projective K h

omit [FiniteDimensional ℂ V] in
/-- The tautological line bundle lies in the pullback of `E`. -/
theorem fiber_tautLine_le (E : ComplexProjectionBundle X V) (y : E.Projective) :
    E.tautLine.fiber y ≤ (E.pullback E.toBase).fiber y := by
  obtain ⟨z, rfl⟩ := E.isOrbitMap_line.surjective y
  intro v hv
  obtain ⟨c, rfl⟩ := (mem_orbitLine _ _ _ _).1 hv
  rw [fiber_pullback, toBase_line]
  exact Submodule.smul_mem _ c z.vec_mem

/-! ### The splitting principle -/

/-- **The splitting principle.** For a complex vector bundle `E` of rank `r` over `X` there is a map
`f : Y → X`, injective in cohomology with all coefficients, such that `f^*E` is the orthogonal sum
of `r` line bundles. The space `Y` is compact, Hausdorff or connected if `X` is. -/
theorem HasRank.exists_isLineSum (hr : E.HasRank r) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (f : C(Y, X)) (L : Fin r → ComplexProjectionBundle Y V),
      IsSplittingMap f ∧ IsLineSum (E.pullback f) L := by
  induction r generalizing X with
  | zero =>
    refine ⟨X, _, .id X, Fin.elim0, .id, ⟨⟨fun i ↦ i.elim0, fun x v ↦ ?_⟩, fun i ↦ i.elim0⟩⟩
    have h : E.fiber x = ⊥ := Submodule.finrank_eq_zero.1 (hr x)
    rw [Fin.sum_univ_zero]
    exact (Submodule.mem_bot ℂ).1 (h ▸ E.pr_mem x v)
  | succ r ih =>
    have h₀ := E.fiber_tautLine_le
    have h₁ : ((E.pullback E.toBase).diff E.tautLine h₀).HasRank r :=
      HasRank.diff (r := 1) (by rw [add_comm]; exact hr.pullback _) E.hasRank_tautLine h₀
    obtain ⟨Y, _, g, L, hg, hL⟩ := ih h₁
    refine ⟨Y, _, E.toBase.comp g, Fin.cons (E.tautLine.pullback g) L,
      hr.isSplittingMap_toBase.comp hg, ⟨?_, fun i ↦ ?_⟩⟩
    · exact IsOrthogonalSum.cons (E := E.pullback (E.toBase.comp g))
        (F₀ := E.tautLine.pullback g) (fun y ↦ h₀ (g y)) hL.toIsOrthogonalSum
    · cases i using Fin.cases with
      | zero => exact E.hasRank_tautLine.pullback g
      | succ i => exact hL.hasRank_one i

/-- **The splitting principle for two bundles.** -/
theorem exists_isLineSum_pair (hr : E.HasRank r) {F : ComplexProjectionBundle X W} {s : ℕ}
    (hs : F.HasRank s) : ∃ (Y : Type) (_ : TopologicalSpace Y) (f : C(Y, X))
      (L : Fin r → ComplexProjectionBundle Y V) (M : Fin s → ComplexProjectionBundle Y W),
      IsSplittingMap f ∧ IsLineSum (E.pullback f) L ∧ IsLineSum (F.pullback f) M := by
  obtain ⟨Y, _, f, L, hf, hL⟩ := hr.exists_isLineSum
  obtain ⟨Z, _, g, M, hg, hM⟩ := (hs.pullback f).exists_isLineSum
  exact ⟨Z, _, f.comp g, fun i ↦ (L i).pullback g, M, hf.comp hg, hL.pullback g, hM⟩

end ComplexProjectionBundle

end TopComb

module

public import TopComb.BrieskornFibres.CollaredInterior
public import TopComb.CircleBoundaryIndex.InteriorManifold
public import TopComb.CircleBoundaryIndex.Fillings
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.SemifreeSpheres.HomotopySpheres
public import TopComb.SemifreeCorollaries.ConeManifolds

@[expose] public section

/-!
# Fillings with a cone over the boundary

Let `W` be a compact smooth manifold with a smooth circle action whose boundary `S` is diffeomorphic
to the standard sphere. The union `Y` of `W` and the cone over `S` is a closed smooth manifold with
a continuous circle action, which is the cone of the action on `S` near the vertex `y₀`.

* `TopComb.SemifreeCorollaries.exists_cupIndex_eq`: the index of the union of two open subsets of
  which one is contractible;
* `TopComb.SemifreeCorollaries.exists_homeomorph_cone`: the cone of an action which is topologically
  equivalent to an orthogonal action is topologically equivalent to a representation;
* `TopComb.SemifreeCorollaries.exists_manifold_of_filling`: the manifold `Y`; `Y ∖ y₀` is homotopy
  equivalent to `W`, the index of `Y` is the index of `W`, and the action on `Y` is locally smooth
  if the action on `S` is topologically equivalent to an orthogonal action.
-/

noncomputable section

open Set Function Topology Module Metric Manifold TauCeti ContinuousMap
open scoped ContDiff Manifold

namespace TopComb.SemifreeCorollaries

open FramedManifolds SemifreeSpheres

section Index

/-- If `V` is contractible, then `Hⁱ(Y, V; ℝ) → Hⁱ(Y; ℝ)` is bijective for `i ≥ 2`. -/
theorem bijective_toAbs_of_contractible {Y : Type} [TopologicalSpace Y] (V : Set Y)
    [ContractibleSpace V] (i : ℕ) : Bijective (toAbs (k := ℝ) V (i + 2)) := by
  have h₁ : Subsingleton (AbsH ℝ V (i + 1)) :=
    subsingleton_cohomologyGroup_of_contractible ℝ (TopCat.of V) i.succ_ne_zero
  have h₂ : Subsingleton (AbsH ℝ V (i + 2)) :=
    subsingleton_cohomologyGroup_of_contractible ℝ (TopCat.of V) (i + 1).succ_ne_zero
  exact ⟨injective_toAbs _ rfl, fun x =>
    (absPull_val_eq_zero_iff _ _ x).1 (Subsingleton.elim _ _)⟩

/-- **The index of a union with a contractible open subset.** Let `Y` be the union of the images of
an open embedding `s : X → Y` and of a contractible open subset `V`. Then the index of `(X, s⁻¹(V))`
with respect to a functional is the index of `Y` with respect to a functional. -/
theorem exists_cupIndex_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : X → Y}
    (hs : IsOpenEmbedding s) {V : Set Y} (hV : IsOpen V) [ContractibleSpace V]
    (hc : ∀ z, z ∈ range s ∨ z ∈ V) {A : Set X} (hA : ∀ x, s x ∈ V ↔ x ∈ A) {i d : ℕ}
    (h : (i + 2) + (i + 2) = d) (ν : PairH ℝ X A d →ₗ[ℝ] ℝ) :
    ∃ μ : AbsH ℝ Y d →ₗ[ℝ] ℝ, FramedManifolds.cupIndex h μ = pairIndex A h ν := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have b (n : ℕ) := bijective_pairPull_of_union (k := ℝ) (e := ⟨s, hs.continuous⟩) hs hV hc hA n
  let P := LinearEquiv.ofBijective _ (b (d' + 2))
  let T := LinearEquiv.ofBijective _ (bijective_toAbs_of_contractible V d')
  refine ⟨(ν ∘ₗ P.toLinearMap) ∘ₗ T.symm.toLinearMap, ?_⟩
  rw [← pairIndex_comp_toAbs h (bijective_toAbs_of_contractible V i)]
  have h1 : ((ν ∘ₗ P.toLinearMap) ∘ₗ T.symm.toLinearMap) ∘ₗ toAbs V (d' + 2) =
      ν ∘ₗ P.toLinearMap := LinearMap.ext fun a =>
    congrArg (ν ∘ₗ P.toLinearMap) (T.symm_apply_apply a)
  rw [h1]
  exact pairIndex_comp_pairPull h _ _ (b (i + 2)) ν

end Index

section Cone

variable {m : ℕ} {S : Type} [TopologicalSpace S] [MulAction Circle S]
  (Ψ : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

theorem coneSMul_coe (g : Circle) (x : S) :
    coneSMul Ψ g (Ψ x : EuclideanSpace ℝ (Fin (m + 1))) = Ψ (g • x) := by
  have h : spherePoint (Ψ x : EuclideanSpace ℝ (Fin (m + 1))) = Ψ x := by
    conv_lhs => rw [← one_smul ℝ (Ψ x : EuclideanSpace ℝ (Fin (m + 1)))]
    exact spherePoint_smul one_pos _
  rw [coneSMul, h, Ψ.symm_apply_apply, norm_eq_of_mem_sphere, one_smul]

/-- **The cone of an orthogonal action.** If the action on `S` is topologically equivalent to an
orthogonal action on the sphere of the representation `ℂʳ × ℝᵏ`, then its cone is topologically
equivalent to the representation. -/
theorem exists_homeomorph_cone {r k : ℕ}
    (e : StandardRep r k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (F : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hF : ∀ (g : Circle) x, (F (g • x) : EuclideanSpace ℝ (Fin (m + 1))) = e (g • e.symm (F x))) :
    ∃ H : StandardRep r k ≃ₜ EuclideanSpace ℝ (Fin (m + 1)),
      ∀ (g : Circle) w, H (g • w) = coneSMul Ψ g (H w) := by
  let H := (Ψ.symm.trans F).sphereCone
  have hH {t : ℝ} (ht : 0 ≤ t) (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      H (t • (u : EuclideanSpace ℝ (Fin (m + 1)))) =
        t • (F (Ψ.symm u) : EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [Homeomorph.coe_sphereCone, sphereCone_smul_coe ht]
    rfl
  have key (g : Circle) (v : EuclideanSpace ℝ (Fin (m + 1))) :
      H (coneSMul Ψ g v) = e (g • e.symm (H v)) := by
    have h1 : H v = ‖v‖ • (F (Ψ.symm (spherePoint v)) : EuclideanSpace ℝ (Fin (m + 1))) := by
      conv_lhs => rw [← norm_smul_spherePoint v]
      exact hH (norm_nonneg v) _
    rw [coneSMul, hH (norm_nonneg v), Ψ.symm_apply_apply, hF, h1, e.symm.map_smul, smul_comm,
      e.map_smul]
  refine ⟨e.toHomeomorph.trans H.symm, fun g w => ?_⟩
  refine H.injective ?_
  rw [key]
  change H (H.symm (e (g • w))) = e (g • e.symm (H (H.symm (e w))))
  rw [H.apply_symm_apply, H.apply_symm_apply, e.symm_apply_apply]

end Cone

section Filling

variable {m : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S] [MulAction Circle S]
  [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [T2Space W]
  [CompactSpace W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [MulAction Circle W]
  [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W] [PathConnectedSpace W]

/-- **The union of a filling and a cone.** Let `W` be a connected filling of dimension `4n ≥ 4` of a
circle manifold `S` that is diffeomorphic to the standard sphere. The union `Y` of `W` and the cone
over `S` is a closed connected smooth manifold with a continuous circle action.
* The complement of the vertex `y₀` is homotopy equivalent to `W`.
* The index of `Y` is the index of `W`.
* If the action on `W` is semifree, then so is the action on `Y`.
* If the action on `S` is not trivial, then the action on `Y` is not trivial.
* If the action on `S` is topologically equivalent to an orthogonal action, then the action on `Y`
  is locally smooth. -/
theorem exists_manifold_of_filling {n : ℕ} (hn : 1 ≤ n) (hm : m + 1 = 4 * n)
    {o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m} {i : S → W}
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (hW : IsCircleFilling o i w)
    (Ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) Y)
      (_ : MulAction Circle Y) (y₀ : Y) (μ : AbsH ℝ Y (m + 1) →ₗ[ℝ] ℝ),
      T2Space Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Y ∧ ContinuousSMul Circle Y ∧
      Nonempty (↥({y₀}ᶜ : Set Y) ≃ₕ W) ∧
      FramedManifolds.cupIndex (m := 2 * n) (by omega) μ = fillingIndex hm w ∧
      ((∀ (c : Circle) (x : W), c • x = x → c = 1 ∨ x ∈ MulAction.fixedPoints Circle W) →
        ∀ (c : Circle) (y : Y), c • y = y → c = 1 ∨ y ∈ MulAction.fixedPoints Circle Y) ∧
      ((∃ (c : Circle) (x : S), c • x ≠ x) → ∃ (c : Circle) (y : Y), c • y ≠ y) ∧
      ((∃ (r k : ℕ) (e : StandardRep r k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
        (F : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), ∀ (g : Circle) x,
          (F (g • x) : EuclideanSpace ℝ (Fin (m + 1))) = e (g • e.symm (F x))) →
        IsLocallySmooth Circle Y) := by
  obtain ⟨X, _, _, _, _, e, c, he, hr, hM, hG, -, he', hi, hb, hc⟩ := exists_interiorManifold (𝓡 1)
    (.of_isSmoothEmbedding hW.isSmoothEmbedding) hW.range_eq hW.map_smul
  obtain ⟨h₁, e₁⟩ := hc c.size c.size_pos le_rfl
  have hb' : (c.shrink c.size_pos le_rfl).boundary = (𝓡∂ (m + 1)).boundary W := hb
  obtain ⟨ν, -, hν⟩ := (c.shrink c.size_pos le_rfl).exists_functional he hr hb'
    (d := 2 * n) (by omega) w
    ⟨fun x => ⟨i x, hW.range_eq ▸ mem_range_self x⟩,
      hW.isSmoothEmbedding.isEmbedding.continuous.subtype_mk _⟩ (fun y => hi y) _ hW.boundary_eq
  have hT : T2Space X := he.isEmbedding.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) W
  have : SecondCountableTopology X := he.isEmbedding.secondCountableTopology
  have : ContinuousSMul Circle X := ContMDiffSMul.continuousSMul (I := 𝓡 1)
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞
  have : ContinuousSMul Circle S := ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := 𝓡 m) ∞
  obtain ⟨Y, _, _, _, s₁, s₂, hY, hYc, hYM, hYs, o₁, o₂, a₁, a₂, hcov, hr₁, hr₂⟩ :=
    exists_coneManifold _ h₁ e₁ Ψ
  let E : X ≃ₕ W := (he.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).toHomotopyEquiv.trans (BrieskornFibres.interiorEquiv c).symm
  have : PathConnectedSpace X := E.symm.pathConnectedSpace
  have hV : ContractibleSpace (range s₂) :=
    o₂.isEmbedding.toHomeomorph.symm.contractibleSpace
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨μ, hμ⟩ := exists_cupIndex_eq (i := 2 * l) o₁ o₂.isOpen_range hcov hr₂ (by omega) ν
  have hY₀ (y : Y) (hy : y ≠ s₂ 0) : ∃ x, s₁ x = y := by
    have h : y ∈ range s₁ := hr₁ ▸ hy
    exact h
  have h0 (g : Circle) : g • s₂ 0 = s₂ 0 := by rw [← a₂, coneSMul_zero]
  refine ⟨Y, _, _, _, s₂ 0, μ, hY, hYc, ?_, hYM, hYs, ?_, hμ.trans hν, fun hs g y hy => ?_, ?_, ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty S›
    have h1 : s₂ (Ψ x : EuclideanSpace ℝ (Fin (m + 1))) ∈ range s₁ := by
      rw [hr₁]
      exact fun h => ne_zero_of_mem_unit_sphere (Ψ x) (o₂.injective h)
    refine connectedSpace_iff_univ.2 ?_
    rw [← eq_univ_of_forall (s := range s₁ ∪ range s₂) hcov]
    exact (isConnected_range o₁.continuous).union ⟨_, h1, mem_range_self _⟩
      (isConnected_range o₂.continuous)
  · exact ⟨((Homeomorph.setCongr hr₁).symm.trans
      o₁.isEmbedding.toHomeomorph.symm).toHomotopyEquiv.trans E⟩
  · by_cases hy0 : y = s₂ 0
    · exact .inr fun g => hy0 ▸ h0 g
    · obtain ⟨x, rfl⟩ := hY₀ y hy0
      have h1 : g • x = x := o₁.injective ((a₁ g x).trans hy)
      refine (hs g (e x) ((he' g x).symm.trans (congrArg e h1))).imp_right fun h2 g' => ?_
      exact (a₁ g' x).symm.trans (congrArg s₁ (he.injective ((he' g' x).trans (h2 g'))))
  · rintro ⟨g, x, hx⟩
    refine ⟨g, s₂ (Ψ x : EuclideanSpace ℝ (Fin (m + 1))), fun h => hx ?_⟩
    rw [← a₂] at h
    exact Ψ.injective (Subtype.ext ((coneSMul_coe Ψ.toHomeomorph g x).symm.trans (o₂.injective h)))
  · rintro ⟨r, k, L, F, hF⟩ y
    by_cases hy : y ∈ range s₂
    · obtain ⟨H, hH⟩ := exists_homeomorph_cone Ψ.toHomeomorph L F hF
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨T, hT⟩ := isLocallySmooth_representation (StandardRep r k)
        (isFiniteDimRealLieGroup_of_lieGroup (𝓡 1) Circle) (H.symm v)
      have h1 := hT.map (f := s₂ ∘ H) (o₂.comp H.isOpenEmbedding) fun g w => by
        change s₂ (H (g • w)) = g • s₂ (H w)
        rw [hH, a₂]
      exact ⟨_, by simpa using h1⟩
    · obtain ⟨x, rfl⟩ := (hcov y).resolve_right hy
      obtain ⟨T, hT⟩ := isLocallySmooth_of_contMDiffSMul (𝓡 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) Circle X x
      exact ⟨_, hT.map o₁ a₁⟩

end Filling

end TopComb.SemifreeCorollaries

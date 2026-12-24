module

public import TopComb.EquivariantHomotopy.SphereDegreesLie.OrientedCancellation

/-!
# Degrees determine the maps between representation spheres of compact Lie groups

Let `V` and `W` be unitary representations of a compact Lie group `G` with `dim V^H = dim W^H` for
the closed subgroups `H`.

* `TopComb.UnitaryRep.exists_weylHomotopy`: for an isotropy group `H` of `S(V)` with finite `WH`,
  two `G`-maps `f₀, f₁ : S(V) → S(W)` with `d(f₀^H) = d(f₁^H)` and a `WH`-homotopy between `f₀^H`
  and `f₁^H` on the points with larger isotropy group, there is an extension of the homotopy to
  `S(V)^H`.
* `TopComb.UnitaryRep.isGHomotopic_iff_of_lie`: `G`-maps `f₀, f₁ : S(V) → S(W)` are `G`-homotopic if
  and only if `d(f₀^H) = d(f₁^H)` for the isotropy groups `H` of `S(V)` with finite `WH`. This
  includes the case `dim V^H = 1`.
* `TopComb.UnitaryRep.exists_oriented_inverse_of_lie`: a `G`-map `f : S(V) → S(W)` such that all
  `f^H` have degree one is a `G`-homotopy equivalence.

See T. tom Dieck, *Transformation Groups*, II (4.11), p. 126, II.5, p. 136, and II (5.19),
Exercise 2, p. 139. For finite groups see `TopComb.UnitaryRep.isGHomotopic_of_fixedDegree_eq` and
`TopComb.UnitaryRep.exists_oriented_inverse`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Metric Module MulAction Topology TauCeti

namespace TopComb.UnitaryRep

open HomotopyRep

attribute [local instance] InnerProductSpace.complexToReal

local notation "I" => unitInterval

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **The step of the equivariant Hopf theorem for one isotropy group** `H` of `S(V)` with finite
`WH` and `dim V^H = dim W^H`: if `d(f₀^H) = d(f₁^H)`, each `WH`-homotopy between `f₀^H` and `f₁^H`
on the points with isotropy group larger than `H` extends to `S(V)^H`. -/
theorem exists_weylHomotopy (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    {H : Subgroup G} (hH : H ∈ isotropyTypes G (Sphere ρ)) (hW : Finite (NormalizerQuotient H))
    (h : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) (f₀ f₁ : GMap G (Sphere ρ) (Sphere σ))
    (hd : fixedDegree (ofGMap f₀) H = fixedDegree (ofGMap f₁) H)
    (k : I × fixedPoints H (Sphere ρ) → fixedPoints H (Sphere σ))
    (hc : ContinuousOn k (univ ×ˢ singularPart ρ H))
    (hk : ∀ (w : NormalizerQuotient H) t, ∀ x ∈ singularPart ρ H, k (t, w • x) = w • k (t, x))
    (h0 : ∀ x ∈ singularPart ρ H, k (0, x) = f₀.fixed H x)
    (h1 : ∀ x ∈ singularPart ρ H, k (1, x) = f₁.fixed H x) :
    ∃ F : C(I × fixedPoints H (Sphere ρ), fixedPoints H (Sphere σ)),
      (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
      (∀ x, F (0, x) = f₀.fixed H x) ∧ (∀ x, F (1, x) = f₁.fixed H x) ∧
      ∀ t, ∀ x ∈ singularPart ρ H, F (t, x) = k (t, x) := by
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ
  have := continuousSMul_sphere hσ
  have := (isGENR_sphere hρ).isENR.metrizableSpace
  have hHc : IsClosed (H : Set G) := by
    obtain ⟨x, rfl⟩ := hH
    exact isClosed_stabilizer_of_continuousSMul x
  have := discreteTopology_normalizerQuotient hHc
  let := Fintype.ofFinite (NormalizerQuotient H)
  obtain ⟨m, hm⟩ : ∃ m, realDim ρ H = m + 2 :=
    ⟨_, (Nat.sub_add_cancel (two_le_realDim hH)).symm⟩
  have hm' : realDim σ H = m + 2 := by rw [← hm, realDim_eq, realDim_eq, h]
  obtain ⟨C, hC1, hC2, hC3⟩ := exists_weylComplex hG hρ hHc hW
  obtain ⟨a, b, hab⟩ := exists_complexOrientation_one h hm
  have T := cyclicTarget_fixedPoints_sphere (ρ := σ) hm'
  let P : CyclicPair C (fixedPoints H (Sphere σ)) m :=
    { dim_le := hm ▸ hC1
      free := hC2
      nonempty := (isConnBelow_fixedPoints_sphere (ρ := σ) (by omega)).1
      cyclic := T
      source := a
      target := b
      sign_eq := orientationSign_eq_of_equivariant a b (b.trans a.symm) fun w v ↦ by
        rw [integralPullback_weylTranslation, integralPullback_weylTranslation] }
  have hlt (y) (hy : y ∈ singularPart ρ H) :
      realDim ρ (stabilizer G (y : Sphere ρ)) ≤ m := by
    obtain ⟨x, rfl⟩ := hH
    have h2 := realDim_lt_of_lt (x := x)
      (lt_of_le_of_ne (fun g hg ↦ y.2 ⟨g, hg⟩) (Ne.symm hy))
    rw [realDim_eq] at h2 hm ⊢
    rw [realDim_eq] at h2
    omega
  have hD : IsZero (integralCohomology (singularPart ρ H) m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have : IsEmpty (singularPart ρ H) := ⟨fun y ↦ by
        have h2 := hlt y y.2
        have h3 := two_le_realDim (ρ := ρ) ⟨(y.1 : Sphere ρ), rfl⟩
        omega⟩
      exact isZero_singularCohomology_of_isEmpty Fundamental.Z ℤ Fundamental.Z (TopCat.of _) 0
    · exact hC3 m hm0 hlt
  refine P.exists_homotopy hD (fixedPointsMap_smul f₀.1 f₀.2 H) (fixedPointsMap_smul f₁.1 f₁.2 H)
    ?_ k hc hk h0 h1
  change mapDegree a b (f₀.fixed H) = mapDegree a b (f₁.fixed H)
  rw [hab, hab, hd]

/-- **The equivariant Hopf theorem for maps between unit spheres of unitary representations of
compact Lie groups** (tom Dieck, *Transformation Groups*, II (4.11)(iv) and p. 136). Let
`dim V^H = dim W^H` for the closed subgroups `H` of `G`. Two `G`-maps `f₀, f₁ : S(V) → S(W)` are
`G`-homotopic if and only if `d(f₀^H) = d(f₁^H)` for the isotropy groups `H` of `S(V)` with finite
`WH`. -/
theorem isGHomotopic_iff_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (h : ∀ K : Subgroup G, IsClosed (K : Set G) → finrank ℂ (fixed ρ K) = finrank ℂ (fixed σ K))
    (f₀ f₁ : GMap G (Sphere ρ) (Sphere σ)) :
    IsGHomotopic G f₀.1 f₁.1 ↔ ∀ H ∈ isotropyTypes G (Sphere ρ), Finite (NormalizerQuotient H) →
      fixedDegree (ofGMap f₀) H = fixedDegree (ofGMap f₁) H := by
  refine ⟨fun hf H _ _ ↦ fixedDegree_eq_of_isGHomotopic hf H, fun hd ↦ ?_⟩
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ
  have := continuousSMul_sphere hσ
  have hM := isGENR_sphere hρ
  have := hM.isENR.metrizableSpace
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hcl (x : Sphere ρ) : IsClosed (stabilizer G x : Set G) :=
    isClosed_stabilizer_of_continuousSMul x
  have hE : IsEmpty (⊥ : SubMulAction G (Sphere ρ)) := ⟨fun x ↦ x.2⟩
  have hNρ : ∀ g v, ‖realRepresentation ρ g v‖ = ‖v‖ := fun g v ↦ (ρ g).norm_map v
  have : CompactSpace (Sphere ρ) := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : V) 1)
  have hs : IsLocallySmooth G (Sphere ρ) :=
    isLocallySmooth_unitSphere hG (realRepresentation ρ) hNρ hρ
  have hN (K : Subgroup G) : HasCoveringDimLE (fixedPoints K (Sphere ρ))
      (finrank ℝ (repFixedSpace (realRepresentation ρ) K) - 1) :=
    hasCoveringDimLE_fixedPoints_unitSphere (realRepresentation ρ) hNρ K
  obtain ⟨F, h1, h2, h3, -⟩ := hM.homotopyExtends_of_finite_steps hG ⊥ isClosed_empty (Or.inl hE)
    (hs.complSubMulAction isClosed_empty)
    (fun K ↦ finrank ℝ (repFixedSpace (realRepresentation ρ) K) - 1)
    (fun x _ _ ↦ hasCoveringDimLE_fixedPoints_sdiff (hN _) _)
    (fun x _ _ ↦ by
      have h4 : finrank ℝ (repFixedSpace (realRepresentation ρ) (stabilizer G x)) =
          realDim σ (stabilizer G x) := by
        rw [finrank_repFixedSpace, realDim_eq, realDim_eq, h _ (hcl x)]
      have h5 := two_le_realDim (ρ := ρ) (H := stabilizer G x) ⟨x, rfl⟩
      rw [← finrank_repFixedSpace, h4] at h5
      change TopologicalSpace.IsConnBelow
        (finrank ℝ (repFixedSpace (realRepresentation ρ) (stabilizer G x)) - 1) _
      rw [h4]
      exact isConnBelow_fixedPoints_sphere (by omega))
    f₀.1 f₁.1 f₀.2 f₁.2 ⟨fun p ↦ hE.elim p.1, continuous_of_const fun p ↦ hE.elim p.1⟩
    (fun _ a ↦ hE.elim a) (fun a ↦ hE.elim a) (fun a ↦ hE.elim a)
    fun x B' B _ hW hAB hB' _ _ _ hB hB'x hlt hP ↦ by
      have hpre : ((↑) ⁻¹' (B' : Set (Sphere ρ)) : Set (fixedPoints (stabilizer G x) (Sphere ρ))) =
          singularPart ρ (stabilizer G x) := by
        ext y
        refine ⟨fun hy hyx ↦ (hB'x y hy (congrArg OrbitType.mk hyx) : False), fun hy ↦ hlt y ?_⟩
        exact orbitType_mk_lt_mk_of_lt (hcl x)
          (lt_of_le_of_ne (fun g hg ↦ y.2 ⟨g, hg⟩) (Ne.symm hy))
      refine HomotopyExtends.of_fixedPoints f₀.2 f₁.2 hAB hB'
        (isClosed_fixedPoints_of_subgroup (stabilizer G x)) (fun y hy hy' ↦ ?_) hB ?_ hP
      · by_contra hyx
        exact hy' (hpre.ge (show (⟨y, hy⟩ : fixedPoints (stabilizer G x) (Sphere ρ)) ∈
          singularPart ρ (stabilizer G x) from hyx))
      · rw [hpre]
        exact exists_weylHomotopy hG hρ hσ ⟨x, rfl⟩ hW (h _ (hcl x)) f₀ f₁ (hd _ ⟨x, rfl⟩ hW)
  exact ⟨F.comp ⟨fun p ↦ (p.2, p.1), by fun_prop⟩, fun g t x ↦ h1 g x t, h2, h3⟩

/-- **Oriented homotopy equivalences** (tom Dieck, *Transformation Groups*, II (5.19), Exercise 2).
A `G`-map `f : S(V) → S(W)` with `d(f^H) = 1` for all closed subgroups `H` of the compact Lie group
`G` is a `G`-homotopy equivalence. There is a `G`-homotopy inverse `g` with `d(g^H) = 1` for all
subgroups `H`. -/
theorem exists_oriented_inverse_of_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) (hσ : Continuous fun p : G × W ↦ σ p.1 p.2)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere σ) (Sphere ρ), (∀ H, fixedDegree g H = 1) ∧
      IsGHomotopic G (compMap g f).toContinuousMap (idMap ρ).toContinuousMap ∧
      IsGHomotopic G (compMap f g).toContinuousMap (idMap σ).toContinuousMap := by
  have := hG.isTopologicalGroup
  have hf' (H : Subgroup G) : fixedDegree f H = 1 := by
    rw [← fixedDegree_topologicalClosure hρ hσ]
    exact hf _ H.isClosed_topologicalClosure
  have h (H) : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) :=
    finrank_fixed_eq_of_fixedDegree_ne_zero (by rw [hf']; exact one_ne_zero)
  obtain ⟨g, hg⟩ := exists_oriented_symm_of_lie hG hρ hσ f hf
  refine ⟨g, hg, (isGHomotopic_iff_of_lie hG hρ hρ (fun _ _ ↦ rfl) ⟨_, (compMap g f).map_smul⟩
    ⟨_, (idMap ρ).map_smul⟩).2 fun H _ _ ↦ ?_, (isGHomotopic_iff_of_lie hG hσ hσ (fun _ _ ↦ rfl)
      ⟨_, (compMap f g).map_smul⟩ ⟨_, (idMap σ).map_smul⟩).2 fun H _ _ ↦ ?_⟩
  · change fixedDegree (compMap g f) H = fixedDegree (idMap ρ) H
    rw [fixedDegree_compMap (h H) (h H).symm, hf', hg, fixedDegree_idMap, one_mul]
  · change fixedDegree (compMap f g) H = fixedDegree (idMap σ) H
    rw [fixedDegree_compMap (h H).symm (h H), hf', hg, fixedDegree_idMap, one_mul]

end TopComb.UnitaryRep

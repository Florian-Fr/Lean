module

public import TopComb.AdditiveInvariant.PointedClassesLie.InflatedOrbits
public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitSpaceFiniteness

/-!
# The homology of the suspensions of free orbits and of their orbit spaces

Let `N` be a normal subgroup of `G` with discrete quotient and `F_J` the free pointed `G`-space with
the set `J` of orbits.

* `orbitSphereIso`: `(Σⁿ⁺² F_J)/N` is the wedge `⋁_J (G/N)⁺ ∧ Sⁿ⁺²`;
* `orbitSphereBasis`: the images of the classes of the elements of `J` are a basis of
  `H̃_{n+2}((Σⁿ⁺² F_J)/N)` over the group ring of `G/N`;
* `injective_orbitHom_sphere`: if `N` is path connected, then the homomorphism of the projection
  `H̃_n(Σⁿ F_J) → H̃_n((Σⁿ F_J)/N)` is injective.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory unitInterval MulAction
open scoped Topology.Homotopy

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  [N.Normal]

/-! ### Degree zero -/

/-- If `X/N` is discrete and `N` is path connected, then `H̃_0(X) → H̃_0(X/N)` is injective. -/
theorem injective_orbitHom_zero {X : PointedGSpace.{0} G} [ContinuousSMul G X]
    [PathConnectedSpace N] [DiscreteTopology (orbit N X)] : Injective (orbitHom N X 0) := by
  let s : orbit N X → X := surjInv (orbitMk_surjective (N := N) (X := X))
  have hs (z) : orbitMk N (s z) = z := surjInv_eq _ z
  have hsp : s (orbit N X).pt = X.pt := orbitMk_eq_pt_iff.1 (hs _)
  let A := spacePair (⟨X, ptSub X⟩ : GTopPair G)
  let B := spacePair (⟨inflOrbit N X, ptSub (inflOrbit N X)⟩ : GTopPair G)
  let p : A ⟶ B := spacePairMap (pointPairMap (toInflOrbit N X))
  let S : C(orbit N X, X) := ⟨s, continuous_of_discreteTopology⟩
  have hj (x : X) : Joined (s (orbitMk N x)) x := by
    obtain ⟨n, hn⟩ := orbitMk_eq_iff.1 (hs (orbitMk N x)).symm
    obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : N) n
    refine ⟨⟨⟨fun t ↦ (γ t : G) • s (orbitMk N x), ?_⟩, ?_, ?_⟩⟩
    · exact (continuous_subtype_val.comp γ.continuous).smul continuous_const
    · change (γ 0 : G) • _ = _
      rw [γ.source]
      exact one_smul _ _
    · change (γ 1 : G) • _ = _
      rw [γ.target]
      exact hn
  let r : B ⟶ A := TopPair.ofHom (TopCat.ofHom S)
    (TopCat.ofHom ⟨fun z ↦ ⟨S z.1, (congrArg S z.2).trans hsp⟩,
      (S.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl
  have h₀ : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst (p ≫ r))) (ModuleCat.of ℤ ℤ) 0 =
      𝟙 _ := by
    refine singularHomology₀_hom_ext (ModuleCat.of ℤ ℤ) (X := TopCat.of X) fun x ↦ ?_
    refine (singularHomology₀Section_naturality (ModuleCat.of ℤ ℤ) (TopPair.Hom.fst (p ≫ r))
      x).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact singularHomology₀Section_eq_of_joined _ (hj x)
  have h₁ : TopPair.singularHomologyMap (p ≫ r) (ModuleCat.of ℤ ℤ) 0 = 𝟙 _ := by
    refine (cancel_epi (A.singularHomologyπ (ModuleCat.of ℤ ℤ) 0)).1 ?_
    rw [← TopPair.singularHomologyπ_naturality, h₀]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [TopPair.singularHomologyMap_comp] at h₁
  rw [injective_orbitHom_iff]
  intro x y hxy
  refine (homologyModuleEquiv (⟨X, ptSub X⟩ : GTopPair G) 0).injective ?_
  have h₂ (x : reducedHomology X 0) : TopPair.singularHomologyMap r (ModuleCat.of ℤ ℤ) 0
      (homologyModuleEquiv (⟨inflOrbit N X, ptSub (inflOrbit N X)⟩ : GTopPair G) 0
        (reducedHomologyMap (toInflOrbit N X) 0 x)) =
          homologyModuleEquiv (⟨X, ptSub X⟩ : GTopPair G) 0 x :=
    (congrArg _ (homologyModuleEquiv_map (pointPairMap (toInflOrbit N X)) 0 x)).trans
      (ConcreteCategory.congr_hom h₁ _)
  exact (h₂ x).symm.trans ((congrArg _ (congrArg _ hxy)).trans (h₂ y))

/-! ### Free orbits -/

variable [T1Space G] {J : Type}

omit [IsTopologicalGroup G] [T1Space G] in
/-- The action on the points of `F_J` is the left translation. -/
theorem smul_orbitPt (g : G) (j : J) (a : G) : g • orbitPt j a = orbitPt j (g * a) := rfl

omit [IsTopologicalGroup G] [T1Space G] in
/-- Every point of `F_J` is a point of an orbit or the base point. -/
theorem orbitPt_or_pt (z : freeOrbits G J) :
    (∃ j g, orbitPt j g = z) ∨ z = (freeOrbits G J).pt := by
  rcases Collapse.mk_or_pt z with ⟨⟨j, a⟩, rfl⟩ | rfl
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact .inl ⟨j, g, rfl⟩
  · exact .inr rfl

omit [T1Space G] in
instance discreteTopology_orbit_freeOrbits [DiscreteTopology (G ⧸ N)] :
    DiscreteTopology (orbit N (freeOrbits G J)) := by
  let S : SubMulAction G (OrbitCopies G J) := ⊥
  let e : (addBasepoint (OrbitCopies G J) : PointedGSpace.{0} G) ≅ freeOrbits G J :=
    addBasepointIso S fun x h ↦ h
  let e' : AddBasepoint (OrbitCopies G J) ≃ₜ freeOrbits G J :=
    { toFun := (map e.hom).1
      invFun := (map e.inv).1
      left_inv := fun z ↦ congrArg (fun k : addBasepoint (OrbitCopies G J) ⟶ _ ↦ (map k).1 z)
        e.hom_inv_id
      right_inv := fun z ↦ congrArg (fun k : freeOrbits G J ⟶ _ ↦ (map k).1 z) e.inv_hom_id
      continuous_toFun := (map e.hom).1.continuous
      continuous_invFun := (map e.inv).1.continuous }
  have hq : IsQuotientMap fun z ↦ orbitMk N (e' z) := isQuotientMap_orbitMk.comp e'.isQuotientMap
  refine discreteTopology_iff_forall_isOpen.2 fun U ↦ hq.isOpen_preimage.1 ?_
  refine isOpen_sum_iff.2 ⟨isOpen_sigma_iff.2 fun j ↦ ?_, isOpen_discrete _⟩
  refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1 ?_
  have h : (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) ⁻¹'
      ((fun x ↦ (⟨j, x⟩ : OrbitCopies G J)) ⁻¹' (Sum.inl ⁻¹' ((fun z ↦ orbitMk N (e' z)) ⁻¹' U))) =
        (QuotientGroup.mk : G → G ⧸ N) ⁻¹' (QuotientGroup.mk ''
          {a : G | orbitMk N (orbitPt j a) ∈ U}) := by
    ext a
    refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hab⟩ ↦ ?_⟩
    have hn : a * b⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hab,
        mul_inv_cancel]
    have : orbitMk N (orbitPt j a) = orbitMk N (orbitPt (G := G) j b) :=
      orbitMk_eq_iff.2 ⟨⟨_, hn⟩, congrArg (orbitPt (G := G) j) (inv_mul_cancel_right a b)⟩
    change orbitMk N (orbitPt j a) ∈ U
    rw [this]
    exact hb
  rw [h]
  exact (isOpen_discrete _).preimage QuotientGroup.continuous_mk

/-- **The projection of the spheres**: if `N` is path connected, then
`H̃_n(Σⁿ F_J) → H̃_n((Σⁿ F_J)/N)` is injective. -/
theorem injective_orbitHom_sphere [LocallyCompactSpace G] [DiscreteTopology (G ⧸ N)]
    [PathConnectedSpace N] (n : ℕ) :
    Injective (orbitHom N (iterSusp n (freeOrbits G J)) n) := by
  have h := injective_orbitHom_iterSusp (N := N) (X := freeOrbits G J) (q := 0)
    injective_orbitHom_zero (fun n ↦ ⟨(exists_complex_iterSusp (G := G) J n).choose⟩)
      (fun n ↦ inferInstance) n
  rwa [zero_add] at h

/-! ### The orbit space of a suspension of free orbits -/

variable (n : ℕ)

/-- The images of the maps of the cube in the orbit space. -/
def orbitLoop (j : J) : Ω^ (Fin n) (orbit N (iterSusp n (freeOrbits G J)))
    (orbit N (iterSusp n (freeOrbits G J))).pt :=
  GenLoop.map (⟨orbitMk N, continuous_orbitMk⟩ : C(iterSusp n (freeOrbits G J), _)) rfl
    (iterLoop n j)

omit [IsTopologicalGroup G] [T1Space G] in
/-- The values of the spherical map of the orbit of `j`. -/
theorem orbitLoop_apply (j : J) (t : Fin n → I) :
    orbitLoop (N := N) n j t = orbitMk N (cubePt n (orbitPt (G := G) j 1) t) :=
  GenLoop.map_apply _ _ _ t

omit [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] in
/-- The translates of the spherical maps of a wedge of spheres. -/
theorem smul_wedgeLoop_apply {K : Type} [Group K] (j : J) (g h : K) (t : Fin n → I) :
    g • wedgeLoop K n (⟨j, h⟩ : Σ _ : J, K) t = wedgeLoop K n (⟨j, g * h⟩ : Σ _ : J, K) t :=
  (GenLoop.map_apply _ _ _ t).symm.trans
    (congrArg (fun q : Ω^ (Fin n) (WedgeSpace K (Σ _ : J, K) n) _ ↦ q t) (map_smul_wedgeLoop g _))

variable [LocallyCompactSpace G] [DiscreteTopology (G ⧸ N)]

omit [T1Space G] in
variable (N J) in
/-- **The orbit space of `Σⁿ⁺² F_J`** is the wedge `⋁_J (G/N)⁺ ∧ Sⁿ⁺²`; the inclusions of the
spheres correspond to the maps of the cube. -/
theorem exists_orbitSphereIso : ∃ e : freeWedge (G ⧸ N) J n ≅
    orbit N (iterSusp (n + 2) (freeOrbits G J)),
      ∀ j t, (map e.hom).1 (wedgeLoop (G ⧸ N) (n + 2) (⟨j, 1⟩ : Σ _ : J, G ⧸ N) t) =
        orbitLoop (N := N) (n + 2) j t := by
  let W := iterSusp (n + 2) (freeOrbits G J)
  let a : freeWedge (G ⧸ N) J n ⟶ orbit N W := freeWedgeDesc (orbitLoop (n + 2))
  have ha (j t) : (map a).1 (wedgeLoop (G ⧸ N) (n + 2) (⟨j, 1⟩ : Σ _ : J, G ⧸ N) t) =
      orbitLoop (N := N) (n + 2) j t :=
    (GenLoop.map_apply _ _ _ t).symm.trans (congrArg (fun q : Ω^ (Fin (n + 2)) _ _ ↦ q t)
      (map_freeWedgeDesc_wedgeLoop (orbitLoop (N := N) (G := G) (n + 2)) j))
  obtain ⟨b', hb'⟩ := exists_iterSusp_desc (G := G) (X := inflate N (freeWedge (G ⧸ N) J n))
    fun j : J ↦ wedgeLoop (G ⧸ N) (n + 2) (⟨j, 1⟩ : Σ _ : J, G ⧸ N)
  let b : orbit N W ⟶ freeWedge (G ⧸ N) J n :=
    orbitDesc (map b').1 (map b').1.continuous (fun g x ↦ (map b').1.map_smul g x) (map b').2
  have hb (j t) : (map b).1 (orbitLoop (N := N) (n + 2) j t) =
      wedgeLoop (G ⧸ N) (n + 2) (⟨j, 1⟩ : Σ _ : J, G ⧸ N) t :=
    (congrArg (map b).1 (orbitLoop_apply _ j t)).trans (hb' j t)
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine hom_ext_apply fun z ↦ ?_
    have h : TopCat.ofHom (⟨(map (a ≫ b)).1, (map (a ≫ b)).1.continuous⟩ :
        C(WedgeSpace (G ⧸ N) (Σ _ : J, G ⧸ N) (n + 2),
          WedgeSpace (G ⧸ N) (Σ _ : J, G ⧸ N) (n + 2))) =
        𝟙 _ := by
      refine sphereWedge_hom_ext (map (a ≫ b)).2 fun i t ↦ ?_
      obtain ⟨j, q⟩ := i
      have hq : wedgeLoop (G ⧸ N) (n + 2) (⟨j, q⟩ : Σ _ : J, G ⧸ N) t =
          q • wedgeLoop (G ⧸ N) (n + 2) (⟨j, 1⟩ : Σ _ : J, G ⧸ N) t := by
        rw [smul_wedgeLoop_apply, mul_one]
      change (map (a ≫ b)).1 (wedgeLoop (G ⧸ N) (n + 2) (⟨j, q⟩ : Σ _ : J, G ⧸ N) t) =
        wedgeLoop (G ⧸ N) (n + 2) (⟨j, q⟩ : Σ _ : J, G ⧸ N) t
      rw [hq]
      refine ((map (a ≫ b)).1.map_smul q _).trans (congrArg (q • ·) ?_)
      exact (congrArg (map b).1 (ha j t)).trans (hb j t)
    exact ConcreteCategory.congr_hom h z
  · refine orbit_hom_ext fun x ↦ ?_
    obtain ⟨z, t, rfl⟩ := cubePt_surjective x
    rcases orbitPt_or_pt z with ⟨j, g, rfl⟩ | rfl
    · have hg : cubePt (n + 2) (orbitPt j g) t = g • cubePt (n + 2) (orbitPt (G := G) j 1) t := by
        rw [smul_cubePt, smul_orbitPt, mul_one]
      rw [hg, ← smul_orbitMk]
      refine ((map (b ≫ a)).1.map_smul (g : G ⧸ N) _).trans
        (Eq.trans (congrArg ((g : G ⧸ N) • ·) ?_)
          ((map (𝟙 (orbit N W))).1.map_smul (g : G ⧸ N) _).symm)
      rw [← orbitLoop_apply]
      exact (congrArg (map a).1 (hb j t)).trans (ha j t)
    · rw [cubePt_eq_pt_iff.2 (.inl rfl)]
      exact (map (b ≫ a)).2.trans (map (𝟙 (orbit N W))).2.symm

/-! ### The basis -/

omit [T1Space G] [LocallyCompactSpace G] [DiscreteTopology (G ⧸ N)] in
/-- In positive degrees the homomorphism of the projection is the homomorphism of the absolute
groups. -/
theorem absoluteEquiv_orbitHom {X : PointedGSpace.{0} G} [ContinuousSMul G X] (q : ℕ)
    (x : reducedHomology X (q + 1)) : absoluteEquiv (orbit N X) q (orbitHom N X (q + 1) x) =
      ((intHomology (q + 1)).map (TopCat.ofHom (⟨orbitMk N, continuous_orbitMk⟩ :
        C(X, orbit N X)))).hom (absoluteEquiv X q x) := by
  have : ContractibleSpace (spacePair (⟨orbit N X, ptSub (orbit N X)⟩ : GTopPair (G ⧸ N))).snd :=
    inferInstanceAs (ContractibleSpace ({(orbit N X).pt} : Set (orbit N X)))
  refine Eq.trans ?_ (absoluteEquiv_map (toInflOrbit N X) q x)
  exact congrArg (asIso ((spacePair (⟨orbit N X, ptSub (orbit N X)⟩ :
    GTopPair (G ⧸ N))).singularHomologyπ (ModuleCat.of ℤ ℤ) (q + 1))).inv.hom
      (AddEquiv.apply_symm_apply _ _)

omit [T1Space G] in
variable (N J) in
/-- **The basis of `H̃_{n+2}((Σⁿ⁺² F_J)/N)`** over the group ring of `G/N`. -/
theorem exists_orbitSphereBasis : ∃ b : Module.Basis J ℤ[G ⧸ N]
    (reducedHomology (orbit N (iterSusp (n + 2) (freeOrbits G J))) (n + 2)),
      ∀ j, b j = orbitHom N (iterSusp (n + 2) (freeOrbits G J)) (n + 2) (iterClass (n + 1) j) := by
  obtain ⟨e, he⟩ := exists_orbitSphereIso N J n
  let W := iterSusp (n + 2) (freeOrbits G J)
  let L := LinearEquiv.ofBijective _
    (bijective_reducedHomologyMap (isHomotopyEquivalence_of_iso e) (n + 2))
  refine ⟨(freeWedgeBasis (G ⧸ N) J n).map L, fun j ↦ ?_⟩
  rw [Module.Basis.map_apply, freeWedgeBasis_apply]
  refine (absoluteEquiv (orbit N W) (n + 1)).injective ?_
  refine (absoluteEquiv_map e.hom (n + 1) _).trans ?_
  refine (congrArg _ (((freeWedgeEquiv (G ⧸ N) J n).apply_symm_apply _).trans
    (wedgeHomologyBasis_apply n _))).trans ?_
  refine Eq.trans ?_ (absoluteEquiv_orbitHom (n + 1) _).symm
  rw [iterClass, AddEquiv.apply_symm_apply]
  have h₁ := GenLoop.hurewicz_map (ModuleCat.of ℤ ℤ) (⟨(map e.hom).1, (map e.hom).1.continuous⟩ :
    C(WedgeSpace (G ⧸ N) (Σ _ : J, G ⧸ N) (n + 2), orbit N W)) (map e.hom).2
      (wedgeLoop (G ⧸ N) (n + 2) (⟨j, 1⟩ : Σ _ : J, G ⧸ N))
  have h₂ := GenLoop.hurewicz_map (ModuleCat.of ℤ ℤ) (⟨orbitMk N, continuous_orbitMk⟩ :
    C(W, orbit N W)) rfl (iterLoop (n + 2) j)
  have h₃ : GenLoop.map (⟨(map e.hom).1, (map e.hom).1.continuous⟩ :
      C(WedgeSpace (G ⧸ N) (Σ _ : J, G ⧸ N) (n + 2), orbit N W)) (map e.hom).2
        (wedgeLoop (G ⧸ N) (n + 2) (⟨j, 1⟩ : Σ _ : J, G ⧸ N)) = orbitLoop (n + 2) j :=
    Subtype.ext (ContinuousMap.ext fun t ↦ (GenLoop.map_apply _ _ _ t).trans (he j t))
  rw [h₃] at h₁
  exact (ConcreteCategory.congr_hom h₁ (1 : ℤ)).symm.trans
    (ConcreteCategory.congr_hom h₂ (1 : ℤ))

omit [T1Space G] in
variable (N J) in
/-- The homology of `(Σⁿ⁺² F_J)/N` is concentrated in the degree `n + 2`. -/
theorem subsingleton_reducedHomology_orbitSphere {q : ℕ} (hq : q ≠ n + 2) :
    Subsingleton (reducedHomology (orbit N (iterSusp (n + 2) (freeOrbits G J))) q) := by
  obtain ⟨e, -⟩ := exists_orbitSphereIso N J n
  have := subsingleton_reducedHomology_freeWedge (G := G ⧸ N) (J := J) hq
  exact (bijective_reducedHomologyMap (isHomotopyEquivalence_of_iso e) q).2.subsingleton

omit [T1Space G] [LocallyCompactSpace G] [DiscreteTopology (G ⧸ N)] in
/-- The image of the homomorphism of the projection is a submodule over the group ring of `G/N`. -/
theorem exists_orbitHom_eq_smul {X : PointedGSpace.{0} G} [ContinuousSMul G X] (q : ℕ)
    (c : ℤ[G ⧸ N]) (x : reducedHomology X q) : ∃ y, orbitHom N X q y = c • orbitHom N X q x := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
  | add c d hc hd =>
    obtain ⟨u, hu⟩ := hc
    obtain ⟨v, hv⟩ := hd
    exact ⟨u + v, by rw [map_add, hu, hv, add_smul]⟩
  | single p z =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    refine ⟨z • (MonoidAlgebra.of ℤ G g • x), ?_⟩
    rw [map_zsmul, orbitHom_smul, ← smul_assoc]
    congr 1
    simp

omit [T1Space G] in
/-- The homomorphism `H̃_{n+2}(Σⁿ⁺² F_J) → H̃_{n+2}((Σⁿ⁺² F_J)/N)` is surjective. -/
theorem surjective_orbitHom_sphere :
    Surjective (orbitHom N (iterSusp (n + 2) (freeOrbits G J)) (n + 2)) := by
  obtain ⟨b, hb⟩ := exists_orbitSphereBasis N J n
  intro y
  have hy : y ∈ Submodule.span ℤ[G ⧸ N] (range b) := by rw [b.span_eq]; trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨_, (hb j).symm⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨x', rfl⟩ := hx
    exact exists_orbitHom_eq_smul _ c x'

end TopComb.PointedGSpace

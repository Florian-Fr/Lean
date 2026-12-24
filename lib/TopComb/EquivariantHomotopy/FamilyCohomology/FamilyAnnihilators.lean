module

public import TopComb.EquivariantHomotopy.FamilyCohomology.CohomologyAnnihilators
public import TopComb.BurnsideRing.FamilyHomology.TorsionIsomorphisms

/-!
# Annihilators of cohomology with families

Let `h` be an additive stable equivariant cohomology theory for the finite group `G`, `E = (E₁, E₂)`
a pair of classifying spaces for the families `𝔉₁` and `𝔉₂` of subgroups, and `d ∈ A(G)` an element
with `d² = n d` for an integer `n` which acts injectively on the cohomology groups.

* `IsAnnihilated.of_slabs`, `IsAnnihilated.of_finite_functions`,
  `IsAnnihilated.of_isFamilyNumerable`:
  the annihilation of the groups `h^*(S⁺ ∧ (Z⁺ ∧ X))` for an `𝔉`-numerable `G`-space `Z` can be
  tested on the `G`-spaces with a `G`-map to the disjoint union of the orbits `G/H`, `H ∈ 𝔉`.
* `isAnnihilated_smashObj`: **if `φ_K(d) = 0` for all `K ∈ 𝔉₁ ∖ 𝔉₂`, then `d` annihilates the groups
  `h^*(S⁺ ∧ (E ∧ X))`**.
* `isTorsionIso_cohomologyProjection`, `isTorsionIso_cohomologyRelativeMap`: if `φ_K(d) = 0` for all
  `K ∉ 𝔉₁`, respectively for all `K ∈ 𝔉₂`, then `d` annihilates the kernels and the cokernels of the
  maps `h^*(S⁺ ∧ X) → h^*(S⁺ ∧ (E₁⁺ ∧ X))`, respectively
  `h^*(S⁺ ∧ (E ∧ X)) → h^*(S⁺ ∧ (E₁⁺ ∧ X))`.

These are the statements for cohomology which correspond to those of
`TopComb.BurnsideRing.FamilyHomology.FamilyTorsion` and
`TopComb.BurnsideRing.FamilyHomology.TorsionIsomorphisms` for homology. Compare T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, IV.(10.3), p. 286.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti Topology

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor FinGSet BurnsideRing

namespace StableCohomologyTheory

open StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableCohomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) {d : BurnsideRing G}
  (X : C.FullSubcategory)

/-- A `G`-map `Z → Z'` with a left inverse. -/
theorem IsAnnihilated.half_of_retract {Z Z' : Type u} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
    (h : T.IsAnnihilated hC d (hC.halfObj Z' X)) (i : EquivariantMap G Z Z')
    (r : EquivariantMap G Z' Z) (hir : ∀ z, r (i z) = z) :
    T.IsAnnihilated hC d (hC.halfObj Z X) :=
  h.of_retract hC (halfHom hC i X) (halfHom hC r X) (.of_eq (RelSmash.hom_ext fun z x ↦
    congrArg (fun z ↦ RelSmash.mk (GTopPair.ofSpace Z) X.obj z x) (hir z)))

/-! ### Slabs -/

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {v : Z → ℝ}

/-- The disjoint union of a sequence of slabs. -/
theorem IsAnnihilated.slabSum (hT : T.IsAdditive) (hv : ∀ (g : G) e, v (g • e) = v e)
    (l r : ℕ → ℝ) (h : ∀ k, T.IsAnnihilated hC d (hC.halfObj (slab v hv (l k) (r k)) X)) :
    T.IsAnnihilated hC d (hC.halfObj (SlabSum v hv l r) X) := by
  have h1 : T.IsAnnihilated hC d
      (hC.halfObj (Σ k : ULift.{u} ℕ, slab v hv (l k.down) (r k.down)) X) :=
    .sigma hC hT X fun k ↦ h k.down
  exact h1.half_of_retract hC X
    ⟨⟨fun p ↦ ⟨⟨p.1⟩, p.2⟩, continuous_sigma fun k ↦ @continuous_sigmaMk _
      (fun k : ULift.{u} ℕ ↦ slab v hv (l k.down) (r k.down)) _ ⟨k⟩⟩, fun _ _ ↦ rfl⟩
    ⟨⟨fun p ↦ ⟨p.1.down, p.2⟩, continuous_sigma fun k ↦ @continuous_sigmaMk _
      (fun k : ℕ ↦ slab v hv (l k) (r k)) _ k.down⟩, fun _ _ ↦ rfl⟩ fun _ ↦ rfl

/-- **Slabs.** Let `v ≥ 0` be an invariant continuous function on `Z`. If the property holds for the
slabs `{l ≤ v ≤ r}` with `r ≤ l + 2`, then for `Z`. -/
theorem IsAnnihilated.of_slabs (hT : T.IsAdditive) (hd : T.IsQuasiIdempotent d)
    (hvc : Continuous v) (hv0 : ∀ e, 0 ≤ v e) (hv : ∀ (g : G) e, v (g • e) = v e)
    (h : ∀ l r : ℝ, r ≤ l + 2 → T.IsAnnihilated hC d (hC.halfObj (slab v hv l r) X)) :
    T.IsAnnihilated hC d (hC.halfObj Z X) := fun a S y ↦ by
  obtain ⟨f₀, Φ, Q, hh⟩ := exists_slab_factorization hC X hvc hv0 hv
  have hs : ∀ l r : ℕ → ℝ, (∀ k, r k ≤ l k + 2) →
      T.IsAnnihilated hC d (hC.halfObj (SlabSum v hv l r) X) := fun l r hlr ↦
    .slabSum hC X hT hv l r fun k ↦ h _ _ (hlr k)
  have hW : T.IsAnnihilated hC d (hC.coneObj f₀) := by
    refine .cone hC hd f₀ (hs _ _ fun k ↦ ?_) (hs _ _ fun k ↦ ?_) <;> linarith
  have hs' : T.IsAnnihilated hC d (hC.halfObj (SlabSum v hv (fun k ↦ 2 * (k : ℝ) - 1)
      fun k ↦ 2 * (k : ℝ) + 1) X) := hs _ _ fun k ↦ by linarith
  let p := halfHom hC (slabProj v hv (fun k : ℕ ↦ 2 * (k : ℝ) - 1) fun k ↦ 2 * (k : ℝ) + 1) X
  obtain ⟨w, hw⟩ := (exact_cohomologyMap_inclCone (T := T) hC p a S (d • y)).1
    ((Hom.app_smul _ S d y).trans (hs' a S _))
  refine hd.smul_eq_zero hC ?_
  have h1 := (cohomologyMap_congr (T := T) hC hh a S w).symm.trans (cohomologyMap_comp hC Φ Q a S w)
  rw [← hw]
  refine (congrArg (d • ·) h1).trans ?_
  rw [← Hom.app_smul, hW, map_zero]

/-- **Finite covers.** Let `q₀, …, q_{n-1} ≥ 0` be invariant continuous functions on `Z` without
common zeros. If the property holds for all `G`-spaces `Z'` with a `G`-map to one of the sets
`{q_j > 0}`, then for `Z`. -/
theorem IsAnnihilated.of_finite_functions (hT : T.IsAdditive) (hd : T.IsQuasiIdempotent d) (n : ℕ)
    (Z : Type u) [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] (q : ℕ → C(Z, ℝ))
    (hq0 : ∀ j z, 0 ≤ q j z) (hqG : ∀ j (g : G) z, q j (g • z) = q j z)
    (hcov : ∀ z, ∃ j < n, 0 < q j z)
    (h : ∀ (j : ℕ) (Z' : Type u) [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
      (u : EquivariantMap G Z' Z), (∀ z, 0 < q j (u z)) →
        T.IsAnnihilated hC d (hC.halfObj Z' X)) :
    T.IsAnnihilated hC d (hC.halfObj Z X) := by
  induction n generalizing Z with
  | zero => exact h 0 Z (.id G Z) fun z ↦ by simpa using hcov z
  | succ n ih =>
    let s : Z → ℝ := fun z ↦ ∑ j ∈ Finset.range n, q j z
    have hs0 : ∀ z, 0 ≤ s z := fun z ↦ Finset.sum_nonneg fun j _ ↦ hq0 j z
    have hsc : Continuous s := continuous_finsetSum _ fun j _ ↦ (q j).continuous
    have hpos : ∀ z, 0 < s z + q n z := fun z ↦ by
      obtain ⟨j, hj, h1⟩ := hcov z
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have : q j z ≤ s z := Finset.single_le_sum (f := fun j ↦ q j z) (fun j _ ↦ hq0 j z)
          (Finset.mem_range.2 hj)
        linarith [hq0 n z]
      · linarith [hs0 z]
    let v : Z → ℝ := fun z ↦ 3 * (s z / (s z + q n z))
    have hv : ∀ (g : G) z, v (g • z) = v z := fun g z ↦ by simp only [v, s, hqG]
    refine .of_slabs hC X hT hd (v := v) (continuous_const.mul (hsc.div (hsc.add (q n).continuous)
      fun z ↦ (hpos z).ne')) (fun z ↦ mul_nonneg (by norm_num)
        (div_nonneg (hs0 z) (hpos z).le)) hv fun l r hlr ↦ ?_
    let ι : EquivariantMap G (slab v hv l r) Z := GTopPair.inclMap (slab v hv l r)
    by_cases hr : r < 3
    · refine h n _ ι fun z ↦ (hq0 n _).lt_of_ne' fun h0 ↦ ?_
      have h1 : v z.1 = 3 := by
        change 3 * (s z.1 / (s z.1 + q n z.1)) = 3
        have h2 := hpos z.1
        rw [show q n z.1 = 0 from h0, add_zero] at h2 ⊢
        rw [div_self h2.ne', mul_one]
      linarith [z.2.2]
    · refine ih _ (fun j ↦ (q j).comp ⟨ι, ι.continuous⟩) (fun j z ↦ hq0 j _)
        (fun j g z ↦ hqG j g _) (fun z ↦ ?_) fun j Z' _ _ _ u hu ↦ h j Z' (ι.comp u) hu
      by_contra! h0
      have h1 : s z.1 = 0 := Finset.sum_eq_zero fun j hj ↦
        le_antisymm (h0 j (Finset.mem_range.1 hj)) (hq0 j _)
      have h2 : v z.1 = 0 := by
        change 3 * (s z.1 / _) = 0
        rw [h1, zero_div, mul_zero]
      have h3 : l ≤ v z.1 := z.2.1
      linarith

/-- **Numerable `G`-spaces.** If `d` annihilates the groups `h^*(S⁺ ∧ (Z'⁺ ∧ X))` for all `G`-spaces
`Z'` with a `G`-map to the disjoint union of the orbits `G/H`, `H ∈ 𝔉`, then for each `𝔉`-numerable
`G`-space. -/
theorem IsAnnihilated.of_isFamilyNumerable (hT : T.IsAdditive) (hd : T.IsQuasiIdempotent d)
    {𝔉 : Set (Subgroup G)} (hZ : IsFamilyNumerable 𝔉 Z)
    (h : ∀ (Z' : Type u) [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z'],
      EquivariantMap G Z' (Σ H : 𝔉, G ⧸ H.1) → T.IsAnnihilated hC d (hC.halfObj Z' X)) :
    T.IsAnnihilated hC d (hC.halfObj Z X) := by
  obtain ⟨v, q, hv0, hvG, hq0, hqG, hcov, hlab⟩ := hZ.exists_functions
  refine .of_slabs hC X hT hd v.continuous hv0 hvG fun l r _ ↦ ?_
  obtain ⟨n, hn⟩ := hcov r
  let ι : EquivariantMap G (slab v hvG l r) Z := GTopPair.inclMap (slab v hvG l r)
  exact .of_finite_functions hC X hT hd n _ (fun j ↦ (q j).comp ⟨ι, ι.continuous⟩)
    (fun j z ↦ hq0 j _) (fun j g z ↦ hqG j g _) (fun z ↦ hn _ z.2.2) fun j Z' _ _ _ u hu ↦
      h Z' (hlab j Z' (ι.comp u) hu).some

/-! ### Cohomology with families -/

/-- If `Y` is contractible over the points of `S`, then `h^*(S⁺ ∧ Y) = 0`. -/
theorem cohomology_eq_zero_of_fiberContractible {Y : C.FullSubcategory} (a : A)
    (S : Action FintypeCat.{u} G) (h : SetSmash.FiberContractible S.V Y.obj)
    (x : (T.mackeyFunctor hC.isTransferStable a Y).obj S) : x = 0 :=
  (T.map_op_id_apply a _ x).symm.trans (T.map_op_apply_eq_zero hC a
    (f := 𝟙 (hC.isTransferStable.obj S.V Y)) h.homotopic x)

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier))

/-- **Annihilators of cohomology with families.** Let `E` be a pair of classifying spaces for the
families `𝔉₁` and `𝔉₂` of subgroups of the finite group `G` and `h` an additive stable cohomology
theory. If `φ_K(d) = 0` for all `K ∈ 𝔉₁ ∖ 𝔉₂`, then `d` annihilates the groups
`h^*(S⁺ ∧ (E ∧ X))`. -/
theorem isAnnihilated_smashObj (hT : T.IsAdditive) (hd : T.IsQuasiIdempotent d)
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
    (hD : ∀ K ∈ 𝔉₁, K ∉ 𝔉₂ → mark K d = 0) (X : C.FullSubcategory) :
    T.IsAnnihilated hC d (hC.smashObj E hcof X) := by
  let Y := hC.smashObj E hcof X
  have h1 : T.IsAnnihilated hC d (hC.halfObj E.carrier Y) := by
    refine .of_isFamilyNumerable hC Y hT hd hE.space.isFamilyNumerable fun Z _ _ _ u a S x ↦ ?_
    let S₀ := Σ H : 𝔉₁, G ⧸ H.1
    let u' : EquivariantMap G Z (DiscreteSet S₀) :=
      ⟨⟨fun z ↦ u z, (continuous_of_discreteTopology (α := S₀) (β := DiscreteSet S₀)
        (f := fun s ↦ s)).comp u.continuous⟩, u.map_smul⟩
    let S' : Action FintypeCat.{u} G := finObj G (S.V × S₀)
    let p : S' ⟶ S := homOf (MulActionHom.fst G S.V S₀)
    let l : hC.isTransferStable.obj S.V (hC.halfObj Z Y) ⟶
        hC.isTransferStable.obj S'.V (hC.halfObj Z Y) :=
      ObjectProperty.homMk (labelMap Z S.V u' Y.obj)
    let M := T.mackeyFunctor hC.isTransferStable a (hC.halfObj Z Y)
    have h2 (x : M.obj S) : (T.h a).map l.op (M.pull p x) = x := by
      refine (T.map_op_comp_apply a l (hC.isTransferStable.mapHom (toHom p) (hC.halfObj Z Y))
        x).symm.trans ?_
      rw [show l ≫ hC.isTransferStable.mapHom (toHom p) (hC.halfObj Z Y) = 𝟙 _ from
        ObjectProperty.hom_ext _ (labelMap_comp_map Z S.V u' Y.obj)]
      exact T.map_op_id_apply a _ x
    have h3 : M.IsTorsionAt (Submonoid.powers d) S' := by
      refine isTorsionAt_of_family h𝔉₁ (fun K hK ↦ ?_) fun s ↦ ?_
      · by_cases hK' : K ∈ 𝔉₂
        · refine .inl fun x ↦ ?_
          have h4 : SetSmash.FiberContractible (G ⧸ K) (hC.halfObj Z Y).obj :=
            (hE.fiberContractible X.obj (stabilizer_quotient_mem h𝔉₂ hK')).relSmash _
          exact cohomology_eq_zero_of_fiberContractible hC a (quotObj G K) h4 x ▸
            Submodule.zero_mem _
        · exact .inr ⟨d, Submonoid.mem_powers d, hD K hK hK'⟩
      · refine h𝔉₁ (mk_le_mk_of_le fun g hg ↦ ?_)
          (stabilizer_quotient_mem h𝔉₁ s.2.1.2 s.2.2)
        have h4 : g • s.2 = s.2 := congrArg Prod.snd (MulAction.mem_stabilizer_iff.1 hg)
        rw [MulAction.mem_stabilizer_iff]
        exact eq_of_heq (Sigma.mk.inj_iff.1 h4).2
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_torsionPart.1 (h3 (M.pull p x))
    have h4 : M.pull p (d • x) = 0 :=
      (M.pull_smul p d x).trans (hd.pow_smul_eq_zero hC hk)
    refine (h2 (d • x)).symm.trans ((congrArg _ h4).trans ?_)
    exact map_zero ((T.h a).map l.op).hom
  exact h1.of_retract hC (ObjectProperty.homMk (diagonalMap E X.obj)) (projHom hC E.carrier Y)
    (.of_eq (diagonalMap_comp_proj E X.obj))

/-- **The case `𝔉₂ = ∅`.** -/
theorem isAnnihilated_halfObj (hT : T.IsAdditive) (hd : T.IsQuasiIdempotent d)
    {𝔉 : Set (Subgroup G)} {F : Type u} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hF : IsFamilyClassifying 𝔉 F)
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉)
    (hD : ∀ K ∈ 𝔉, mark K d = 0) (X : C.FullSubcategory) :
    T.IsAnnihilated hC d (hC.halfObj F X) :=
  isAnnihilated_smashObj hC _ hT hd hF.isFamilyPair_ofSpace h𝔉 (fun _ h ↦ h.elim)
    (fun K hK _ ↦ hD K hK) X

/-! ### Restriction to a family and passage to the relative groups -/

variable {D : Submonoid (BurnsideRing G)} (hdD : d ∈ D)

include hdD

/-- **Maps with annihilated mapping cone.** If `d ∈ D` annihilates the groups `h^*(S⁺ ∧ C(f))`, then
the kernels and the cokernels of the maps `h^a(S⁺ ∧ Y) → h^a(S⁺ ∧ X)` are `D`-torsion. -/
theorem isTorsionIso_cohomologyMap_of_cone {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (h : T.IsAnnihilated hC d (hC.coneObj f)) (a : A) :
    (T.cohomologyMap hC.isTransferStable a f).IsTorsionIso D := fun S ↦ by
  constructor
  · intro y hy
    obtain ⟨z, rfl⟩ := (exact_cohomologyMap_inclCone hC f a S y).1 hy
    exact mem_torsionPart.2 ⟨d, hdD, by rw [← Hom.app_smul, h, map_zero]⟩
  · intro x
    refine ⟨d, hdD, ?_⟩
    have h1 : (T.cohomologyMap hC.isTransferStable (a + T.ι 1) (collapseCone hC f)).app S
        ((T.cohomologyLine hC.isTransferStable a X (hC.lineObj X).property).app S (d • x)) = 0 := by
      rw [Hom.app_smul, Hom.app_smul]
      exact h _ S _
    obtain ⟨z, hz⟩ := (exact_cohomologyMap_lineMap hC f _ S _).1 h1
    obtain ⟨y, rfl⟩ :=
      (T.bijective_cohomologyLine hC.isTransferStable a (hC.lineObj Y).property S).2 z
    refine ⟨y, (T.bijective_cohomologyLine hC.isTransferStable a (hC.lineObj X).property S).1 ?_⟩
    exact (cohomologyLine_naturality hC f a S y).symm.trans hz

/-- **Restriction to a family.** Let `F` be a classifying space of `𝔉`. If `φ_K(d) = 0` for all
`K ∉ 𝔉`, then the kernels and the cokernels of the maps `h^a(S⁺ ∧ X) → h^a(S⁺ ∧ (F⁺ ∧ X))` are
annihilated by `d`. -/
theorem isTorsionIso_cohomologyProjection (hT : T.IsAdditive) (hd : T.IsQuasiIdempotent d)
    {𝔉 : Set (Subgroup G)} {F : Type u} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hF : IsFamilyClassifying 𝔉 F)
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉)
    (hD : ∀ K ∉ 𝔉, mark K d = 0) (X : C.FullSubcategory) (a : A) :
    (T.cohomologyMap hC.isTransferStable a (projHom hC F X)).IsTorsionIso D := by
  refine isTorsionIso_cohomologyMap_of_cone hC hdD _ ?_ a
  exact (isAnnihilated_smashObj hC (isGCofibration_conePair G F) hT hd (isFamilyPair_conePair hF)
    (fun _ _ ↦ mem_univ _) h𝔉 (fun K _ hK ↦ hD K hK) X).of_retract hC
      (ObjectProperty.homMk (ConePair.ofCone F X.obj))
      (ObjectProperty.homMk (ConePair.toCone F X.obj)) ConePair.ofCone_comp_toCone

/-- **Passage to the relative groups.** Let `E` be a pair of classifying spaces for `𝔉₁` and `𝔉₂`.
If `φ_K(d) = 0` for all `K ∈ 𝔉₂`, then the kernels and the cokernels of the maps
`h^a(S⁺ ∧ (E ∧ X)) → h^a(S⁺ ∧ (E₁⁺ ∧ X))` are annihilated by `d`. -/
theorem isTorsionIso_cohomologyRelativeMap (hT : T.IsAdditive) (hd : T.IsQuasiIdempotent d)
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
    (hD : ∀ K ∈ 𝔉₂, mark K d = 0) (X : C.FullSubcategory) (a : A) :
    (T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)).IsTorsionIso D := fun S ↦ by
  let W := conePair (G := G) E.sub
  have hW : IsFamilyPair univ 𝔉₂ W := isFamilyPair_conePair hE.sub
  have hWc := isGCofibration_conePair G E.sub
  let e := conePair.apex (G := G) E.sub
  have he := conePair.smul_apex (G := G) E.sub
  obtain ⟨φ⟩ : Nonempty (E ⟶ W) := hW.nonempty_hom
    (hE.space.isFamilyNumerable.mono (subset_univ _)) hE.sub.isFamilyNumerable hE.halo
  let j := T.cohomologyMap hC.isTransferStable a (toPairHom hC hcof X)
  let Y₁ := hC.halfObj E.carrier X
  let Y := hC.smashObj E hcof X
  let q (Y : C.FullSubcategory) := T.cohomologyMap hC.isTransferStable a (pointHom hC hWc e he Y)
  let θ : Y ⟶ hC.smashObj W hWc Y₁ := ObjectProperty.homMk (coneGraph X.obj φ)
  let i := T.cohomologyMap hC.isTransferStable a (smashHom hC hWc (toPairHom hC hcof X))
  let k (Y : C.FullSubcategory) : hC.smashObj W hWc Y ⟶ hC.coneObj (projHom hC E.sub Y) :=
    ObjectProperty.homMk (ConePair.toCone E.sub Y.obj)
  have hk (Y : C.FullSubcategory) (z) : (q Y).app S
      ((T.cohomologyMap hC.isTransferStable a (k Y)).app S z) =
        (T.cohomologyMap hC.isTransferStable a (inclCone hC (projHom hC E.sub Y))).app S z := by
    rw [← cohomologyMap_comp hC]
    exact cohomologyMap_congr hC (.of_eq ConePair.point_comp_toCone) a S z
  have hd2 (Y : C.FullSubcategory) : T.IsAnnihilated hC d (hC.halfObj E.sub Y) :=
    isAnnihilated_halfObj hC hT hd hE.sub h𝔉₂ hD Y
  -- the multiples by `d` extend over `W ∧ Y`
  have hq (Y : C.FullSubcategory) (y) : ∃ w, (q Y).app S w = d • y := by
    obtain ⟨z, hz⟩ := (exact_cohomologyMap_inclCone (T := T) hC (projHom hC E.sub Y) a S
      (d • y)).1 ((Hom.app_smul _ S d y).trans (hd2 Y a S _))
    exact ⟨_, (hk Y z).trans hz⟩
  -- the kernel of the restriction to the apex is annihilated by `d`
  have hq' (Y : C.FullSubcategory) (w) (hw : (q Y).app S w = 0) : d • w = 0 := by
    obtain ⟨z, rfl⟩ : ∃ z, (T.cohomologyMap hC.isTransferStable a (k Y)).app S z = w := by
      refine ⟨(T.cohomologyMap hC.isTransferStable a (ObjectProperty.homMk
        (ConePair.ofCone E.sub Y.obj))).app S w, ?_⟩
      rw [← cohomologyMap_comp hC]
      exact (cohomologyMap_congr (g := 𝟙 _) hC ConePair.toCone_comp_ofCone a S w).trans
        (cohomologyMap_id hC a S w)
    obtain ⟨u, rfl⟩ := (exact_cohomologyMap_collapseCone (T := T) hC (projHom hC E.sub Y) a S z).1
      ((hk Y z).symm.trans hw)
    rw [← Hom.app_smul, ← Hom.app_smul, (hd2 Y).line hC, map_zero, map_zero]
  have h1 (w) : (T.cohomologyMap hC.isTransferStable a θ).app S (i.app S w) = (q Y).app S w :=
    (cohomologyMap_comp hC _ _ a S w).symm.trans (cohomologyMap_congr (T := T)
      (f := θ ≫ smashHom hC hWc (toPairHom hC hcof X))
      (g := pointHom hC hWc e he Y) hC (coneGraph_comp_map X.obj φ) a S w)
  have h2 (w) : (q Y₁).app S (i.app S w) = j.app S ((q Y).app S w) :=
    cohomologyMap_square hC (pointHom hC hWc e he Y₁) (smashHom hC hWc (toPairHom hC hcof X))
      (toPairHom hC hcof X) (pointHom hC hWc e he Y) (.of_eq (RelSmash.point_naturality e he
        (toPairHom hC hcof X).hom).symm) a S w
  constructor
  · intro y hy
    obtain ⟨w, hw⟩ := hq Y y
    refine mem_torsionPart.2 ⟨d, hdD, hd.smul_eq_zero hC ?_⟩
    have h3 : d • i.app S w = 0 := hq' Y₁ _ (by
      rw [h2, hw, Hom.app_smul, hy, smul_zero])
    rw [← hw, ← h1, ← Hom.app_smul, h3, map_zero]
  · intro x
    obtain ⟨w, hw⟩ := hq Y₁ x
    refine ⟨d, hdD, (T.cohomologyMap hC.isTransferStable a θ).app S w, ?_⟩
    rw [← hw]
    refine (cohomologyMap_comp hC _ _ a S w).symm.trans ?_
    exact cohomologyMap_congr (T := T) (f := toPairHom hC hcof X ≫ θ)
      (g := pointHom hC hWc e he Y₁) hC (toPair_comp_coneGraph X.obj φ) a S w

omit hdD in
/-- **Orbits of the family.** If the isotropy groups of `S` belong to `𝔉`, then the projection
induces an isomorphism `h^a(S⁺ ∧ X) → h^a(S⁺ ∧ (F⁺ ∧ X))` for each classifying space `F` of `𝔉`. -/
theorem bijective_cohomologyProjection {𝔉 : Set (Subgroup G)} {F : Type u}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (hF : IsFamilyClassifying 𝔉 F)
    (X : C.FullSubcategory) (a : A) (S : Action FintypeCat.{u} G)
    (hS : ∀ s : S.V, MulAction.stabilizer G s ∈ 𝔉) : Function.Bijective
      ((T.cohomologyMap hC.isTransferStable a (projHom hC F X)).app S) := by
  obtain ⟨j, h1, h2⟩ := SetSmash.exists_inverse_mapRight_proj X.obj hF hS
  exact T.bijective_map_op_of_homotopic a
    (hC.isTransferStable.mapRightHom S.V (projHom hC F X)) (ObjectProperty.homMk j) h2 (.of_eq h1)

end StableCohomologyTheory

end TopComb

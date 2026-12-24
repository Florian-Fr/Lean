module

public import TopComb.BurnsideRing.FamilyHomology.TheoryTorsion
public import TopComb.BurnsideRing.FamilyHomology.SetSmashPairs

/-!
# Torsion on numerable `G`-spaces

Let `h` be an additive stable equivariant homology theory for the finite group `G`, `D` a
multiplicative subset of the Burnside ring `A(G)`, and `X` a pointed `G`-space.

* `IsBurnsideTorsion.sigma`: if the groups `h_*(S⁺ ∧ (F_j⁺ ∧ X))` are `D`-torsion, then so are the
  groups for the disjoint union of the `F_j`.
* `IsBurnsideTorsion.of_slabs`, `IsBurnsideTorsion.of_finite_functions`: the property can be tested
  on the slabs of an invariant function, and on the parts of a finite open cover given by functions.
* `IsBurnsideTorsion.of_isFamilyNumerable`: **if the groups are `D`-torsion for all `G`-spaces `Z`
  with a `G`-map to the disjoint union of the orbits `G/H`, `H ∈ 𝔉`, then for all `𝔉`-numerable
  `G`-spaces**, in particular for the classifying space `E(𝔉)`.

This takes the place of the skeleton filtration in the proof of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, IV.(10.3), p. 286.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti Topology

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C)
  {D : Submonoid (BurnsideRing G)}

/-! ### Disjoint unions -/

section Sigma

variable {J : Type u} (F : J → Type u) [∀ j, TopologicalSpace (F j)] [∀ j, MulAction G (F j)]
  [∀ j, ContinuousSMul G (F j)] (S : Type u) [MulAction G S] (X : PointedGSpace.{u} G)

/-- The map `(⨆ S × F_j)⁺ ∧ X → S⁺ ∧ ((⨆ F_j)⁺ ∧ X)`. -/
def sigmaToSet : relSmash (GTopPair.ofSpace (Σ j, DiscreteSet S × F j)) X ⟶
    setSmash S (relSmash (GTopPair.ofSpace (Σ j, F j)) X) :=
  RelSmash.map (E := GTopPair.ofSpace (Σ j, DiscreteSet S × F j))
    (E' := setPair S (GTopPair.ofSpace (Σ j, F j)))
    ⟨⟨⟨fun p ↦ (p.2.1, ⟨p.1, p.2.2⟩), continuous_sigma fun _ ↦
      continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)⟩, fun _ _ ↦ rfl⟩,
      fun _ hp ↦ hp.elim⟩ (𝟙 X) ≫ SetSmash.ofPair S _ X

/-- The map `S⁺ ∧ ((⨆ F_j)⁺ ∧ X) → (⨆ S × F_j)⁺ ∧ X`. -/
def setToSigma : setSmash S (relSmash (GTopPair.ofSpace (Σ j, F j)) X) ⟶
    relSmash (GTopPair.ofSpace (Σ j, DiscreteSet S × F j)) X :=
  SetSmash.toPair S _ X ≫ RelSmash.map (E := setPair S (GTopPair.ofSpace (Σ j, F j)))
    (E' := GTopPair.ofSpace (Σ j, DiscreteSet S × F j))
    ⟨⟨⟨fun p ↦ ⟨p.2.1, (p.1, p.2.2)⟩, continuous_prod_of_discrete_left.2 fun _ ↦
      continuous_sigma fun j ↦ (@continuous_sigmaMk _ (fun j ↦ DiscreteSet S × F j) _ j).comp
        (continuous_const.prodMk continuous_id)⟩, fun _ _ ↦ rfl⟩, fun _ hp ↦ hp.elim⟩ (𝟙 X)

omit [Finite G] in
theorem setToSigma_comp_sigmaToSet : setToSigma F S X ≫ sigmaToSet F S X = 𝟙 _ :=
  SetSmash.hom_ext_pair fun _ _ _ ↦ rfl

/-- The map `(S × F')⁺ ∧ X → S⁺ ∧ (F'⁺ ∧ X)`. -/
def prodToSet (F' : Type u) [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F'] :
    relSmash (GTopPair.ofSpace (DiscreteSet S × F')) X ⟶
      setSmash S (relSmash (GTopPair.ofSpace F') X) :=
  RelSmash.map (E := GTopPair.ofSpace (DiscreteSet S × F'))
    (E' := setPair S (GTopPair.ofSpace F')) ⟨.id G _, fun _ hp ↦ hp.elim⟩ (𝟙 X) ≫
      SetSmash.ofPair S _ X

variable {F}

/-- **Disjoint unions.** -/
theorem IsBurnsideTorsion.sigma (hT : T.IsAdditive) (X : C.FullSubcategory)
    (h : ∀ j, T.IsBurnsideTorsion hC D (hC.halfObj (F j) X)) :
    T.IsBurnsideTorsion hC D (hC.halfObj (Σ j, F j) X) := fun a S x ↦ by
  let Y := hC.halfObj (Σ j, F j) X
  let Z := hC.halfObj (Σ j, DiscreteSet S.V × F j) X
  let r : Z ⟶ hC.isTransferStable.obj S.V Y := ObjectProperty.homMk (sigmaToSet F S.V X.obj)
  let i : hC.isTransferStable.obj S.V Y ⟶ Z := ObjectProperty.homMk (setToSigma F S.V X.obj)
  have hir : i ≫ r = 𝟙 _ :=
    ObjectProperty.hom_ext _ (setToSigma_comp_sigmaToSet F S.V X.obj)
  have h1 : (T.h a).map r ((T.h a).map i x) = x := by
    refine (map_comp_apply a i r x).symm.trans ?_
    rw [hir]
    exact map_id_apply a _ x
  let P : AddSubgroup ((T.h a).obj Z) :=
    ((T.mackeyFunctor hC.isTransferStable a Y).torsionPart D S).toAddSubgroup.comap
      ((T.h a).map r).hom
  have h2 : (T.h a).map i x ∈ P := hT.sigma_induction hC X a P (fun j y ↦ by
    let q : hC.halfObj (DiscreteSet S.V × F j) X ⟶
        hC.isTransferStable.obj S.V (hC.halfObj (F j) X) :=
      ObjectProperty.homMk (prodToSet S.V X.obj (F j))
    have h3 : sigmaPieceHom hC (fun j ↦ DiscreteSet S.V × F j) X j ≫ r =
        q ≫ hC.isTransferStable.mapRightHom S.V (sigmaPieceHom hC F X j) :=
      ObjectProperty.hom_ext _ (RelSmash.hom_ext fun _ _ ↦ rfl)
    have h4 : (T.h a).map r ((T.h a).map
        (sigmaPieceHom hC (fun j ↦ DiscreteSet S.V × F j) X j) y) =
        (T.mackeyMap hC.isTransferStable a (sigmaPieceHom hC F X j)).app S ((T.h a).map q y) := by
      rw [← map_comp_apply, h3, map_comp_apply]
      rfl
    have h5 := Hom.map_mem_torsionPart (T.mackeyMap hC.isTransferStable a (sigmaPieceHom hC F X j))
      (h j a S ((T.h a).map q y))
    rw [← h4] at h5
    exact h5) _
  exact h1 ▸ h2

end Sigma

variable (X : C.FullSubcategory)

/-- A `G`-map `Z → Z'` with a left inverse. -/
theorem IsBurnsideTorsion.half_of_retract {Z Z' : Type u} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
    (h : T.IsBurnsideTorsion hC D (hC.halfObj Z' X)) (i : EquivariantMap G Z Z')
    (r : EquivariantMap G Z' Z) (hir : ∀ z, r (i z) = z) :
    T.IsBurnsideTorsion hC D (hC.halfObj Z X) :=
  h.of_retract hC (halfHom hC i X) (halfHom hC r X) (.of_eq (RelSmash.hom_ext fun z x ↦
    congrArg (fun z ↦ RelSmash.mk (GTopPair.ofSpace Z) X.obj z x) (hir z)))

/-! ### Slabs -/

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {v : Z → ℝ}

/-- The disjoint union of a sequence of slabs. -/
theorem IsBurnsideTorsion.slabSum (hT : T.IsAdditive) (hv : ∀ (g : G) e, v (g • e) = v e)
    (l r : ℕ → ℝ) (h : ∀ k, T.IsBurnsideTorsion hC D (hC.halfObj (slab v hv (l k) (r k)) X)) :
    T.IsBurnsideTorsion hC D (hC.halfObj (SlabSum v hv l r) X) := by
  have h1 : T.IsBurnsideTorsion hC D
      (hC.halfObj (Σ k : ULift.{u} ℕ, slab v hv (l k.down) (r k.down)) X) :=
    .sigma hC hT X fun k ↦ h k.down
  exact h1.half_of_retract hC X
    ⟨⟨fun p ↦ ⟨⟨p.1⟩, p.2⟩, continuous_sigma fun k ↦ @continuous_sigmaMk _
      (fun k : ULift.{u} ℕ ↦ slab v hv (l k.down) (r k.down)) _ ⟨k⟩⟩, fun _ _ ↦ rfl⟩
    ⟨⟨fun p ↦ ⟨p.1.down, p.2⟩, continuous_sigma fun k ↦ @continuous_sigmaMk _
      (fun k : ℕ ↦ slab v hv (l k) (r k)) _ k.down⟩, fun _ _ ↦ rfl⟩ fun _ ↦ rfl

/-- **Slabs.** Let `v ≥ 0` be an invariant continuous function on `Z`. If the property holds for the
slabs `{l ≤ v ≤ r}` with `r ≤ l + 2`, then for `Z`. -/
theorem IsBurnsideTorsion.of_slabs (hT : T.IsAdditive) (hvc : Continuous v) (hv0 : ∀ e, 0 ≤ v e)
    (hv : ∀ (g : G) e, v (g • e) = v e) (h : ∀ l r : ℝ, r ≤ l + 2 →
      T.IsBurnsideTorsion hC D (hC.halfObj (slab v hv l r) X)) :
    T.IsBurnsideTorsion hC D (hC.halfObj Z X) := fun a S y ↦ by
  obtain ⟨f₀, Φ, Q, hh⟩ := exists_slab_factorization hC X hvc hv0 hv
  have hs : ∀ l r : ℕ → ℝ, (∀ k, r k ≤ l k + 2) →
      T.IsBurnsideTorsion hC D (hC.halfObj (SlabSum v hv l r) X) := fun l r hlr ↦
    .slabSum hC X hT hv l r fun k ↦ h _ _ (hlr k)
  have hW : T.IsBurnsideTorsion hC D (hC.coneObj f₀) := by
    refine .cone hC f₀ (hs _ _ fun k ↦ ?_) (hs _ _ fun k ↦ ?_) <;> linarith
  have hs' : T.IsBurnsideTorsion hC D (hC.halfObj (SlabSum v hv (fun k ↦ 2 * (k : ℝ) - 1)
      fun k ↦ 2 * (k : ℝ) + 1) X) := hs _ _ fun k ↦ by linarith
  let p := halfHom hC (slabProj v hv (fun k : ℕ ↦ 2 * (k : ℝ) - 1) fun k ↦ 2 * (k : ℝ) + 1) X
  refine mem_torsionPart_of_exact hC p (coneInclHom hC p) (exact_mackeyMap_coneIncl hC p a S)
    (hs' a S) ?_
  rw [← mackeyMap_congr hC hh, mackeyMap_comp hC]
  exact Hom.map_mem_torsionPart _ (hW a S _)

/-- **Finite covers.** Let `q₀, …, q_{n-1} ≥ 0` be invariant continuous functions on `Z` without
common zeros. If the property holds for all `G`-spaces `Z'` with a `G`-map to one of the sets
`{q_j > 0}`, then for `Z`. -/
theorem IsBurnsideTorsion.of_finite_functions (hT : T.IsAdditive) (n : ℕ) (Z : Type u)
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] (q : ℕ → C(Z, ℝ))
    (hq0 : ∀ j z, 0 ≤ q j z) (hqG : ∀ j (g : G) z, q j (g • z) = q j z)
    (hcov : ∀ z, ∃ j < n, 0 < q j z)
    (h : ∀ (j : ℕ) (Z' : Type u) [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
      (u : EquivariantMap G Z' Z), (∀ z, 0 < q j (u z)) →
        T.IsBurnsideTorsion hC D (hC.halfObj Z' X)) :
    T.IsBurnsideTorsion hC D (hC.halfObj Z X) := by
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
    refine .of_slabs hC X hT (v := v) (continuous_const.mul (hsc.div (hsc.add (q n).continuous)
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

/-! ### Numerable `G`-spaces -/

omit [Finite G] [DiscreteTopology G] [ContinuousSMul G Z] in
/-- On an `𝔉`-numerable `G`-space there is an invariant continuous function `v ≥ 0` and there are
countably many invariant continuous functions `q_j ≥ 0` with `G`-maps from `{q_j > 0}` to the
disjoint union of the orbits `G/H`, `H ∈ 𝔉`, such that `{v ≤ r}` is covered by finitely many of the
sets `{q_j > 0}`. -/
theorem _root_.TopComb.IsFamilyNumerable.exists_functions {𝔉 : Set (Subgroup G)}
    (hZ : IsFamilyNumerable 𝔉 Z) : ∃ (v : C(Z, ℝ)) (q : ℕ → C(Z, ℝ)), (∀ z, 0 ≤ v z) ∧
      (∀ (g : G) z, v (g • z) = v z) ∧ (∀ j z, 0 ≤ q j z) ∧ (∀ j (g : G) z, q j (g • z) = q j z) ∧
      (∀ r : ℝ, ∃ n, ∀ z, v z ≤ r → ∃ j < n, 0 < q j z) ∧
      ∀ (j : ℕ) (Z' : Type u) [TopologicalSpace Z'] [MulAction G Z'] (u : EquivariantMap G Z' Z),
        (∀ z, 0 < q j (u z)) → Nonempty (EquivariantMap G Z' (Σ H : 𝔉, G ⧸ H.1)) := by
  let φ := hZ.classifyingMap
  let q : ℕ → C(Z, ℝ) := fun j ↦
    ⟨fun e ↦ (φ e).weight j, (MilnorJoin.continuous_weight j).comp φ.continuous⟩
  have hq0 : ∀ j z, 0 ≤ q j z := fun j z ↦ (φ z).nonneg j
  have hq1 : ∀ z, HasSum (fun j ↦ q j z) 1 := fun z ↦ (φ z).sum
  have hqG : ∀ j (g : G) z, q j (g • z) = q j z := fun j g z ↦
    (congrArg (fun x ↦ MilnorJoin.weight x j) (φ.map_smul g z) :
      (φ (g • z)).weight j = (g • φ z).weight j)
  have hqle : ∀ j z, q j z ≤ 1 := fun j z ↦ le_hasSum (hq1 z) j fun k _ ↦ hq0 k z
  -- the function `s = ∑ 2⁻ʲ q_j`
  have hbd : ∀ j z, ‖(1 / 2 : ℝ) ^ j * q j z‖ ≤ (1 / 2 : ℝ) ^ j := fun j z ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hq0 j z))]
    exact mul_le_of_le_one_right (by positivity) (hqle j z)
  have hsum : ∀ z, Summable fun j ↦ (1 / 2 : ℝ) ^ j * q j z := fun z ↦
    .of_norm_bounded summable_geometric_two fun j ↦ hbd j z
  let s : Z → ℝ := fun z ↦ ∑' j, (1 / 2 : ℝ) ^ j * q j z
  have hsc : Continuous s := continuous_tsum (fun j ↦ continuous_const.mul (q j).continuous)
    summable_geometric_two hbd
  have hs0 : ∀ z, 0 < s z := fun z ↦ by
    obtain ⟨j, hj⟩ : ∃ j, q j z ≠ 0 := by
      by_contra! h0
      exact zero_ne_one ((hasSum_zero.congr_fun fun j ↦ h0 j).unique (hq1 z))
    exact (hsum z).tsum_pos (fun k ↦ mul_nonneg (by positivity) (hq0 k z)) j
      (mul_pos (by positivity) ((hq0 j z).lt_of_ne' hj))
  refine ⟨⟨fun z ↦ (s z)⁻¹, hsc.inv₀ fun z ↦ (hs0 z).ne'⟩, q, fun z ↦ (inv_pos.2 (hs0 z)).le,
    fun g z ↦ by simp only [ContinuousMap.coe_mk, s, hqG], hq0, hqG, fun r ↦ ?_,
    fun j Z' _ _ u hu ↦ ⟨⟨⟨fun z ↦ (φ (u z)).label j (hu z),
      (MilnorJoin.continuous_label j).comp ((φ.continuous.comp u.continuous).subtype_mk hu)⟩,
      fun g z ↦ ?_⟩⟩⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (|r| + 1)⁻¹ by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, fun z hz ↦ ?_⟩
    by_contra! h0
    have h1 : s z ≤ (1 / 2 : ℝ) ^ n := by
      refine (Summable.tsum_le_tsum (fun j ↦ ?_) (hsum z) ((hq1 z).summable.mul_left _)).trans_eq
        ((tsum_mul_left).trans (by rw [(hq1 z).tsum_eq, mul_one]))
      by_cases hj : j < n
      · rw [le_antisymm (h0 j hj) (hq0 j z), mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (not_lt.1 hj)) (hq0 j z)
    have h2 : (|r| + 1)⁻¹⁻¹ < (s z)⁻¹ := inv_strictAnti₀ (hs0 z) (h1.trans_lt hn)
    rw [inv_inv] at h2
    linarith [show (s z)⁻¹ ≤ r from hz, le_abs_self r]
  · have h1 : ∀ x y : FamilyClassifyingSpace 𝔉, x = g • y → ∀ (hx : 0 < x.weight j)
        (hy : 0 < y.weight j), x.label j hx = g • y.label j hy := by
      rintro _ y rfl hx hy
      rfl
    exact h1 _ _ ((congrArg φ (u.map_smul g z)).trans (φ.map_smul g (u z))) _ _

/-- **Numerable `G`-spaces.** If the groups `h_*(S⁺ ∧ (Z'⁺ ∧ X))` are `D`-torsion for all `G`-spaces
`Z'` with a `G`-map to the disjoint union of the orbits `G/H`, `H ∈ 𝔉`, then they are `D`-torsion
for each `𝔉`-numerable `G`-space. -/
theorem IsBurnsideTorsion.of_isFamilyNumerable (hT : T.IsAdditive) {𝔉 : Set (Subgroup G)}
    (hZ : IsFamilyNumerable 𝔉 Z)
    (h : ∀ (Z' : Type u) [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z'],
      EquivariantMap G Z' (Σ H : 𝔉, G ⧸ H.1) → T.IsBurnsideTorsion hC D (hC.halfObj Z' X)) :
    T.IsBurnsideTorsion hC D (hC.halfObj Z X) := by
  obtain ⟨v, q, hv0, hvG, hq0, hqG, hcov, hlab⟩ := hZ.exists_functions
  refine .of_slabs hC X hT v.continuous hv0 hvG fun l r _ ↦ ?_
  obtain ⟨n, hn⟩ := hcov r
  let ι : EquivariantMap G (slab v hvG l r) Z := GTopPair.inclMap (slab v hvG l r)
  exact .of_finite_functions hC X hT n _ (fun j ↦ (q j).comp ⟨ι, ι.continuous⟩)
    (fun j z ↦ hq0 j _) (fun j g z ↦ hqG j g _) (fun z ↦ hn _ z.2.2) fun j Z' _ _ _ u hu ↦
      h Z' (hlab j Z' (ι.comp u) hu).some

end StableHomologyTheory

end TopComb

module

public import TopComb.ConfigurationCategory.SimplicialCategory
public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.Connectivity.Configuration
public import TopComb.ConvexEquipartitions.ModelRetractOverview
public import TopComb.ConvexEquipartitions.PrimePowerMaps

@[expose] public section

/-!
# The category of the spaces of unordered configurations

For a space `M` let `F(M, n)` be the space of `n` pairwise distinct points of `M`
(`InverseBundle.OrderedConfiguration`) and `UnorderedConfiguration M n = F(M, n)/𝔖_n` its orbit
space.

* `lsCategoryCount_unorderedConfiguration_le`, `normalizedLSCategory_unorderedConfiguration_le`: for
  all `n, d ≥ 2`, `cat(F(ℝ^d, n)/𝔖_n) ≤ (d - 1)(n - 1)`;
* `normalizedLSCategory_unorderedConfiguration`: **if `n` is a prime power and `d ≥ 2`, then
  `cat(F(ℝ^d, n)/𝔖_n) = (d - 1)(n - 1)`**; `lsCategoryCount_unorderedConfiguration` is the version
  that counts open sets, and `normalizedLSCategory_unorderedConfiguration_of_finiteDimensional` is
  the version for a vector space of dimension `d`;
* `sectionalCategory_orbitProj_orderedConfiguration`, `genus_orderedConfiguration`: the sectional
  category of `F(ℝ^d, n) → F(ℝ^d, n)/𝔖_n` and the genus of the `𝔖_n`-space `F(ℝ^d, n)` have the same
  value;
* `le_normalizedLSCategory_unorderedConfiguration`: **if `n` is a prime power, `d ≥ 2`, and there is
  an injective continuous map from `ℝ^d` to a Hausdorff space `M`, then
  `cat(F(M, n)/𝔖_n) ≥ (d - 1)(n - 1)`**.

The lower bound uses that there is no `𝔖_n`-map from `F(ℝ^d, n)` to `W_n^{⊕(d-1)} ∖ 0` for a prime
power `n`. The upper bound uses the deformation retraction of `F(ℝ^d, n)` onto a finite simplicial
complex of dimension `(d - 1)(n - 1)`.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 8.2. The formula is stated there for
  powers of odd primes, and for powers of two if `d` is odd.
* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
* F. Roth, *On the category of Euclidean configuration spaces and associated fibrations*,
  Geometry & Topology Monographs 13 (2008), 447–461.
-/

noncomputable section

open Set Topology MulAction TauCeti ContinuousMap Module
open TopComb.InverseBundle TopComb.ConvexEquipartitions

namespace TopComb.ConfigurationCategory

variable {n d : ℕ}

/-! ### Spaces of configurations -/

/-- **The space `F(M, n)/𝔖_n`** of the unordered configurations of `n` pairwise distinct points. -/
abbrev UnorderedConfiguration (M : Type*) (n : ℕ) : Type _ :=
  orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration M n)

/-- The symmetric group acts freely on `F(M, n)`. -/
theorem isFreeAction_orderedConfiguration (M : Type*) (n : ℕ) :
    IsFreeAction (Equiv.Perm (Fin n)) (OrderedConfiguration M n) := fun σ x h =>
  Equiv.ext fun i => by
    have h1 := OrderedConfiguration.point_smul_apply σ x i
    rw [h] at h1
    exact x.point_injective h1

theorem t2Space_orderedConfiguration (M : Type*) [TopologicalSpace M] [T2Space M] (n : ℕ) :
    T2Space (OrderedConfiguration M n) :=
  inferInstanceAs (T2Space {x : Fin n → M // Function.Injective x})

/-- The `𝔖_n`-map `F(M, n) → F(N, n)` of an injective continuous map `M → N`. -/
def orderedConfigurationMap {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N))
    (hf : Function.Injective f) (n : ℕ) :
    EquivariantMap (Equiv.Perm (Fin n)) (OrderedConfiguration M n) (OrderedConfiguration N n) where
  toFun x := ⟨fun i => f (x.point i), hf.comp x.point_injective⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    f.continuous.comp (OrderedConfiguration.continuous_point i)) _
  map_smul' _ _ := rfl

@[simp] theorem point_orderedConfigurationMap {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (f : C(M, N)) (hf : Function.Injective f) (x : OrderedConfiguration M n)
    (i : Fin n) : (orderedConfigurationMap f hf n x).point i = f (x.point i) := rfl

/-- Homeomorphic spaces have homeomorphic spaces of unordered configurations. -/
def unorderedConfigurationHomeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (n : ℕ) : UnorderedConfiguration M n ≃ₜ UnorderedConfiguration N n where
  toFun := (orderedConfigurationMap (e : C(M, N)) e.injective n).orbitMap
  invFun := (orderedConfigurationMap (e.symm : C(N, M)) e.symm.injective n).orbitMap
  left_inv q := by
    obtain ⟨x, rfl⟩ := orbitProj_surjective q
    rw [EquivariantMap.orbitMap_orbitProj, EquivariantMap.orbitMap_orbitProj]
    exact congrArg _ (Subtype.ext (funext fun i => e.symm_apply_apply (x.point i)))
  right_inv q := by
    obtain ⟨x, rfl⟩ := orbitProj_surjective q
    rw [EquivariantMap.orbitMap_orbitProj, EquivariantMap.orbitMap_orbitProj]
    exact congrArg _ (Subtype.ext (funext fun i => e.apply_symm_apply (x.point i)))
  continuous_toFun := (EquivariantMap.orbitMap _).continuous
  continuous_invFun := (EquivariantMap.orbitMap _).continuous

/-- `F(ℝ^d, n)` is path connected for `d ≥ 2`. -/
theorem pathConnectedSpace_orderedConfiguration (hd : 2 ≤ d) (n : ℕ) :
    PathConnectedSpace (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n) := by
  have := Arrangement.pathConnectedSpace_compl_arr (fun _ => 0) (Configuration.diag n d) fun p => by
    have := Configuration.finrank_diag_add (d := d) p
    rw [Configuration.finrank_tuple]
    omega
  exact (Configuration.homeomorphCompl n d).symm.surjective.pathConnectedSpace
    (Configuration.homeomorphCompl n d).symm.continuous

/-! ### The lower bound -/

/-- `W_n^{⊕c}` as a real representation of the symmetric group. -/
def wsubRepresentation (n c : ℕ) : Representation ℝ (Equiv.Perm (Fin n)) (Wsub n c) where
  toFun σ := (AKS.wsubRep σ).toLinearEquiv.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' σ τ := by rw [map_mul]; rfl

/-- **There is no `𝔖_n`-map from `F(ℝ^d, n)` to `W_n^{⊕(d-1)} ∖ 0`** if `n` is a prime power and
`d ≥ 2` (Theorem 1.2 of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via
equivariant obstruction theory*, Israel J. Math. 200 (2014), arXiv:1202.5504). -/
theorem not_exists_orderedConfiguration_wsub (hn : IsPrimePow n) (hd : 2 ≤ d) :
    ¬∃ f : C(OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n, Wsub n (d - 1)),
      (∀ (σ : Equiv.Perm (Fin n)) x, f (σ • x) = wsubRepresentation n (d - 1) σ (f x)) ∧
        ∀ x, f x ≠ 0 := by
  classical
  rintro ⟨f, hf, h0⟩
  let F : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ := fun x =>
    if h : Function.Injective x then (f ⟨x, h⟩).1 else 0
  have hF (x : Configuration.Tuple n d) (h : Function.Injective x) : F x = (f ⟨x, h⟩).1 :=
    dite_eq_left h
  refine not_exists_isSrMap_conf_Wne hn hd ⟨F, ?_, fun x hx => ?_, fun σ x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : {x : Configuration.Tuple n d | Function.Injective x}.domRestrict F =
        fun x => (f x).1 := funext fun x => hF x.1 x.2
    rw [h1]
    exact continuous_subtype_val.comp f.continuous
  · rw [hF x hx]
    exact ⟨mem_Wsub.1 (f _).2, fun h => h0 _ (Subtype.ext h)⟩
  · have hx' : Function.Injective (tupAct σ x) := hx.comp σ.symm.injective
    rw [hF x hx, hF _ hx']
    exact (congrArg Subtype.val (hf σ ⟨x, hx⟩)).trans (AKS.coe_wsubRep_apply σ _)

theorem normalSpace_orderedConfiguration (d n : ℕ) :
    NormalSpace (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n) :=
  inferInstanceAs (NormalSpace {x : Fin n → EuclideanSpace ℝ (Fin d) // Function.Injective x})

/-- The genus of the `𝔖_n`-space `F(ℝ^d, n)` is at least `(d - 1)(n - 1) + 1` for a prime power
`n`. -/
theorem lt_genus_orderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d) :
    (((d - 1) * (n - 1) + 1 : ℕ) : ℕ∞) ≤
      GroupGenus.genus (Equiv.Perm (Fin n))
        (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n) := by
  have := normalSpace_orderedConfiguration d n
  have h := finrank_lt_genus _ (not_exists_orderedConfiguration_wsub hn hd)
  rwa [finrank_Wsub hn.pos, mul_comm] at h

section Target

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction (Equiv.Perm (Fin n)) Y]
  [ContinuousConstSMul (Equiv.Perm (Fin n)) Y]

/-- **The category of the orbit space of a free `𝔖_n`-space with an `𝔖_n`-map from `F(ℝ^d, n)`** is
at least `(d - 1)(n - 1)` for a prime power `n`. This version counts open sets. -/
theorem lt_lsCategoryCount_of_orderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d)
    (hfree : IsFreeAction (Equiv.Perm (Fin n)) Y)
    (e : EquivariantMap (Equiv.Perm (Fin n))
      (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n) Y) :
    (((d - 1) * (n - 1) + 1 : ℕ) : ℕ∞) ≤
      lsCategoryCount (orbitRel.Quotient (Equiv.Perm (Fin n)) Y) univ :=
  (lt_genus_orderedConfiguration hn hd).trans <|
    (GroupGenus.genus_mono e.toContinuousMap e.map_smul').trans <|
      genus_le_lsCategoryCount hfree.isQuotientCoveringMap_of_finite

end Target

section Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Unordered configurations in a space that contains `ℝ^d`**, counting open sets: if `n` is a
prime power, `d ≥ 2` and `M` is a Hausdorff space with an injective continuous map `ℝ^d → M`, then a
cover of `F(M, n)/𝔖_n` by open sets with nullhomotopic inclusions has at least `(d - 1)(n - 1) + 1`
members. -/
theorem lt_lsCategoryCount_unorderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d)
    (f : C(EuclideanSpace ℝ (Fin d), M)) (hf : Function.Injective f) :
    (((d - 1) * (n - 1) + 1 : ℕ) : ℕ∞) ≤ lsCategoryCount (UnorderedConfiguration M n) univ :=
  have := t2Space_orderedConfiguration M n
  lt_lsCategoryCount_of_orderedConfiguration hn hd (isFreeAction_orderedConfiguration M n)
    (orderedConfigurationMap f hf n)

/-- **Unordered configurations in a space that contains `ℝ^d`** (Section 8.2 of P. V. M. Blagojević,
W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015),
arXiv:1207.2852): if `n` is a prime power, `d ≥ 2` and `M` is a Hausdorff space with an injective
continuous map `ℝ^d → M`, then `cat(F(M, n)/𝔖_n) ≥ (d - 1)(n - 1)`. In particular this holds for a
Hausdorff `d`-manifold `M ≠ ∅`. -/
theorem le_normalizedLSCategory_unorderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d)
    (f : C(EuclideanSpace ℝ (Fin d), M)) (hf : Function.Injective f) :
    (((d - 1) * (n - 1) : ℕ) : ℕ∞) ≤ normalizedLSCategory (UnorderedConfiguration M n) := by
  rw [normalizedLSCategory_def]
  refine ENat.le_sub_of_add_le_left ENat.one_ne_top ?_
  rw [add_comm]
  exact_mod_cast lt_lsCategoryCount_unorderedConfiguration hn hd f hf

end Manifold

/-! ### The upper bound -/

/-- The action of the symmetric group on the realization of the complex of cells. -/
@[instance_reducible]
def cellComplexAction (d n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Realization (cellComplex d n)) where
  smul σ q := ⟨AKS.pAct σ q.1, TopObstruction.pAct_mem_realization freeCx_cellComplex.inv σ q.2⟩
  one_smul q := Subtype.ext (AKS.pAct_one q.1)
  mul_smul σ τ q := Subtype.ext (AKS.pAct_mul σ τ q.1)

attribute [local instance] cellComplexAction

/-- **`F(ℝ^d, n)` is an equivariant homotopy retract of the complex of cells**: there are `𝔖_n`-maps
`F(ℝ^d, n) → |K| → F(ℝ^d, n)` whose composition is `𝔖_n`-homotopic to the identity, and the first
map is surjective. -/
theorem exists_equivariantMap_cellComplex (hn : 2 ≤ n) :
    ∃ (g : EquivariantMap (Equiv.Perm (Fin n)) (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n)
        (Realization (cellComplex d n)))
      (r : EquivariantMap (Equiv.Perm (Fin n)) (Realization (cellComplex d n))
        (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n)),
      Function.Surjective g ∧ EquivariantHomotopic (EquivariantMap.id _ _) (r.comp g) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv := isCellSection_cellVertex (d := d) (m := m)
  have hve := cellVertex_smul (d := d) (m := m)
  obtain ⟨r, hr, hrM, H, hH⟩ := exists_homotopyRel_cellModel_conf (d := d) hn hv hve
  let E := cellModelHomeomorph (d := d) hn hv
  let c := confCoordinates (m + 1) d
  let g₀ : C(OrderedConfiguration (EuclideanSpace ℝ (Fin d)) (m + 1),
      Realization (cellComplex d (m + 1))) :=
    ⟨fun x => E.symm ⟨(c (r x)).1, hr x⟩, E.symm.continuous.comp
      ((continuous_subtype_val.comp (c.continuous.comp r.continuous)).subtype_mk _)⟩
  let r₀ : C(Realization (cellComplex d (m + 1)),
      OrderedConfiguration (EuclideanSpace ℝ (Fin d)) (m + 1)) :=
    ⟨fun q => c.symm ⟨(E q).1, injective_of_mem_cellModel hn hv (E q).2⟩, c.symm.continuous.comp
      ((continuous_subtype_val.comp E.continuous).subtype_mk _)⟩
  have hrg (x) : r₀ (g₀ x) = r x := by
    refine c.injective (Subtype.ext ?_)
    refine (congrArg Subtype.val (c.apply_symm_apply _)).trans ?_
    have h := congrArg Subtype.val (E.apply_symm_apply ⟨(c (r x)).1, hr x⟩)
    exact h
  have hre (σ : Equiv.Perm (Fin (m + 1)))
      (x : OrderedConfiguration (EuclideanSpace ℝ (Fin d)) (m + 1)) :
      (r (σ • x)).1 = tupAct σ (r x).1 := by
    have h := hH σ 1 x (σ • x) rfl
    have h1 (y) : (H (1, y)).1 = (r y).1 := congrArg Subtype.val (H.apply_one y)
    exact (h1 _).symm.trans (h.trans (congrArg (tupAct σ) (h1 x)))
  have hg (σ : Equiv.Perm (Fin (m + 1))) (x) : g₀ (σ • x) = σ • g₀ x := by
    refine E.injective (Subtype.ext ?_)
    have h1 (y) : (E (g₀ y)).1 = (c (r y)).1 :=
      congrArg Subtype.val (E.apply_symm_apply ⟨(c (r y)).1, hr y⟩)
    have h2 : (E (σ • g₀ x)).1 = tupAct σ (E (g₀ x)).1 := cellCombination_pAct hve σ (g₀ x).1
    rw [h1, h2, h1]
    funext a
    exact congrArg WithLp.ofLp (congrFun (hre σ x) a)
  have hr₀ (σ : Equiv.Perm (Fin (m + 1))) (q) : r₀ (σ • q) = σ • r₀ q := by
    refine Subtype.ext (funext fun a => ?_)
    have h2 : (E (σ • q)).1 = tupAct σ (E q).1 := cellCombination_pAct hve σ q.1
    exact congrArg (WithLp.toLp 2) (congrFun h2 a)
  have hsurj : Function.Surjective g₀ := fun q => by
    have h1 : (c (r₀ q)).1 = (E q).1 := congrArg Subtype.val (c.apply_symm_apply _)
    refine ⟨r₀ q, E.injective (Subtype.ext ?_)⟩
    refine (congrArg Subtype.val (E.apply_symm_apply ⟨(c (r (r₀ q))).1, hr _⟩)).trans ?_
    exact (congrArg (fun x => (c x).1) (hrM _ (h1 ▸ (E q).2))).trans h1
  refine ⟨⟨g₀, hg⟩, ⟨r₀, hr₀⟩, hsurj, equivariantHomotopic_iff_exists.2
    ⟨H.toHomotopy.toContinuousMap, fun σ t x => Subtype.ext (hH σ t x (σ • x) rfl), H.apply_zero,
    fun x => ?_⟩⟩
  exact (H.apply_one x).trans (hrg x).symm

/-- **An upper bound for the category of `F(ℝ^d, n)/𝔖_n`**, counting open sets: for `n, d ≥ 2` the
space is covered by `(d - 1)(n - 1) + 1` open sets with nullhomotopic inclusions. -/
theorem lsCategoryCount_unorderedConfiguration_le (hn : 2 ≤ n) (hd : 2 ≤ d) :
    lsCategoryCount (UnorderedConfiguration (EuclideanSpace ℝ (Fin d)) n) univ ≤
      ((d - 1) * (n - 1) + 1 : ℕ) := by
  obtain ⟨g, r, hg, h⟩ := exists_equivariantMap_cellComplex (d := d) hn
  have hrg : (r.orbitMap.comp g.orbitMap).Homotopic (ContinuousMap.id _) := by
    rw [← EquivariantMap.orbitMap_comp, ← EquivariantMap.orbitMap_id]
    exact h.orbitMap_homotopic.symm
  have := pathConnectedSpace_orderedConfiguration hd n
  have : PathConnectedSpace (orbitRel.Quotient (Equiv.Perm (Fin n))
      (Realization (cellComplex d n))) :=
    (orbitProj_surjective.comp hg).pathConnectedSpace
      ((orbitProj _ _).continuous.comp g.toContinuousMap.continuous)
  refine (lsCategoryCount_le_of_mapsTo g.orbitMap r.orbitMap hrg (mapsTo_univ _ _)).trans
    (lsCategoryCount_orbitSpace_realization_le (fun _ _ => rfl) freeCx_cellComplex.down
      fun c hc => ?_)
  rw [mul_comm]
  exact card_le_of_mem_cellComplex hc

/-- **An upper bound for the category of `F(ℝ^d, n)/𝔖_n`**: it is at most `(d - 1)(n - 1)` for all
`n, d ≥ 2`. -/
theorem normalizedLSCategory_unorderedConfiguration_le (hn : 2 ≤ n) (hd : 2 ≤ d) :
    normalizedLSCategory (UnorderedConfiguration (EuclideanSpace ℝ (Fin d)) n) ≤
      ((d - 1) * (n - 1) : ℕ) :=
  normalizedLSCategory_le_iff.2 (by exact_mod_cast lsCategoryCount_unorderedConfiguration_le hn hd)

/-! ### The formula for prime powers -/

/-- **The category of `F(ℝ^d, n)/𝔖_n` for a prime power `n`**, counting open sets: the least number
of open sets with nullhomotopic inclusions that cover the space is `(d - 1)(n - 1) + 1`. -/
theorem lsCategoryCount_unorderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d) :
    lsCategoryCount (UnorderedConfiguration (EuclideanSpace ℝ (Fin d)) n) univ =
      ((d - 1) * (n - 1) + 1 : ℕ) :=
  le_antisymm (lsCategoryCount_unorderedConfiguration_le hn.two_le hd)
    (lt_lsCategoryCount_unorderedConfiguration hn hd (.id _) Function.injective_id)

/-- **The Lusternik–Schnirelmann category of `F(ℝ^d, n)/𝔖_n` is `(d - 1)(n - 1)`** if `n` is a prime
power and `d ≥ 2` (Section 8.2 of P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology
of configuration spaces*, J. Topology 8 (2015), arXiv:1207.2852, for powers of odd primes, and for
powers of two if `d` is odd). -/
theorem normalizedLSCategory_unorderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d) :
    normalizedLSCategory (UnorderedConfiguration (EuclideanSpace ℝ (Fin d)) n) =
      ((d - 1) * (n - 1) : ℕ) :=
  le_antisymm (normalizedLSCategory_unorderedConfiguration_le hn.two_le hd)
    (le_normalizedLSCategory_unorderedConfiguration hn hd (.id _) Function.injective_id)

/-- **The category of the unordered configurations in a vector space** of finite dimension `≥ 2`:
`cat(F(E, n)/𝔖_n) = (dim E - 1)(n - 1)` for a prime power `n`. -/
theorem normalizedLSCategory_unorderedConfiguration_of_finiteDimensional (hn : IsPrimePow n)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (hE : 2 ≤ finrank ℝ E) :
    normalizedLSCategory (UnorderedConfiguration E n) = ((finrank ℝ E - 1) * (n - 1) : ℕ) := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  rw [(unorderedConfigurationHomeomorph e.toHomeomorph n).normalizedLSCategory_eq]
  exact normalizedLSCategory_unorderedConfiguration hn hE

/-- **The genus of the `𝔖_n`-space `F(ℝ^d, n)`** is `(d - 1)(n - 1) + 1` for a prime power `n`. -/
theorem genus_orderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d) :
    GroupGenus.genus (Equiv.Perm (Fin n)) (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n) =
      ((d - 1) * (n - 1) + 1 : ℕ) := by
  have := t2Space_orderedConfiguration (EuclideanSpace ℝ (Fin d)) n
  have hp := (isFreeAction_orderedConfiguration
    (EuclideanSpace ℝ (Fin d)) n).isQuotientCoveringMap_of_finite
  exact le_antisymm ((genus_le_lsCategoryCount hp).trans
    (lsCategoryCount_unorderedConfiguration_le hn.two_le hd)) (lt_genus_orderedConfiguration hn hd)

/-- **The sectional category of the covering `F(ℝ^d, n) → F(ℝ^d, n)/𝔖_n`** is `(d - 1)(n - 1)` for a
prime power `n`: the base space is covered by `(d - 1)(n - 1) + 1` open sets with sections, but not
by fewer. -/
theorem sectionalCategory_orbitProj_orderedConfiguration (hn : IsPrimePow n) (hd : 2 ≤ d) :
    sectionalCategory (orbitProj (Equiv.Perm (Fin n))
      (OrderedConfiguration (EuclideanSpace ℝ (Fin d)) n)) = ((d - 1) * (n - 1) : ℕ) := by
  have := t2Space_orderedConfiguration (EuclideanSpace ℝ (Fin d)) n
  have hp := (isFreeAction_orderedConfiguration
    (EuclideanSpace ℝ (Fin d)) n).isQuotientCoveringMap_of_finite
  rw [sectionalCategory_def, ← genus_eq_sectionalCategoryCount hp, genus_orderedConfiguration hn hd]
  norm_cast

end TopComb.ConfigurationCategory

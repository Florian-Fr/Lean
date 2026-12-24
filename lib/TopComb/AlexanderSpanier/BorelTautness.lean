module

public import TopComb.AlexanderSpanier.StageComparison
public import TopComb.AlexanderSpanier.Tautness
public import TopComb.TransformationGroups.FamilyJoin.IndexedJoin
public import TopComb.TransformationGroups.OneTypeExtension
public import TopComb.TransformationGroups.OrbitSpace
public import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Tautness in equivariant Alexander–Spanier cohomology

Let `G` be a compact topological group, e.g. a compact Lie group, and `X` a `G`-space. We consider
`H_Gⁿ(X; M) = H̄ⁿ((EG × X)/G; M)`, the Alexander–Spanier cohomology of the Borel construction formed
with Milnor's countable join `EG`. An invariant subset `A` of `X` is taut if the canonical map
`colim_V H_G^*(V; M) → H_G^*(A; M)` over the open invariant neighbourhoods `V` of `A` is bijective.
This holds in each of the following cases (T. tom Dieck, *Transformation Groups*, III.(3.15),
Exercise 3; for the trivial group W. S. Massey, *Homology and Cohomology Theory*, 1978).

* `AlexanderSpanier.isTaut_of_isCompact`: `A` is compact and `X` is a Hausdorff space;
* `AlexanderSpanier.isTaut_of_isClosed`: `A` is closed and `X` is a paracompact Hausdorff space;
* `AlexanderSpanier.isTaut_of_metrizable`: `X` is metrizable;
* `AlexanderSpanier.isTaut_of_retraction`: `A` is a `G`-retract of an invariant neighbourhood.

**Proof.** In a fixed degree the group `H_Gⁿ(X; M)` is `H̄ⁿ((E × X)/G; M)` for a finite stage `E`
of `EG` (`JoinStages.bijective_stage`), and `E` is compact. The subspace `(E × A)/G` of `(E × X)/G`
is taut by the corresponding results for spaces without a group action, and by the tube lemma every
neighbourhood of it contains `(E × V)/G` for an open invariant neighbourhood `V` of `A`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction

namespace TopComb.AlexanderSpanier

open JoinStages

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]

/-! ### Equivariant Alexander–Spanier cohomology -/

variable (G X) in
/-- The Borel construction `(EG × X)/G` with Milnor's countable join `EG`. -/
abbrev BorelSpace : Type u := orbitRel.Quotient G (MilnorJoin G × X)

/-- The map of Borel constructions induced by an equivariant map. -/
def borelInduced (f : EquivariantMap G X Y) : C(BorelSpace G X, BorelSpace G Y) :=
  MilnorJoin.onOrbits ((ContinuousMap.id (MilnorJoin G)).prodMap f.toContinuousMap)
    fun g z => Prod.ext rfl (f.map_smul' g z.2)

variable (M : Type*) [AddCommGroup M] (R : Type*) [CommRing R] [Module R M] (n : ℕ)

variable (G X) in
/-- **Equivariant Alexander–Spanier cohomology** `H_Gⁿ(X; M) = H̄ⁿ((EG × X)/G; M)`. -/
abbrev BorelCohomology : Type _ := Cohomology (BorelSpace G X) M R n

variable {M n}

/-- The map `H_Gⁿ(Y; M) → H_Gⁿ(X; M)` of an equivariant map `X → Y`. -/
abbrev borelMap (f : EquivariantMap G X Y) :
    BorelCohomology G Y M R n →ₗ[R] BorelCohomology G X M R n :=
  map R (borelInduced f)

theorem borelMap_borelMap (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y)
    (c : BorelCohomology G Z M R n) : borelMap R f (borelMap R g c) = borelMap R (g.comp f) c := by
  rw [borelMap, borelMap, map_map]
  refine congrArg (fun f => map R f c) (ContinuousMap.ext fun z => ?_)
  exact Quotient.inductionOn z fun _ => rfl

/-- The inclusion of invariant subsets as an equivariant map. -/
def subsetIncl {A V : SubMulAction G X} (h : A ≤ V) : EquivariantMap G A V where
  toFun a := ⟨a.1, h a.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _
  map_smul' _ _ := rfl

variable (M) in
/-- **Tautness** with respect to `H_G^*(-; M)` (T. tom Dieck, *Transformation Groups*, III.(3.5), in
the absolute form): the map `colim_V H_G^*(V; M) → H_G^*(A; M)` over the open invariant
neighbourhoods `V` of `A` is bijective. Elementwise: every class of `A` extends to some `V`, and a
class of `V` that vanishes on `A` vanishes on some smaller `V'`. -/
def IsTaut (A : SubMulAction G X) : Prop :=
  (∀ n (y : BorelCohomology G A M R n), ∃ (V : SubMulAction G X) (hAV : A ≤ V),
    IsOpen (V : Set X) ∧ ∃ x : BorelCohomology G V M R n, borelMap R (subsetIncl hAV) x = y) ∧
  ∀ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) →
    ∀ n (x : BorelCohomology G V M R n), borelMap R (subsetIncl hAV) x = 0 →
      ∃ (V' : SubMulAction G X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
        borelMap R (subsetIncl hV'V) x = 0

/-! ### Reduction to the finite stages -/

/-- The map `(E_N × X)/G → (E_N × Y)/G` induced by an equivariant map. -/
def stageInduced (N : ℕ) (f : EquivariantMap G X Y) :
    C(Orbits (stage G N) X, Orbits (stage G N) Y) :=
  MilnorJoin.onOrbits ((ContinuousMap.id (stage G N)).prodMap f.toContinuousMap)
    fun g z => Prod.ext rfl (f.map_smul' g z.2)

@[simp] theorem stageInduced_mk (N : ℕ) (f : EquivariantMap G X Y) (p : stage G N × X) :
    stageInduced N f (Quotient.mk _ p) = Quotient.mk _ (p.1, f p.2) := rfl

theorem stageInduced_comp (N : ℕ) (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    (stageInduced N g).comp (stageInduced N f) = stageInduced N (g.comp f) :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

theorem stageIncl_natural (N : ℕ) (f : EquivariantMap G X Y) :
    (borelInduced f).comp (stageIncl G X N) = (stageIncl G Y N).comp (stageInduced N f) :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

theorem map_stageIncl_borelMap (N : ℕ) (f : EquivariantMap G X Y) (c : BorelCohomology G Y M R n) :
    map R (stageIncl G X N) (borelMap R f c) =
      map R (stageInduced N f) (map R (stageIncl G Y N) c) := by
  rw [borelMap, map_map, map_map, stageIncl_natural]

/-- The inclusion of an invariant subset. -/
def coeIncl (A : SubMulAction G X) : EquivariantMap G A X where
  toFun a := a.1
  continuous_toFun := continuous_subtype_val
  map_smul' _ _ := rfl

theorem mk_mem_range_stageInduced (N : ℕ) (A : SubMulAction G X) (p : stage G N × X) :
    Quotient.mk _ p ∈ range (stageInduced N (coeIncl A)) ↔ p.2 ∈ A := by
  rw [stageInduced, range_onOrbits]
  constructor
  · rintro ⟨q, rfl⟩
    exact q.2.2
  · exact fun h => ⟨(p.1, ⟨p.2, h⟩), rfl⟩

variable [IsTopologicalGroup G] [ContinuousSMul G X]

theorem isEmbedding_stageInduced (N : ℕ) (A : SubMulAction G X) :
    IsEmbedding (stageInduced N (coeIncl A)) :=
  isEmbedding_onOrbits _ _ (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

theorem isOpenEmbedding_stageInduced (N : ℕ) (V : SubMulAction G X) (hV : IsOpen (V : Set X)) :
    IsOpenEmbedding (stageInduced N (coeIncl V)) :=
  isOpenEmbedding_onOrbits _ _ (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- **The tube lemma for orbit spaces**: for compact `G` every open neighbourhood of `(E_N × A)/G`
in `(E_N × X)/G` contains `(E_N × V)/G` for an open invariant neighbourhood `V` of `A`. -/
theorem exists_tube [CompactSpace G] (N : ℕ) (A : SubMulAction G X)
    {U : Set (Orbits (stage G N) X)} (hU : IsOpen U)
    (hA : range (stageInduced N (coeIncl A)) ⊆ U) :
    ∃ V : SubMulAction G X, A ≤ V ∧ IsOpen (V : Set X) ∧
      range (stageInduced N (coeIncl V)) ⊆ U := by
  have : CompactSpace (stage G N) := isCompact_iff_compactSpace.1 (isCompact_stage N)
  let V : SubMulAction G X :=
    { carrier := {x | ∀ e : stage G N, Quotient.mk _ (e, x) ∈ U}
      smul_mem' := fun g x hx e => by
        have h : (Quotient.mk _ (e, g • x) : Orbits (stage G N) X) = Quotient.mk _ (g⁻¹ • e, x) :=
          Quotient.sound ⟨g, Prod.ext (smul_inv_smul g e) rfl⟩
        rw [h]
        exact hx _ }
  refine ⟨V, fun a ha e => hA ((mk_mem_range_stageInduced N A (e, a)).2 ha), ?_, ?_⟩
  · have hc : IsClosed {p : stage G N × X | Quotient.mk _ p ∉ U} :=
      (hU.preimage continuous_quotient_mk').isClosed_compl
    have := isClosedMap_snd_of_compactSpace _ hc
    rw [← isOpen_compl_iff] at this
    convert this using 1
    ext x
    simp only [SetLike.mem_coe, mem_compl_iff, mem_image, Prod.exists, exists_eq_right, not_exists]
    exact forall_congr' fun e => not_not.symm
  · rintro _ ⟨z, rfl⟩
    induction z using Quotient.inductionOn with | _ p
    exact p.2.2 p.1

/-- **Tautness and the finite stages**: for compact `G` an invariant subset `A` of `X` is taut if
the subspaces `(E_N × A)/G` of `(E_N × X)/G` have small retractions. -/
theorem isTaut_of_hasSmallRetractions [CompactSpace G] (A : SubMulAction G X)
    (h : ∀ N, HasSmallRetractions (range (stageInduced N (coeIncl A)))) : IsTaut M R A := by
  constructor
  · intro n y
    obtain ⟨U, hU, hAU, d, hd⟩ := (h (n + 1)).exists_extension R (isEmbedding_stageInduced _ A)
      (map R (stageIncl G A (n + 1)) y)
    obtain ⟨V, hAV, hV, hVU⟩ := exists_tube (n + 1) A hU (range_subset_iff.2 hAU)
    let j : C(Orbits (stage G (n + 1)) V, U) :=
      ⟨fun z => ⟨_, hVU (mem_range_self z)⟩, (map_continuous _).subtype_mk _⟩
    obtain ⟨x, hx⟩ := (bijective_stage V R (Nat.lt_succ_self n)).2 (map R j d)
    refine ⟨V, hAV, hV, x, (bijective_stage A R (Nat.lt_succ_self n)).1 ?_⟩
    rw [map_stageIncl_borelMap, hx, ← hd, map_map]
    refine congrArg (fun f => map R f d) (ContinuousMap.ext fun z => ?_)
    exact Quotient.inductionOn z fun _ => rfl
  · intro V hAV hV n x hx
    let e := stageInduced (n + 1) (coeIncl V)
    let i := stageInduced (n + 1) (subsetIncl hAV)
    have he : IsOpenEmbedding e := isOpenEmbedding_stageInduced _ V hV
    have hei : e.comp i = stageInduced (n + 1) (coeIncl A) := stageInduced_comp _ _ _
    have hi : IsEmbedding i := by
      refine IsEmbedding.of_comp i.continuous e.continuous ?_
      rw [← ContinuousMap.coe_comp, hei]
      exact isEmbedding_stageInduced _ A
    have hr : HasSmallRetractions (range i) := by
      have h₁ : range (stageInduced (n + 1) (coeIncl A)) = e '' range i := by
        rw [← hei, ContinuousMap.coe_comp, range_comp]
      have h₂ := (h (n + 1)).preimage he (h₁ ▸ image_subset_range e _)
      rwa [h₁, preimage_image_eq _ he.injective] at h₂
    have h₀ : map R i (map R (stageIncl G V (n + 1)) x) = 0 := by
      rw [← map_stageIncl_borelMap, hx, map_zero]
    obtain ⟨U, hU, hAU, hU₀⟩ := hr.exists_restriction_eq_zero R hi h₀
    obtain ⟨V', hAV', hV', hVU⟩ := exists_tube (n + 1) A (he.isOpenMap U hU) (by
      rintro _ ⟨z, rfl⟩
      rw [← hei]
      exact ⟨i z, hAU z, rfl⟩)
    have hle : V' ≤ V := fun x hx => by
      obtain ⟨u, -, hu⟩ := hVU ⟨Quotient.mk _
        (⟨vertexPoint 0 1, vertexPoint_mem_stage (Nat.zero_le _) 1⟩, ⟨x, hx⟩), rfl⟩
      exact (mk_mem_range_stageInduced (n + 1) V (_, x)).1 ⟨u, hu⟩
    refine ⟨V', hAV', hle, hV', (bijective_stage V' R (Nat.lt_succ_self n)).1 ?_⟩
    have hj (z : Orbits (stage G (n + 1)) V') : stageInduced (n + 1) (subsetIncl hle) z ∈ U := by
      obtain ⟨u, hu, huz⟩ := hVU (mem_range_self z)
      have : e (stageInduced (n + 1) (subsetIncl hle) z) = e u := by
        rw [huz]
        exact Quotient.inductionOn z fun _ => rfl
      rwa [he.injective this]
    let j : C(Orbits (stage G (n + 1)) V', U) :=
      ⟨fun z => ⟨_, hj z⟩, (map_continuous _).subtype_mk _⟩
    have hj' : (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Orbits (stage G (n + 1)) V)).comp j =
        stageInduced (n + 1) (subsetIncl hle) := rfl
    have h₃ := congrArg (map R j) hU₀
    rw [map_map, hj', map_zero] at h₃
    exact (map_stageIncl_borelMap R (n + 1) (subsetIncl hle) x).trans
      (h₃.trans (map_zero _).symm)

/-! ### The four cases -/

/-- **Compact subspaces of Hausdorff `G`-spaces are taut** (T. tom Dieck, *Transformation Groups*,
III.(3.15), Exercise 3 (i)). -/
theorem isTaut_of_isCompact [CompactSpace G] [T2Space G] [T2Space X] (A : SubMulAction G X)
    (hA : IsCompact (A : Set X)) : IsTaut M R A := by
  refine isTaut_of_hasSmallRetractions R A fun N => ?_
  have : CompactSpace (stage G N) := isCompact_iff_compactSpace.1 (isCompact_stage N)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : T2Space (Orbits (stage G N) X) := t2Space_orbitRel_quotient
  exact hasSmallRetractions_of_isCompact (isCompact_range (map_continuous _))

/-- **Closed subspaces of paracompact Hausdorff `G`-spaces are taut** (T. tom Dieck, *Transformation
Groups*, III.(3.15), Exercise 3 (ii)). -/
theorem isTaut_of_isClosed [CompactSpace G] [T2Space G] [ParacompactSpace X] [T2Space X]
    (A : SubMulAction G X) (hA : IsClosed (A : Set X)) : IsTaut M R A := by
  refine isTaut_of_hasSmallRetractions R A fun N => ?_
  have : CompactSpace (stage G N) := isCompact_iff_compactSpace.1 (isCompact_stage N)
  have : T2Space (Orbits (stage G N) X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (Orbits (stage G N) X) := paracompactSpace_orbitRel_quotient
  refine hasSmallRetractions_of_isClosed ?_
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  have : Quotient.mk (orbitRel G (stage G N × X)) ⁻¹' range (stageInduced N (coeIncl A)) =
      Prod.snd ⁻¹' (A : Set X) := Set.ext fun p => mk_mem_range_stageInduced N A p
  exact this ▸ hA.preimage continuous_snd

/-- **All invariant subspaces of a Hausdorff `G`-space with paracompact open subspaces are
taut.** -/
theorem isTaut_of_forall_paracompact [CompactSpace G] [T2Space G] [T2Space X]
    (hX : ∀ V : Set X, IsOpen V → ParacompactSpace V) (A : SubMulAction G X) : IsTaut M R A := by
  refine isTaut_of_hasSmallRetractions R A fun N => ?_
  have : CompactSpace (stage G N) := isCompact_iff_compactSpace.1 (isCompact_stage N)
  refine hasSmallRetractions_of_paracompact fun U hU hAU => ?_
  obtain ⟨V, hAV, hV, hVU⟩ := exists_tube N A hU hAU
  have he := isOpenEmbedding_stageInduced N V hV
  have : ParacompactSpace V := hX _ hV
  have : T2Space (Orbits (stage G N) V) := t2Space_orbitRel_quotient
  have : ParacompactSpace (Orbits (stage G N) V) := paracompactSpace_orbitRel_quotient
  let φ : Orbits (stage G N) V ≃ₜ range (stageInduced N (coeIncl V)) :=
    he.isEmbedding.toHomeomorph
  refine ⟨_, he.isOpen_range, ?_, hVU, φ.symm.isClosedEmbedding.paracompactSpace, φ.t2Space⟩
  rintro _ ⟨z, rfl⟩
  refine ⟨stageInduced N (subsetIncl hAV) z, ?_⟩
  exact Quotient.inductionOn z fun _ => rfl

/-- **All invariant subspaces of metrizable `G`-spaces are taut** (T. tom Dieck, *Transformation
Groups*, III.(3.15), Exercise 3 (iii)). -/
theorem isTaut_of_metrizable [CompactSpace G] [T2Space G] [TopologicalSpace.MetrizableSpace X]
    (A : SubMulAction G X) : IsTaut M R A := by
  refine isTaut_of_forall_paracompact R (fun V _ => ?_) A
  let := TopologicalSpace.metrizableSpaceMetric V
  infer_instance

/-- **`G`-retracts of invariant neighbourhoods are taut** (T. tom Dieck, *Transformation Groups*,
III.(3.15), Exercise 3 (iv)). There is no condition on the space `X`. -/
theorem isTaut_of_retraction [CompactSpace G] (A N : SubMulAction G X)
    (hN : (N : Set X) ∈ 𝓝ˢ (A : Set X)) (r : EquivariantMap G N A)
    (hr : ∀ (a : A) (h : a.1 ∈ N), r ⟨a.1, h⟩ = a) : IsTaut M R A := by
  refine isTaut_of_hasSmallRetractions R A fun k => ?_
  let V : SubMulAction G X :=
    { carrier := interior N
      smul_mem' := fun g x hx => by
        have ho : IsOpen ((g • ·) '' interior (N : Set X)) :=
          isOpenMap_smul g _ isOpen_interior
        refine interior_maximal ?_ ho ⟨x, hx, rfl⟩
        rintro _ ⟨y, hy, rfl⟩
        exact N.smul_mem g (interior_subset hy) }
  have hAV : A ≤ V := fun a ha => subset_interior_iff_mem_nhdsSet.2 hN ha
  have hVN : V ≤ N := fun x hx => interior_subset hx
  let e := stageInduced k (coeIncl V)
  let i := stageInduced k (subsetIncl hAV)
  let ρ := stageInduced k (r.comp (subsetIncl hVN))
  have he : IsOpenEmbedding e := isOpenEmbedding_stageInduced k V isOpen_interior
  have hρ (z) : ρ (i z) = z := Quotient.inductionOn z fun p =>
    congrArg (Quotient.mk _) (Prod.ext rfl (hr p.2 _))
  have h₁ : HasSmallRetractions (range i) :=
    hasSmallRetractions_of_retraction isOpen_univ (subset_univ _) (r := i ∘ ρ)
      (i.continuous.comp ρ.continuous).continuousOn (fun z _ => mem_range_self _) (by
        rintro _ ⟨z, rfl⟩
        exact congrArg i (hρ z))
  have h₂ : e '' range i = range (stageInduced k (coeIncl A)) := by
    rw [← range_comp, ← ContinuousMap.coe_comp]
    exact congrArg (fun f : C(_, _) => range f) (stageInduced_comp _ _ _)
  exact h₂ ▸ h₁.image he

end TopComb.AlexanderSpanier

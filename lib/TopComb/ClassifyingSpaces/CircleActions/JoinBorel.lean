module

public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.Cohomology.BorelCofibration
public import TopComb.TransformationGroups.UniversalTwistedBorel

/-!
# Localization in Borel cohomology formed with Milnor's join

For a topological group `G` and a `G`-space `X` we consider the Borel construction
`X_G = (EG × X)/G` with Milnor's countable join `EG`, and singular cohomology with coefficients in a
commutative ring `K`. This is the setting for compact Lie groups in T. tom Dieck, *Transformation
Groups*, de Gruyter 1987, Section III.3.

* `TopComb.JoinBorel.Space`, `TopComb.JoinBorel.proj`, `TopComb.JoinBorel.induced`: the Borel
  construction, its projection to `BG` and the maps induced by equivariant maps;
* `TopComb.JoinBorel.IsTaut`: tautness of an invariant subset, III.(3.5);
* `TopComb.JoinBorel.isTaut_of_cofibration`: equivariant cofibrations are taut;
* `TopComb.JoinBorel.localization_of_eq_zero`: if a class `s ∈ H^*(BG)` vanishes on the Borel
  construction of `X ∖ A`, `A` closed and taut, then `s` annihilates the kernel and the cokernel of
  `H^*(X_G) → H^*(A_G)`, III.(3.6);
* `TopComb.JoinBorel.cupProd_eq_zero_of_cover`: products of classes that vanish on the members of a
  finite open cover, III.(3.3).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti DirectSum

namespace TopComb.JoinBorel

section Maps

variable (G : Type) [Group G] [TopologicalSpace G] (X : Type) [TopologicalSpace X] [MulAction G X]

/-- **The Borel construction** `X_G = (EG × X)/G` with Milnor's countable join `EG`. -/
abbrev Space : Type := orbitRel.Quotient G (MilnorJoin G × X)

/-- The projection `X_G → BG`. -/
def proj : C(Space G X, MilnorJoin.Base G) :=
  MilnorJoin.onOrbits (ContinuousMap.fst : C(MilnorJoin G × X, _)) fun (_ : G) _ ↦ rfl

variable {G X} {Y Z : Type} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z]
  [MulAction G Z]

/-- The map `X_G → Y_G` of an equivariant map `X → Y`. -/
def induced (f : EquivariantMap G X Y) : C(Space G X, Space G Y) :=
  MilnorJoin.onOrbits ((ContinuousMap.id (MilnorJoin G)).prodMap f.toContinuousMap)
    fun g z ↦ Prod.ext rfl (f.map_smul' g z.2)

/-- The induced map on the class of a point. -/
@[simp] theorem induced_mk (f : EquivariantMap G X Y) (z : MilnorJoin G × X) :
    induced f (Quotient.mk _ z) = Quotient.mk _ (z.1, f z.2) := rfl

/-- The induced maps lie over `BG`. -/
theorem proj_comp_induced (f : EquivariantMap G X Y) : (proj G Y).comp (induced f) = proj G X :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- The Borel construction is functorial. -/
theorem induced_comp (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    induced (g.comp f) = (induced g).comp (induced f) :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- The Borel construction of the identity. -/
theorem induced_id : induced (EquivariantMap.id G X) = ContinuousMap.id _ :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- Equivariantly homotopic maps induce homotopic maps of Borel constructions. -/
theorem induced_homotopic [IsTopologicalGroup G] [ContinuousConstSMul G X]
    {f g : EquivariantMap G X Y} (h : EquivariantHomotopic f g) :
    (induced f).Homotopic (induced g) := by
  obtain ⟨H⟩ := h
  let F := (ContinuousMap.Homotopy.refl (ContinuousMap.id (MilnorJoin G))).prodMap H.toHomotopy
  have he (t : unitInterval) (a : G) (z : MilnorJoin G × X) :
      F (t, a • z) = a • F (t, z) := Prod.ext rfl (H.prop' t a z.2)
  exact MilnorJoin.homotopy_onOrbits (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨⟨F, he⟩⟩

variable (K : Type) [CommRing K]

/-- The pullback `H^n(Y_G) → H^n(X_G)` of an equivariant map. -/
abbrev pull (f : EquivariantMap G X Y) (n : ℕ) :
    CohomologyGroup K (TopCat.of (Space G Y)) n →ₗ[K] CohomologyGroup K (TopCat.of (Space G X)) n :=
  cohomologyMap (TopCat.ofHom (induced f)) n

/-- The pullback `H^n(BG) → H^n(X_G)`. -/
abbrev basePull (X : Type) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    CohomologyGroup K (TopCat.of (MilnorJoin.Base G)) n →ₗ[K]
      CohomologyGroup K (TopCat.of (Space G X)) n :=
  cohomologyMap (TopCat.ofHom (proj G X)) n

variable {K}

/-- Pullbacks are functorial. -/
theorem pull_comp (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y) {n : ℕ}
    (z : CohomologyGroup K (TopCat.of (Space G Z)) n) :
    pull K (g.comp f) n z = pull K f n (pull K g n z) := by
  rw [pull, induced_comp]
  exact cohomologyMap_comp (TopCat.ofHom (induced f)) (TopCat.ofHom (induced g)) n z

/-- The pullback along the identity. -/
theorem pull_id {n : ℕ} (z : CohomologyGroup K (TopCat.of (Space G X)) n) :
    pull K (EquivariantMap.id G X) n z = z := by
  rw [pull, induced_id]
  exact cohomologyMap_id n z

/-- Pullbacks are compatible with the classes from `BG`. -/
theorem pull_basePull (f : EquivariantMap G X Y) {n : ℕ}
    (z : CohomologyGroup K (TopCat.of (MilnorJoin.Base G)) n) :
    pull K f n (basePull K Y n z) = basePull K X n z := by
  rw [basePull, basePull, ← proj_comp_induced f]
  exact (cohomologyMap_comp (TopCat.ofHom (induced f)) (TopCat.ofHom (proj G Y)) n z).symm

/-- Equivariantly homotopic maps have the same pullback. -/
theorem pull_eq_of_homotopic [IsTopologicalGroup G] [ContinuousConstSMul G X]
    {f g : EquivariantMap G X Y} (h : EquivariantHomotopic f g) (n : ℕ) :
    pull K f n = pull K g n := by
  obtain ⟨H⟩ := induced_homotopic h
  exact congrArg ModuleCat.Hom.hom (TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom (induced f)) (g := TopCat.ofHom (induced g)) H (ModuleCat.of K K) K
      (ModuleCat.of K K) n)

end Maps

section Subsets

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The inclusion `A_G → X_G` of an invariant subset. -/
abbrev incl (A : SubMulAction G X) : C(Space G A, Space G X) :=
  induced (Volovikov.subMulActionIncl A)

/-- A point of `X_G` lies in `A_G` if and only if its second coordinate lies in `A`. -/
theorem mk_mem_range_incl (A : SubMulAction G X) (z : MilnorJoin G × X) :
    Quotient.mk _ z ∈ range (incl A) ↔ z.2 ∈ A := by
  constructor
  · rintro ⟨y, hy⟩
    induction y using Quotient.inductionOn with | _ y
    obtain ⟨g, hg⟩ := Quotient.exact hy
    have hg' : g • z.2 = y.2.val := congrArg Prod.snd hg
    have := A.smul_mem g⁻¹ y.2.property
    rwa [← hg', inv_smul_smul] at this
  · exact fun hz ↦ ⟨Quotient.mk _ (z.1, ⟨z.2, hz⟩), rfl⟩

/-- The inclusion `A_G → X_G` is injective. -/
theorem injective_incl (A : SubMulAction G X) : Function.Injective (incl A) := by
  intro x y h
  induction x using Quotient.inductionOn with | _ x
  induction y using Quotient.inductionOn with | _ y
  obtain ⟨g, hg⟩ := Quotient.exact h
  have h₁ : g • y.1 = x.1 := congrArg Prod.fst hg
  have h₂ : g • y.2.val = x.2.val := congrArg Prod.snd hg
  exact Quotient.sound ⟨g, Prod.ext h₁ (Subtype.ext h₂)⟩

/-- The Borel construction of an open invariant subset is an open subspace. -/
theorem isOpenEmbedding_incl [IsTopologicalGroup G] [ContinuousConstSMul G X]
    (A : SubMulAction G X) (hA : IsOpen (A : Set X)) : IsOpenEmbedding (incl A) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G × X))) :=
    isOpenQuotientMap_quotientMk
  have ho : IsOpenMap fun z : MilnorJoin G × A ↦
      Quotient.mk (orbitRel G (MilnorJoin G × X)) (z.1, z.2.val) :=
    hq.isOpenMap.comp (IsOpenMap.id.prodMap hA.isOpenMap_subtype_val)
  exact .of_continuous_injective_isOpenMap (incl A).continuous (injective_incl A)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel G (MilnorJoin G × A)))
      continuous_quotient_mk' Quotient.mk_surjective ho)

variable (K : Type) [CommRing K]

/-- **Tautness** (T. tom Dieck, *Transformation Groups*, III.(3.5), in the absolute form): the map
`colim_V H^*(V_G; K) → H^*(A_G; K)` over the open invariant neighbourhoods `V` of `A` is bijective.
Elementwise: every class of `A_G` extends to some `V_G`, and a class of `V_G` that vanishes on
`A_G` vanishes on `V'_G` for some smaller `V'`. -/
def IsTaut (A : SubMulAction G X) : Prop :=
  (∀ n (y : CohomologyGroup K (TopCat.of (Space G A)) n),
    ∃ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) ∧
      ∃ x, pull K (subMulActionInclOfLE hAV) n x = y) ∧
  ∀ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) →
    ∀ n (x : CohomologyGroup K (TopCat.of (Space G V)) n),
      pull K (subMulActionInclOfLE hAV) n x = 0 →
      ∃ (V' : SubMulAction G X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
        pull K (subMulActionInclOfLE hV'V) n x = 0

/-- **Equivariant cofibrations are taut** (T. tom Dieck, *Transformation Groups*, III.(3.8)). -/
theorem isTaut_of_cofibration [IsTopologicalGroup G] [ContinuousSMul G X] (A : SubMulAction G X)
    (h : IsGCofibration G (A : Set X)) : IsTaut K A := by
  constructor
  · intro n y
    obtain ⟨V, ha, ho, r, hr⟩ := exists_open_retraction A h
    have e : r.comp (subMulActionInclOfLE ha) = EquivariantMap.id G A := by
      ext x
      exact hr _ x.property
    exact ⟨V, ha, ho, pull K r n y, by rw [← pull_comp, e, pull_id]⟩
  · intro V ha hv n x hx
    obtain ⟨U, hU, hu, ho, r, _, hr⟩ := exists_open_homotopy_retraction A h V ha hv
    exact ⟨U, hU, hu, ho, by rw [pull_eq_of_homotopic hr, pull_comp, hx, map_zero]⟩

variable {K} {A : SubMulAction G X}

/-- Restriction to `V` and then to `A ⊆ V` is restriction to `A`. -/
theorem pull_incl_inclOfLE {V : SubMulAction G X} (h : A ≤ V) {n : ℕ}
    (x : CohomologyGroup K (TopCat.of (Space G X)) n) :
    pull K (subMulActionInclOfLE h) n (pull K (Volovikov.subMulActionIncl V) n x) =
      pull K (Volovikov.subMulActionIncl A) n x :=
  (pull_comp _ _ x).symm

/-- Localization for a class of the Borel construction of `X` that vanishes on that of `X ∖ A`. -/
theorem localization_of_pull_eq_zero [IsTopologicalGroup G] [ContinuousConstSMul G X]
    (hA : IsClosed (A : Set X)) (htaut : IsTaut K A) {d : ℕ}
    (b : CohomologyGroup K (TopCat.of (Space G X)) d)
    (hb : pull K (Volovikov.subMulActionIncl (subMulActionCompl A)) d b = 0) (n : ℕ) :
    (∀ x : CohomologyGroup K (TopCat.of (Space G X)) n,
      pull K (Volovikov.subMulActionIncl A) n x = 0 → cohomologyCup rfl b x = 0) ∧
    ∀ y : CohomologyGroup K (TopCat.of (Space G A)) n, ∃ x,
      pull K (Volovikov.subMulActionIncl A) (d + n) x =
        cohomologyCup rfl (pull K (Volovikov.subMulActionIncl A) d b) y := by
  let W : Set (Space G X) := range (incl (subMulActionCompl A))
  have hWo : IsOpen W := (isOpenEmbedding_incl _ hA.isOpen_compl).isOpen_range
  have hc : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal W)) d b = 0 :=
    singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
      (isOpenEmbedding_incl _ hA.isOpen_compl) _ hb
  have hcov (V : SubMulAction G X) (hAV : A ≤ V) : range (incl V) ∪ W = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    induction z using Quotient.inductionOn with | _ z
    by_cases hz : z.2 ∈ A
    · exact Or.inl ((mk_mem_range_incl V z).2 (hAV hz))
    · exact Or.inr ((mk_mem_range_incl (subMulActionCompl A) z).2 hz)
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · let T : SubMulAction G X := ⊤
    have hT : A ≤ T := le_top
    have h₀ : pull K (subMulActionInclOfLE hT) n (pull K (Volovikov.subMulActionIncl T) n x) = 0 :=
      (pull_incl_inclOfLE hT x).trans hx
    obtain ⟨V, hAV, hV, hVo, h⟩ := htaut.2 T hT isOpen_univ n _ h₀
    rw [pull_incl_inclOfLE] at h
    exact singularCup_eq_zero_of_union (ModuleCat.of K K) hWo
      (isOpenEmbedding_incl V hVo).isOpen_range
      ((union_comm _ _).trans (hcov V hAV)) rfl _ x hc
      (singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
        (isOpenEmbedding_incl V hVo) x h)
  · obtain ⟨V, hAV, hVo, z, rfl⟩ := htaut.1 n y
    obtain ⟨x, hx⟩ := exists_singularCohomologyMap_eq_singularCup (ModuleCat.of K K)
      (isOpenEmbedding_incl V hVo) hWo (hcov V hAV) rfl b hc z
    refine ⟨x, ?_⟩
    have hx' : pull K (Volovikov.subMulActionIncl V) (d + n) x = cohomologyCup rfl
        (pull K (Volovikov.subMulActionIncl V) d b) z := hx
    rw [← pull_incl_inclOfLE hAV, hx', cohomologyMap_cup, pull_incl_inclOfLE]

/-- **Localization with a vanishing class** (T. tom Dieck, *Transformation Groups*, III.(3.6)). If
`A` is closed and taut and `s ∈ H^d(BG; K)` is zero on the Borel construction of `X ∖ A`, then `s`
annihilates the kernel and the cokernel of `H^*(X_G) → H^*(A_G)`, degree by degree. -/
theorem localization_of_eq_zero [IsTopologicalGroup G] [ContinuousConstSMul G X]
    (hA : IsClosed (A : Set X)) (htaut : IsTaut K A) {d : ℕ}
    {s : CohomologyGroup K (TopCat.of (MilnorJoin.Base G)) d}
    (hs : basePull K (subMulActionCompl A) d s = 0) (n : ℕ) :
    (∀ x : CohomologyGroup K (TopCat.of (Space G X)) n,
      pull K (Volovikov.subMulActionIncl A) n x = 0 →
        cohomologyCup rfl (basePull K X d s) x = 0) ∧
    ∀ y : CohomologyGroup K (TopCat.of (Space G A)) n, ∃ x,
      pull K (Volovikov.subMulActionIncl A) (d + n) x =
        cohomologyCup rfl (basePull K A d s) y := by
  have h := localization_of_pull_eq_zero hA htaut _ ((pull_basePull _ s).trans hs) n
  rwa [pull_basePull] at h

/-- **Vanishing for finite covers** (T. tom Dieck, *Transformation Groups*, III.(3.3)): if `X` is
covered by finitely many open invariant sets `U j` and the class `s j ∈ H^d(BG; K)` vanishes on
`(U j)_G`, then the product of the classes `s j` vanishes on `X_G`. -/
theorem cupProd_eq_zero_of_cover [IsTopologicalGroup G] [ContinuousConstSMul G X] {d r : ℕ}
    (U : Fin r → SubMulAction G X) (hU : ∀ j, IsOpen (U j : Set X)) (hcov : ∀ x : X, ∃ j, x ∈ U j)
    (s : Fin r → CohomologyGroup K (TopCat.of (MilnorJoin.Base G)) d)
    (hs : ∀ j, basePull K (U j) d (s j) = 0) :
    basePull K X (d * r) (Volovikov.cupProd (TopCat.of (MilnorJoin.Base G)) d r s) = 0 := by
  refine (Volovikov.singularCohomologyMap_cupProd (TopCat.ofHom (proj G X)) d r s).trans ?_
  refine Volovikov.cupProd_eq_zero_of_iUnion_eq_univ _ (fun j ↦ range (incl (U j)))
    (fun j ↦ (isOpenEmbedding_incl _ (hU j)).isOpen_range) (eq_univ_of_forall fun z ↦ ?_)
    fun j ↦ ?_
  · induction z using Quotient.inductionOn with | _ z
    obtain ⟨j, hj⟩ := hcov z.2
    exact mem_iUnion.2 ⟨j, (mk_mem_range_incl _ z).2 hj⟩
  · exact singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
      (isOpenEmbedding_incl _ (hU j)) _ ((pull_basePull _ (s j)).trans (hs j))

end Subsets

end TopComb.JoinBorel

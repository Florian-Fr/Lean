module

public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TopComb.ClassifyingSpaces.Circle.RootsCohomology
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitChains
public import TopComb.Mackey.OrdinaryTheory.CellPairs

/-!
# The comparison for the orbits of the cells

Let `E` be a `Γ`-space and `K` a field. If the orbit spaces `E/H_j` have the homology of a point
with coefficients in `K`, then so has each component of `(E × ∐_j Γ/H_j)/Γ`, and the projection to
the discrete space of labels `∐_j (Γ/H_j)/Γ` is an isomorphism in homology. For the universal
space `E = ES¹` and a finite subgroup `H` of `S¹` the condition is satisfied if the order of `H`
is invertible in `K`.

* `TopComb.OrbitDimension.HasPointHomology`: a space with the homology of a point;
* `TopComb.OrbitDimension.isIso_homology_sigma`: disjoint unions of such spaces;
* `TopComb.OrbitDimension.quasiIso_timesProj_labels`: the comparison for the labels of the cells;
* `TopComb.OrbitDimension.hasPointHomology_roots`: the spaces `ES¹/μ_m`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction TopPair Topology Set

namespace TopComb.OrbitDimension

open GSpacePair CellPairs

variable (K : Type)

/-! ### Spaces with the homology of a point -/

section Point

variable [CommRing K]

/-- The homology `H_n(X; K)` as a functor. -/
abbrev homologyOver (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} K :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} K) n).obj (ModuleCat.of K K)

/-- The map to the space with one point. -/
abbrev toPoint (X : Type) [TopologicalSpace X] : TopCat.of X ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

/-- **A space with the homology of a point**: the map to the point is an isomorphism in homology
with coefficients in `K`. -/
def HasPointHomology (X : Type) [TopologicalSpace X] : Prop :=
  ∀ n, IsIso ((homologyOver K n).map (toPoint X))

variable {K}

/-- The condition is invariant under homeomorphisms. -/
theorem HasPointHomology.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : HasPointHomology K X) (e : X ≃ₜ Y) : HasPointHomology K Y := fun n ↦ by
  have h₁ : toPoint Y = (TopCat.isoOfHomeo e).inv ≫ toPoint X := rfl
  have := h n
  rw [h₁, Functor.map_comp]
  infer_instance

/-- **Additivity**: for a family of spaces `X_j` with the homology of a point, the projection
`∐_j X_j → J` to the discrete space of the indices is an isomorphism in homology. -/
theorem isIso_homology_sigma {J : Type} (X : J → TopCat.{0})
    (h : ∀ j, HasPointHomology K (X j)) (n : ℕ) :
    IsIso ((homologyOver K n).map (TopCat.ofHom (X := Σ j, X j) (Y := Σ _ : J, PUnit.{1})
      ⟨Sigma.map id fun _ _ ↦ PUnit.unit, by fun_prop⟩)) := by
  let Y : J → TopCat.{0} := fun _ ↦ TopCat.of PUnit
  let F := homologyOver K n
  let c : Cofan fun j ↦ F.obj (X j) := Cofan.mk _ fun j ↦ F.map (TopCat.sigmaι X j)
  let d : Cofan fun j ↦ F.obj (Y j) := Cofan.mk _ fun j ↦ F.map (TopCat.sigmaι Y j)
  have hc : IsColimit c :=
    TauCeti.isColimitCofanSingularHomology X (ModuleCat.{0} K) (ModuleCat.of K K) n
  have hd : IsColimit d :=
    TauCeti.isColimitCofanSingularHomology Y (ModuleCat.{0} K) (ModuleCat.of K K) n
  let e (j : J) : F.obj (X j) ≅ F.obj (Y j) :=
    have := h j n
    asIso (F.map (toPoint (X j)))
  let α : Discrete.functor (fun j ↦ F.obj (X j)) ≅ Discrete.functor fun j ↦ F.obj (Y j) :=
    Discrete.natIso fun j ↦ e j.as
  let φ := hc.coconePointsIsoOfNatIso hd α
  have hφ : F.map (TopCat.ofHom (X := Σ j, X j) (Y := Σ _ : J, PUnit.{1})
      ⟨Sigma.map id fun _ _ ↦ PUnit.unit, by fun_prop⟩) = φ.hom := by
    refine hc.hom_ext fun j ↦ ?_
    refine Eq.trans ?_ (hc.comp_coconePointsIsoOfNatIso_hom hd α j).symm
    exact (F.map_comp _ _).symm.trans (F.map_comp (toPoint (X j.as)) (TopCat.sigmaι Y j.as))
  exact hφ ▸ inferInstance

end Point

/-! ### Detection by cohomology -/

section Cohomology

variable {K} [Field K]

/-- A map that is an isomorphism in cohomology with coefficients in a field is one in homology. -/
theorem isIso_homology_of_bijective {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (h : Function.Bijective (cohomologyMap (K := K) f n)) : IsIso ((homologyOver K n).map f) := by
  have := Module.injective_of_isSemisimpleRing K K
  have : Injective (ModuleCat.of K K) := Module.injective_object_of_injective_module K K
  let φ := (homologyOver K n).map f
  let a := X.singularKroneckerEquiv (R := ModuleCat.of K K) (M := ModuleCat.of K K) K n
  let b := Y.singularKroneckerEquiv (R := ModuleCat.of K K) (M := ModuleCat.of K K) K n
  have h₁ (x) : a (cohomologyMap f n x) = φ ≫ b x := by
    rw [TopCat.singularKroneckerEquiv_apply, TopCat.singularKroneckerEquiv_apply]
    exact TopCat.singularKronecker_naturality f K n x
  have h₂ : Function.Bijective fun g : (homologyOver K n).obj Y ⟶ ModuleCat.of K K ↦ φ ≫ g := by
    refine (Function.Bijective.of_comp_iff _ b.bijective).1 ?_
    convert a.bijective.comp h using 1
    exact funext fun x ↦ (h₁ x).symm
  refine (ConcreteCategory.isIso_iff_bijective φ).2 ?_
  refine (LinearMap.dualMap_bijective_iff (f := φ.hom)).1 ⟨fun u v huv ↦ ?_, fun u ↦ ?_⟩
  · exact congrArg ModuleCat.Hom.hom (h₂.1 (a₁ := ModuleCat.ofHom u) (a₂ := ModuleCat.ofHom v)
      (ModuleCat.hom_ext huv))
  · obtain ⟨v, hv⟩ := h₂.2 (ModuleCat.ofHom u)
    exact ⟨v.hom, congrArg ModuleCat.Hom.hom hv⟩

/-- **The spaces** `ES¹/μ_m` have the homology of a point with coefficients in a field `K` in which
`m` is invertible. -/
theorem hasPointHomology_roots {m : ℕ} (hm : (m : K) ≠ 0) : HasPointHomology K (RootsOrbit m) := by
  have hm₀ : m ≠ 0 := by
    rintro rfl
    exact hm Nat.cast_zero
  intro n
  refine isIso_homology_of_bijective _ n ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (Function.Bijective.of_comp_iff _
      (bijective_cohomologyUnit K (TopCat.of PUnit.{1}))).1 ?_
    convert bijective_cohomologyUnit K (TopCat.of (RootsOrbit m)) using 1
    refine funext fun a ↦ ?_
    have h : cohomologyRingMap (toPoint (RootsOrbit m)) (algebraMap K (CohomologyRing K _) a) =
        algebraMap K _ a := AlgHom.commutes _ a
    exact DirectSum.of_injective _ ((cohomologyRingMap_of _ _ _).symm.trans h)
  · have h₁ : Subsingleton (CohomologyGroup K (TopCat.of PUnit.{1}) n) :=
      ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ hn.ne')
    have h₂ : Subsingleton (CohomologyGroup K (TopCat.of (RootsOrbit m)) n) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
      · rw [← two_mul]
        refine subsingleton_of_forall_eq 0 fun x ↦ ?_
        obtain ⟨a, rfl⟩ := surjective_smul_rootsChernPow K hm₀ k x
        exact (smul_rootsChernPow_eq_zero_iff K hm₀ (by omega) a).2
          (IsUnit.dvd (isUnit_iff_ne_zero.2 hm))
      · exact subsingleton_cohomology_roots_of_odd K hm₀
          (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hm) ho
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end Cohomology

/-! ### The labels of the cells -/

section Labels

variable {Γ X : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [TopologicalSpace X] [MulAction Γ X] {A B : Set X} {n : ℕ}

/-- **The orbits of the labels**: `∐_j E/H_j ≅ (E × ∐_j Γ/H_j)/Γ`, `[e]_j ↦ [e, H_j]`. -/
theorem exists_sigmaOrbitsHomeomorph (E : Type) [TopologicalSpace E] [MulAction Γ E]
    [ContinuousSMul Γ E] (c : GCellAttachment.{0, 0, 0} Γ A B n) :
    ∃ Φ : (Σ j : c.ι, orbitRel.Quotient (c.isotropy j) E) ≃ₜ
        orbitRel.Quotient Γ ((timesSpace E).obj (labelsPair c (MonoidHom.id Γ))).carrier,
      ∀ j e, Φ ⟨j, Quotient.mk _ e⟩ =
        Quotient.mk _ (e, ⟨⟨j, ((1 : Γ) : Γ ⧸ c.isotropy j)⟩, trivial⟩) := by
  let P := (timesSpace E).obj (labelsPair c (MonoidHom.id Γ))
  let q : P.carrier → orbitRel.Quotient Γ P.carrier := Quotient.mk _
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_orbit Γ P.carrier
  let v (j : c.ι) : Γ → (univ : Set (Labels c)) := fun a ↦ ⟨⟨j, (a : Γ ⧸ c.isotropy j)⟩, trivial⟩
  have hv (j : c.ι) : IsOpenMap (v j) :=
    (Homeomorph.Set.univ (Labels c)).symm.isOpenMap.comp
      ((isOpenMap_sigmaMk (σ := fun j ↦ Γ ⧸ c.isotropy j)).comp QuotientGroup.isOpenMap_coe)
  have hv' (j : c.ι) : Continuous (v j) :=
    ((continuous_sigmaMk (σ := fun j ↦ Γ ⧸ c.isotropy j)).comp
      QuotientGroup.continuous_mk).subtype_mk _
  let u (j : c.ι) : E × Γ → P.carrier := Prod.map id (v j)
  have hu (j : c.ι) : IsOpenMap (u j) := IsOpenMap.id.prodMap (hv j)
  have hu' (j : c.ι) : Continuous (u j) := continuous_id.prodMap (hv' j)
  have hs (g : Γ) (j : c.ι) (z : E × Γ) : q (u j (g • z.1, g * z.2)) = q (u j z) :=
    Quotient.sound ⟨g, rfl⟩
  let f' (j : c.ι) : orbitRel.Quotient (c.isotropy j) E → orbitRel.Quotient Γ P.carrier :=
    Quotient.lift (fun e ↦ q (u j (e, 1))) (by
      rintro _ e ⟨h, rfl⟩
      refine (hs h.1⁻¹ j (h.1 • e, 1)).symm.trans (congrArg q ?_)
      refine Prod.ext (inv_smul_smul h.1 e) (Subtype.ext (Sigma.ext rfl (heq_of_eq ?_)))
      exact QuotientGroup.eq.2 (by simp))
  let f : (Σ j : c.ι, orbitRel.Quotient (c.isotropy j) E) → orbitRel.Quotient Γ P.carrier :=
    fun z ↦ f' z.1 z.2
  have hc : Continuous f := continuous_sigma fun j ↦ by
    have h₁ : Continuous fun e : E ↦ q (u j (e, 1)) :=
      hq.continuous.comp ((hu' j).comp (continuous_id.prodMk continuous_const))
    have h₂ : Continuous (f' j) := h₁.quotient_lift _
    exact h₂
  have hsurj : Function.Surjective f := by
    rintro ⟨e, ⟨⟨j, r⟩, _⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
    refine ⟨⟨j, Quotient.mk _ (g⁻¹ • e)⟩, ?_⟩
    refine (hs g j (g⁻¹ • e, 1)).symm.trans (congrArg q ?_)
    exact congrArg (u j) (a₂ := (e, g)) (Prod.ext (smul_inv_smul g e) (mul_one g))
  have hinj : Function.Injective f := by
    rintro ⟨j, ⟨e⟩⟩ ⟨j', ⟨e'⟩⟩ h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h₁ : g • e' = e := congrArg Prod.fst hg
    have h₂ : (⟨j', ((g * 1 : Γ) : Γ ⧸ c.isotropy j')⟩ : Labels c) =
        ⟨j, ((1 : Γ) : Γ ⧸ c.isotropy j)⟩ :=
      congrArg (fun z : P.carrier ↦ (z.2.1 : Labels c)) hg
    obtain ⟨rfl, h₃⟩ := Sigma.mk.inj h₂
    have h₄ : g ∈ c.isotropy j' := by
      have := QuotientGroup.eq.1 (eq_of_heq h₃)
      simpa using this
    exact congrArg (Sigma.mk j') (Quotient.sound ⟨⟨g, h₄⟩, h₁⟩)
  have ho : IsOpenMap f := isOpenMap_sigma.2 fun j U hU ↦ by
    let W : Set (E × Γ) :=
      {z | (Quotient.mk _ (z.2⁻¹ • z.1) : orbitRel.Quotient (c.isotropy j) E) ∈ U}
    have hW : IsOpen W := hU.preimage (continuous_quot_mk.comp
      (continuous_snd.inv.smul continuous_fst))
    convert hq.isOpenMap _ (hu j W hW) using 1
    ext x
    constructor
    · rintro ⟨⟨e⟩, he, rfl⟩
      refine ⟨u j (e, 1), ⟨(e, 1), ?_, rfl⟩, rfl⟩
      change Quotient.mk _ ((1 : Γ)⁻¹ • e) ∈ U
      rw [inv_one, one_smul]
      exact he
    · rintro ⟨_, ⟨⟨e, g⟩, he, rfl⟩, rfl⟩
      refine ⟨Quotient.mk _ (g⁻¹ • e), he, ?_⟩
      refine (hs g j (g⁻¹ • e, 1)).symm.trans (congrArg q ?_)
      exact congrArg (u j) (a₂ := (e, g)) (Prod.ext (smul_inv_smul g e) (mul_one g))
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hc ho, fun _ _ ↦ rfl⟩

/-- The orbit space of the labels is the discrete space of the cells. -/
theorem exists_labelsHomeomorph (c : GCellAttachment.{0, 0, 0} Γ A B n) :
    ∃ Ψ : (Σ _ : c.ι, PUnit.{1}) ≃ₜ
        orbitRel.Quotient Γ (labelsPair c (MonoidHom.id Γ)).carrier,
      ∀ j, Ψ ⟨j, PUnit.unit⟩ = Quotient.mk _ ⟨⟨j, ((1 : Γ) : Γ ⧸ c.isotropy j)⟩, trivial⟩ := by
  let P := labelsPair c (MonoidHom.id Γ)
  let q : P.carrier → orbitRel.Quotient Γ P.carrier := Quotient.mk _
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_orbit Γ P.carrier
  have hs (j : c.ι) (g : Γ) : q ⟨⟨j, (g : Γ ⧸ c.isotropy j)⟩, trivial⟩ =
      q ⟨⟨j, ((1 : Γ) : Γ ⧸ c.isotropy j)⟩, trivial⟩ :=
    Quotient.sound ⟨g, Subtype.ext (Sigma.ext rfl (heq_of_eq (congrArg _ (mul_one g))))⟩
  let f : (Σ _ : c.ι, PUnit.{1}) → orbitRel.Quotient Γ P.carrier :=
    fun z ↦ q ⟨⟨z.1, ((1 : Γ) : Γ ⧸ c.isotropy z.1)⟩, trivial⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨⟨j, r⟩, _⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
    exact ⟨⟨j, PUnit.unit⟩, (hs j g).symm⟩
  have hinj : Function.Injective f := by
    rintro ⟨j, ⟨⟩⟩ ⟨j', ⟨⟩⟩ h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h₂ : (⟨j', ((g * 1 : Γ) : Γ ⧸ c.isotropy j')⟩ : Labels c) =
        ⟨j, ((1 : Γ) : Γ ⧸ c.isotropy j)⟩ := congrArg (fun z : P.carrier ↦ (z.1 : Labels c)) hg
    obtain ⟨rfl, -⟩ := Sigma.mk.inj h₂
    rfl
  have hd : DiscreteTopology (orbitRel.Quotient Γ P.carrier) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
    obtain ⟨⟨j, ⟨⟩⟩, rfl⟩ := hsurj x
    let U : Set (Labels c) := range (Sigma.mk j)
    have hU : IsOpen U := isOpen_range_sigmaMk (σ := fun j ↦ Γ ⧸ c.isotropy j)
    convert hq.isOpenMap _ (hU.preimage (continuous_subtype_val (p := (· ∈ univ)))) using 1
    ext y
    constructor
    · rintro rfl
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨⟨_, _⟩, ⟨r, rfl⟩, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
      exact hs j g
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    continuous_of_discreteTopology fun _ _ ↦ isOpen_discrete _, fun _ ↦ rfl⟩

variable {K} [CommRing K]

/-- For pairs `(X, ∅)` an isomorphism in the homology of the orbit spaces is a
quasi-isomorphism. -/
theorem quasiIso_orbitChains_of_empty {G : Type} [Group G] {P Q : GSpacePair G} (f : P ⟶ Q)
    (hP : P.sub = ∅) (hQ : Q.sub = ∅)
    (h : ∀ n, IsIso ((homologyOver K n).map (GSpacePair.orbitSpaceMap f))) :
    QuasiIso ((orbitChains K G).map f) := by
  have hP' : IsEmpty (TopPair.snd (X := (orbitPair G).obj P)) :=
    ⟨fun x ↦ (Quotient.exists_rep x).elim fun y _ ↦ hP.subset y.2⟩
  have hQ' : IsEmpty (TopPair.snd (X := (orbitPair G).obj Q)) :=
    ⟨fun x ↦ (Quotient.exists_rep x).elim fun y _ ↦ hQ.subset y.2⟩
  let R := ModuleCat.of K K
  have key {P' Q' : TopPair.{0}} (g : P' ⟶ Q') [IsEmpty P'.snd] [IsEmpty Q'.snd]
      (hg : ∀ n, IsIso ((homologyOver K n).map (TopPair.Hom.fst g))) :
      QuasiIso (singularChainComplexMap g R) := by
    let φ := SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst g)) R
    have h₁ : φ ≫ Q'.singularChainComplexπ R =
        P'.singularChainComplexπ R ≫ singularChainComplexMap g R :=
      singularChainComplexπ_pair_naturality g R
    have h₂ : QuasiIso φ := (quasiIso_iff φ).2 fun n ↦
      (quasiIsoAt_iff_isIso_homologyMap φ n).2 (hg n)
    have hQ : IsIso (Q'.singularChainComplexπ R) := inferInstance
    have hQ' : QuasiIso (Q'.singularChainComplexπ R) := quasiIso_of_isIso _
    have hP : IsIso (P'.singularChainComplexπ R) := inferInstance
    have hP' : QuasiIso (P'.singularChainComplexπ R) := quasiIso_of_isIso _
    have h₃ : QuasiIso (P'.singularChainComplexπ R ≫ singularChainComplexMap g R) := by
      rw [← h₁]
      exact quasiIso_comp (hφ := h₂) (hφ' := hQ') φ (Q'.singularChainComplexπ R)
    exact quasiIso_of_comp_left (P'.singularChainComplexπ R) _
  exact key ((orbitPair G).map f) h

/-- **The comparison for the labels of the cells**: if the spaces `E/H_j` have the homology of a
point, then `(E × ∐_j Γ/H_j)/Γ → ∐_j (Γ/H_j)/Γ` is an isomorphism in homology. -/
theorem quasiIso_timesProj_labels (E : Type) [TopologicalSpace E] [MulAction Γ E]
    [ContinuousSMul Γ E] (c : GCellAttachment.{0, 0, 0} Γ A B n)
    (h : ∀ j, HasPointHomology K (orbitRel.Quotient (c.isotropy j) E)) :
    QuasiIso ((orbitChains K Γ).map ((timesProj E).app (labelsPair c (MonoidHom.id Γ)))) := by
  refine quasiIso_orbitChains_of_empty _ rfl rfl fun m ↦ ?_
  obtain ⟨Φ, hΦ⟩ := exists_sigmaOrbitsHomeomorph E c
  obtain ⟨Ψ, hΨ⟩ := exists_labelsHomeomorph c
  let σ := TopCat.ofHom (X := Σ j : c.ι, orbitRel.Quotient (c.isotropy j) E)
    (Y := Σ _ : c.ι, PUnit.{1}) ⟨Sigma.map id fun _ _ ↦ PUnit.unit, by fun_prop⟩
  have h₁ : GSpacePair.orbitSpaceMap ((timesProj E).app (labelsPair c (MonoidHom.id Γ))) =
      (TopCat.isoOfHomeo Φ).inv ≫ σ ≫ (TopCat.isoOfHomeo Ψ).hom := by
    refine (Iso.eq_inv_comp _).2 (TopCat.ext ?_)
    rintro ⟨j, ⟨e⟩⟩
    refine (congrArg _ (hΦ j e)).trans ?_
    exact (hΨ j).symm
  have h₂ : IsIso ((homologyOver K m).map σ) :=
    isIso_homology_sigma (fun j ↦ TopCat.of (orbitRel.Quotient (c.isotropy j) E)) h m
  rw [h₁, Functor.map_comp, Functor.map_comp]
  infer_instance

end Labels

end TopComb.OrbitDimension

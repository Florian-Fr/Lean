module

public import TopComb.SerreSecondPageNatural.BorelNaturality
public import TopComb.SerreSecondPageNatural.ComponentSystem
public import TopComb.SerreSecondPageNatural.LocalPages
public import TopComb.SerreSecondPageNatural.DiscretePages

/-!
# The Leray–Serre spectral sequence of the Borel construction with local coefficients

Let `G` be a topological group and `(X, A)` a pair of a `G`-space and an invariant subset. The group
`G` operates on `H^q(X, A; k)` through the group of components `π₀(G)`, and this representation
gives a system of local coefficients on `BG` (`TopComb.JoinBorel.pairCohomologySystem`). The second
page of the Leray–Serre spectral sequence is `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` with these
coefficients (`TopComb.JoinBorel.localPageEquiv`), for all `p` and `q` and without a hypothesis on
the group or the operation. The isomorphism is natural for `G`-maps of pairs
(`TopComb.JoinBorel.localPageEquiv_naturality`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity TauCeti.LocalCoefficientSystem

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (A : SubMulAction G X)
  {k : Type} [CommRing k]

/-- **Change of the lift.** For two lifts `e` and `e' = γ e` of a simplex of `BG`, the classes for
`e'` arise from the classes for `e` by the operation of `γ(v)⁻¹`, for any point `v` of the
simplex. -/
theorem valueClass_borelChart_smul {p : ℕ}
    (e e' : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌)
    (h : (singularQuotient G).app _ e = (singularQuotient G).app _ e') (γ : C(TopSimplex p, G))
    (hγ : ∀ t, γ t • singularSimplex e t = singularSimplex e' t) (v : TopSimplex p) {q n : ℕ}
    (hn : p + q = n) (x : filteredCochains k (singularProj A) 1 p n) :
    (borelChart A e').valueClass hn x =
      relPullback k (singularSmul A (γ v)⁻¹) q ((borelChart A e).valueClass hn x) := by
  obtain ⟨w, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic (TopSimplex p)).1 inferInstance
  have hw : Joined (γ w)⁻¹ (γ v)⁻¹ :=
    (PathConnectedSpace.joined w v).map (γ.continuous.inv)
  have hw' := singularCohomologyMap_smulPairMap_eq_of_joined (k := k) A hw q
  refine Eq.trans ?_ (ConcreteCategory.congr_hom hw' ((borelChart A e).valueClass hn x))
  have hc : Continuous fun z : TopSimplex p × X ↦ (γ w)⁻¹ • z.2 := by fun_prop
  let H₁ : C(TopSimplex p × X, Space G X) :=
    (borelMap (singularSimplex e)).comp ⟨fun z ↦ (z.1, (γ w)⁻¹ • z.2), by fun_prop⟩
  have h₁ := valueClass_singularChart_comp (S := pair A) (g := projHom G X) (smulPairMap A (γ w)⁻¹)
    (H := borelMap (F := X) (singularSimplex e)) (σ := (singularQuotient G).app _ e) (fun _ _ ↦ rfl)
    (fun s a ↦ borelMap_mem A _ s a.2) (H' := H₁) (fun _ _ ↦ rfl)
    (fun s a ↦ borelMap_mem A _ s (A.smul_mem _ a.2)) (fun s y ↦ congrArg
      (fun y ↦ borelMap (singularSimplex e) (s, y)) (smulPairMap_fst_apply A _ y).symm) hn x
  refine Eq.trans ?_ h₁
  let K : C(TopSimplex p × (unitInterval × X), Space G X) :=
    (borelMap (singularSimplex e)).comp ⟨fun z ↦ (z.1, (γ (H (z.2.1, z.1)))⁻¹ • z.2.2), by fun_prop⟩
  have h₂ (s : TopSimplex p) (y : X) : borelMap (singularSimplex e') (s, y) = K (s, 0, y) := by
    refine Quotient.sound ⟨γ s, Prod.ext (hγ s) ?_⟩
    change γ s • (γ (H (0, s)))⁻¹ • y = y
    rw [H.apply_zero, ContinuousMap.id_apply, smul_inv_smul]
  have h₃ (s : TopSimplex p) (y : X) : H₁ (s, y) = K (s, 1, y) := by
    exact congrArg (fun w ↦ borelMap (singularSimplex e) (s, (γ w)⁻¹ • y)) (H.apply_one s).symm
  have h₄ := valueClass_singularChart_eq_of_homotopy (S := pair A) (g := projHom G X)
    (R := TopPair.ofSubset (X := TopCat.of X) (A : Set X))
    (H₀ := borelMap (F := X) (singularSimplex e'))
    (σ := (singularQuotient G).app _ e) (H₁ := H₁)
    (fun s _ ↦ (DFunLike.congr_fun (congrArg singularSimplex h) s).symm)
    (fun s a ↦ borelMap_mem A _ s a.2) (fun _ _ ↦ rfl)
    (fun s a ↦ borelMap_mem A _ s (A.smul_mem _ a.2)) K (fun _ _ ↦ rfl)
    (fun s _ a ↦ borelMap_mem A _ s (A.smul_mem _ a.2)) (fun s y ↦ (h₂ s y).symm)
    (fun s y ↦ (h₃ s y).symm) hn x
  exact (SimplexChart.valueClass_congr rfl hn x).trans h₄

variable (k) in
/-- **The system of local coefficients `H^q(X, A; k)` on `BG`**, given by the operation of the group
of components `π₀(G)` on `H^q(X, A; k)`. -/
def pairCohomologySystem (q : ℕ) :
    LocalCoefficientSystem.{0, 0, 0} k (TopCat.of (MilnorJoin.Base G)) :=
  componentSystem (componentRepresentation A k q)

/-- The initial vertex of a singular simplex of `EG`. -/
def initialPoint {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    MilnorJoin G := (initialVertex e).as

omit [Group G] [IsTopologicalGroup G] in
theorem initialPoint_eq {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    initialPoint e = singularSimplex e (StdSimplex.single 0) :=
  congrArg FundamentalGroupoid.as (initialVertex_eq e)

omit [IsTopologicalGroup G] in
theorem mk_initialPoint {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    (Quotient.mk _ (initialPoint e) : MilnorJoin.Base G) =
      (initialVertex ((singularQuotient G).app (op ⦋p⦌) e)).as := rfl

variable (k) in
/-- The system of local coefficients `H^q(X, A; k)` on `BG` represents the cohomology groups of the
fibres: the evaluation of the equivariant functions at the initial vertex of a lift. -/
def pairCohomologyValues (q : ℕ) :
    (chartSystem A k).LocalValues q (pairCohomologySystem A k q) where
  equiv σ e h := fibreEval (componentRepresentation A k q) (initialPoint e)
    ((mk_initialPoint e).trans (congrArg (fun σ ↦ (initialVertex σ).as) h))
  symm_valueClass {p n} hn σ e e' h h' x := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    obtain ⟨γ, hγ⟩ := exists_continuous_smul_eq (singularSimplex e') (singularSimplex e)
      fun t ↦ DFunLike.congr_fun (congrArg singularSimplex (h'.trans h.symm)) t
    refine (valueClass_borelChart_smul A e' e (h'.trans h.symm) γ hγ (StdSimplex.single 0)
      hn x).trans ?_
    refine Eq.trans ?_ (fibreEval_smul (componentRepresentation A k q) (initialPoint e')
      (initialPoint e) ((mk_initialPoint e').trans (congrArg (fun σ ↦ (initialVertex σ).as) h'))
      ((mk_initialPoint e).trans (congrArg (fun σ ↦ (initialVertex σ).as) h))
      (g := γ (StdSimplex.single 0)) ?_ _).symm
    · exact congrArg (componentRepresentation A k q (QuotientGroup.mk (γ (StdSimplex.single 0))))
        (LinearEquiv.apply_symm_apply _ _).symm
    · exact (initialPoint_eq e).trans ((hγ _).symm.trans (congrArg _ (initialPoint_eq e').symm))
  equiv_map {m p} α σ e h h' y := by
    subst h
    have h₁ : inv (vertexTransport α.op
        ((singularQuotient G).app (op ⦋p⦌) e)) =
          (FundamentalGroupoid.map (⟨Quotient.mk _, continuous_quotient_mk'⟩ :
            C(MilnorJoin G, MilnorJoin.Base G))).map
              (inv (vertexTransport α.op e)) := by
      rw [Functor.map_inv]
      refine congrArg (fun f ↦ inv f) ?_
      exact (map_vertexTransport (TopCat.ofHom (⟨Quotient.mk _, continuous_quotient_mk'⟩ :
        C(MilnorJoin G, MilnorJoin.Base G))) α.op e).symm
    refine (congrArg (fun f ↦ fibreEval (componentRepresentation A k q) (initialPoint e) rfl
      ((pairCohomologySystem A k q).map f y)) h₁).trans ?_
    exact fibreEval_componentSystem_map (componentRepresentation A k q) _ y

/-- **The second page of the Leray–Serre spectral sequence with local coefficients**:
`E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` for every topological group `G`, with the system of local
coefficients given by the operation of `π₀(G)` on `H^q(X, A; k)`. The element represented by a
cochain is mapped to the class of the cocycle of its classes over the singular simplices of `BG`. -/
def localPageEquiv (A : SubMulAction G X) (k : Type) [CommRing k] (p q : ℕ) :
    ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (pairCohomologySystem A k q).cohomology p :=
  (pairCohomologyValues A k q).secondPageEquiv p

section Naturality

variable {X' : Type} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  {A' : SubMulAction G X'} (f : EquivariantMap G X X') (hf : ∀ x ∈ A, f x ∈ A')

variable (k) in
/-- The homomorphism `H^q(X', A'; k) → H^q(X, A; k)` of systems of local coefficients on `BG` of a
`G`-map of pairs `(X, A) → (X', A')`. -/
def pairCohomologySystemMap (q : ℕ) :
    pairCohomologySystem A' k q ⟶ pairCohomologySystem A k q :=
  componentSystemMap (pairCohomologyMap f hf q).hom fun a m ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact LinearMap.congr_fun ((pairRepMap f hf k q).hom.isIntertwining' g) m

/-- **Naturality of the second page with local coefficients.** For a `G`-map of pairs
`f : (X, A) → (X', A')` the map `E₂^{p,q}(X', A') → E₂^{p,q}(X, A)` corresponds to the homomorphism
`Hᵖ(BG; H^q(X', A'; k)) → Hᵖ(BG; H^q(X, A; k))` induced by the homomorphism `f^*` of the
coefficients. -/
theorem localPageEquiv_naturality (p q : ℕ)
    (u : ((serreTower A' k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    localPageEquiv A k p q
        (((serreSequenceMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      cohomologyCoefficientMap (pairCohomologySystemMap A k f hf q) p (localPageEquiv A' k p q u) :=
  (pairCohomologyValues A k q).secondPageEquiv_naturality (pairCohomologyValues A' k q)
    (singularInduced f hf) (singularInduced_proj f hf) (singularFibreMap f hf)
    (pairCohomologySystemMap A k f hf q)
    (fun e ↦ ⟨e, rfl, borelChart_singularInduced f hf e, fun _ ↦ rfl⟩) p u

end Naturality

end TopComb.JoinBorel

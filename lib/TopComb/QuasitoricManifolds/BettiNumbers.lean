module

public import TopComb.QuasitoricManifolds.DavisJanuszkiewicz

/-!
# The Betti numbers of quasitoric manifolds and small covers

Let `K` be a shellable complex of dimension `d`, with a shelling `F_1, …, F_m`, and let `Λ` be a
characteristic function for `K` with `d + 1` rows. The cohomology of `M(K, Λ)` is a free module with
a basis of homogeneous classes, one for every facet: the class of the facet `F_j` is the product of
the classes of the vertices in the restriction set `R(F_j)`. Therefore the Betti numbers are the
`h`-numbers of `K`.

* `nonempty_basis_toricSpaceCohomology`: the basis, for every class of line bundles.
* `finrank_quasitoricCohomology`: **the Betti numbers of a quasitoric manifold** are
  `b_{2i} = h_i(K)`, for every commutative ring of coefficients. See
  `subsingleton_quasitoricCohomology` for the odd degrees.
* `finrank_smallCoverCohomology`: **the mod 2 Betti numbers of a small cover** are `b_i = h_i(K)`.

The Dehn–Sommerville relations `h_i = h_{d + 1 - i}` of a simplicial sphere are in this picture the
Poincaré duality of the manifold `M(K, Λ)`.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TopComb.FaceRing TopComb.PolyhedralProducts Module
  PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-- If a direct sum has a basis of homogeneous elements, the elements of degree `p` in this basis
are a basis of the summand of degree `p`. -/
theorem nonempty_basis_summand {R J : Type*} [CommRing R] [Finite J] {M : ℕ → Type*}
    [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] (b : Basis J R (DirectSum ℕ M)) (n : J → ℕ)
    (x : ∀ j, M (n j)) (hx : ∀ j, b j = DirectSum.lof R ℕ M (n j) (x j)) (p : ℕ) :
    Nonempty (Basis {j // n j = p} R (M p)) := by
  classical
  have := Fintype.ofFinite J
  let v : {j // n j = p} → M p := fun j => j.2 ▸ x j.1
  have hv (j : {j // n j = p}) : DirectSum.lof R ℕ M p (v j) = b j.1 := by
    obtain ⟨j, rfl⟩ := j
    exact (hx j).symm
  refine ⟨Basis.mk (v := v) ?_ ?_⟩
  · refine LinearIndependent.of_comp (DirectSum.lof R ℕ M p) ?_
    rw [show DirectSum.lof R ℕ M p ∘ v = b ∘ Subtype.val from funext hv]
    exact b.linearIndependent.comp _ Subtype.val_injective
  · rintro y -
    have h := congrArg (DirectSum.component R ℕ M p) (b.sum_repr (DirectSum.lof R ℕ M p y))
    rw [DirectSum.component.lof_self, map_sum] at h
    rw [← h]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hj : n j = p
    · rw [← hv ⟨j, hj⟩, DirectSum.component.lof_self]
      exact Submodule.subset_span ⟨_, rfl⟩
    · rw [hx, DirectSum.component.of, dite_eq_right hj]
      exact Submodule.zero_mem _

section General

variable {S G E ι : Type} [CommRing S] [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
  [SphereAction G E] [ContinuousSMul G E] [CompactSpace G] [Fintype ι] [DecidableEq ι] {d : ℕ}
  {R : Type} [CommRing R] [Algebra S R]

omit [Fintype ι] [DecidableEq ι] in
/-- Under a homomorphism from the polynomial ring to a cohomology ring that maps the variables to
classes of degree `D`, a homogeneous polynomial of degree `n` maps to a class of degree `D * n`. -/
theorem exists_eq_cohomologyOf_of_isHomogeneous {X : TopCat.{0}}
    (φ : MvPolynomial ι R →ₐ[R] CohomologyRing R X) {D : ℕ}
    (h : ∀ i, ∃ y : CohomologyGroup R X D, φ (MvPolynomial.X i) = cohomologyOf D y)
    {f : MvPolynomial ι R} {n : ℕ} (hf : f.IsHomogeneous n) :
    ∃ y : CohomologyGroup R X (D * n), φ f = cohomologyOf (D * n) y := by
  let P (m : ι →₀ ℕ) : Prop := ∃ y : CohomologyGroup R X (D * m.degree),
    φ (MvPolynomial.monomial m 1) = cohomologyOf (D * m.degree) y
  have hadd (m m' : ι →₀ ℕ) : P m → P m' → P (m + m') := by
    rintro ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨cohomologyCup (by rw [map_add, mul_add]) y z, ?_⟩
    rw [← cohomologyOf_mul, ← hy, ← hz, ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  have h₀ : P 0 := by
    refine ⟨cohomologyOne, ?_⟩
    change φ 1 = _
    rw [map_one]
    rfl
  have hP (m : ι →₀ ℕ) : P m := by
    induction m using Finsupp.induction_linear with
    | zero => exact h₀
    | add m m' hm hm' => exact hadd m m' hm hm'
    | single i b =>
      induction b with
      | zero => rwa [Finsupp.single_zero]
      | succ b ih =>
        rw [Finsupp.single_add]
        refine hadd _ _ ih ?_
        obtain ⟨y, hy⟩ := h i
        have h₁ : D * (Finsupp.single i 1).degree = D := by
          rw [Finsupp.degree_single, mul_one]
        change ∃ y : CohomologyGroup R X (D * (Finsupp.single i 1).degree), φ (.X i) = _
        rw [h₁]
        exact ⟨y, hy⟩
  have hr : φ f ∈ LinearMap.range (cohomologyOf (K := R) (X := X) (D * n)) := by
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hn : m.degree = n := by
      have := hf (MvPolynomial.mem_support_iff.mp hm)
      rwa [Finsupp.degree_eq_weight_one]
    have h₁ : MvPolynomial.monomial m (f.coeff m) =
        f.coeff m • MvPolynomial.monomial m (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h₁, map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨y, hy⟩ := hP m
    subst hn
    exact ⟨y, hy.symm⟩
  obtain ⟨y, hy⟩ := hr
  exact ⟨y, hy.symm⟩

/-- **The cohomology groups of `M(K, Λ)` for a shellable complex `K`** are free, and the basis in
degree `p` consists of one class for every facet `F_j` of the shelling with
`p = c.degree * |R(F_j)|`. -/
theorem nonempty_basis_toricSpaceCohomology (c : LineClass S G R)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (e : MvPolynomial ι R ≃ₐ[R] CohomologyRing R (TopCat.of (ι → MilnorJoin.Base G)))
    (he : ∀ i, e (MvPolynomial.X i) = ringPull R (ContinuousMap.eval i :
      C(ι → MilnorJoin.Base G, MilnorJoin.Base G)) (cohomologyOf c.degree c.cls))
    {m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m) (hF : IsShellingOrder d F)
    {Λ : Matrix (Fin (d + 1)) ι S} (hΛ : IsCharacteristic (ofFacets F) Λ) (p : ℕ) :
    Nonempty (Basis {j // c.degree * (restrictionSet F j).card = p} R
      (CohomologyGroup R (TopCat.of (toricSpace G E (ofFacets F) Λ)) p)) := by
  obtain ⟨Φ, hΦ⟩ := exists_cohomologyRingEquiv_of_isShellingOrder (E := E) c hG e he hm hF hΛ
  have hΘ (j : Fin m) : SpansFace (Λ.map (algebraMap S R)) (F j) :=
    hΛ.map (algebraMap S R) _ (facet_mem_ofFacets hF j)
  let b := (restrictionQuotientBasis hm hF hΘ).map Φ.toLinearEquiv
  let φ : MvPolynomial ι R →ₐ[R] CohomologyRing R (TopCat.of (toricSpace G E (ofFacets F) Λ)) :=
    Φ.toAlgHom.comp ((paramQuotientMk _ _).comp
      (MvPolynomial.stanleyReisnerMk R (ofFacets F).faceIdeal))
  have hφ (i : ι) : ∃ y, φ (MvPolynomial.X i) = cohomologyOf c.degree y := by
    obtain ⟨f, hf⟩ := exists_isVertexMap (E := E) hG hΛ i
    refine ⟨_, Eq.trans ?_ ((hΦ i f hf).trans (cohomologyRingMap_of _ _ _))⟩
    change Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerMk R _ (MvPolynomial.X i))) = _
    rw [MvPolynomial.stanleyReisnerMk_X]
  have hs (s : Finset ι) : (MvPolynomial.squarefreeMonomial R s).IsHomogeneous s.card := by
    rw [MvPolynomial.squarefreeMonomial_def, Finset.card_eq_sum_ones]
    exact MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X R i
  choose y hy using fun s => exists_eq_cohomologyOf_of_isHomogeneous φ hφ (hs s)
  refine nonempty_basis_summand b _ (fun j => y (restrictionSet F j)) (fun j => ?_) p
  rw [← hy, Basis.map_apply, restrictionQuotientBasis, Basis.mk_apply]
  rfl

omit [DecidableEq ι] in
/-- An isomorphism of `R[K]/(θ_1, …, θ_d)` with a cohomology ring that maps the variables to classes
of degree `D ≠ 0` identifies the part of degree `i` with the cohomology group of degree `D * i`, and
the cohomology vanishes in the degrees that are not multiples of `D`. -/
theorem nonempty_gradedPiece_equiv {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    {Θ : Matrix (Fin n) ι R} {X : TopCat.{0}} (Φ : ParamQuotient K Θ ≃ₐ[R] CohomologyRing R X)
    {D : ℕ} (hD : D ≠ 0) (h : ∀ i, ∃ y : CohomologyGroup R X D,
      Φ (paramQuotientMk K Θ (MvPolynomial.stanleyReisnerVar R K.faceIdeal i)) =
        cohomologyOf D y) :
    (∀ i, Nonempty (gradedPiece K Θ i ≃ₗ[R] CohomologyGroup R X (D * i))) ∧
      ∀ p, ¬ D ∣ p → Subsingleton (CohomologyGroup R X p) := by
  let π : MvPolynomial ι R →ₐ[R] ParamQuotient K Θ :=
    (paramQuotientMk K Θ).comp (MvPolynomial.stanleyReisnerMk R K.faceIdeal)
  let φ : MvPolynomial ι R →ₐ[R] CohomologyRing R X := Φ.toAlgHom.comp π
  have hφ (i : ι) : ∃ y, φ (MvPolynomial.X i) = cohomologyOf D y := by
    obtain ⟨y, hy⟩ := h i
    refine ⟨y, Eq.trans ?_ hy⟩
    change Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerMk R _ (MvPolynomial.X i))) = _
    rw [MvPolynomial.stanleyReisnerMk_X]
  have hφs : Function.Surjective φ := by
    refine Φ.surjective.comp ((paramQuotientMk_surjective K Θ).comp ?_)
    rw [MvPolynomial.stanleyReisnerMk_def]
    exact Ideal.Quotient.mk_surjective
  have hhom (f : MvPolynomial ι R) (n : ℕ) (hf : f.IsHomogeneous n) :=
    exists_eq_cohomologyOf_of_isHomogeneous φ hφ hf
  -- the components of the image of a polynomial
  have hcomp (f : MvPolynomial ι R) (p : ℕ) :
      DirectSum.component R ℕ (CohomologyGroup R X) p (φ f) =
        ∑ j ∈ Finset.range (f.totalDegree + 1), DirectSum.component R ℕ (CohomologyGroup R X) p
          (φ (MvPolynomial.homogeneousComponent j f)) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum]
  have hzero (f : MvPolynomial ι R) (j p : ℕ) (hp : D * j ≠ p) :
      DirectSum.component R ℕ (CohomologyGroup R X) p
        (φ (MvPolynomial.homogeneousComponent j f)) = 0 := by
    obtain ⟨y, hy⟩ := hhom _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j f)
    rw [hy, DirectSum.component.of, dite_eq_right hp]
  refine ⟨fun i => ?_, fun p hp => ⟨fun y z => ?_⟩⟩
  · let g : gradedPiece K Θ i →ₗ[R] CohomologyGroup R X (D * i) :=
      (DirectSum.component R ℕ (CohomologyGroup R X) (D * i)).comp
        (Φ.toLinearMap.comp (gradedPiece K Θ i).subtype)
    have hg : ∀ x : gradedPiece K Θ i, cohomologyOf (D * i) (g x) = Φ x.1 := by
      rintro ⟨x, f, hf, rfl⟩
      obtain ⟨y, hy⟩ := hhom f i hf
      change cohomologyOf (D * i) (DirectSum.component R ℕ (CohomologyGroup R X) (D * i) (φ f)) =
        φ f
      rw [hy, DirectSum.component.lof_self]
    refine ⟨LinearEquiv.ofBijective g ⟨fun x y hxy => ?_, fun y => ?_⟩⟩
    · exact Subtype.ext (Φ.injective (by rw [← hg, ← hg, hxy]))
    · obtain ⟨f, hf⟩ := hφs (cohomologyOf (D * i) y)
      refine ⟨⟨π (MvPolynomial.homogeneousComponent i f), _,
        MvPolynomial.homogeneousComponent_mem i f, rfl⟩, ?_⟩
      change DirectSum.component R ℕ (CohomologyGroup R X) (D * i)
        (φ (MvPolynomial.homogeneousComponent i f)) = y
      have h₁ := hcomp f (D * i)
      rw [hf, DirectSum.component.lof_self, Finset.sum_eq_single i] at h₁
      · exact h₁.symm
      · exact fun j _ hj => hzero f j _ fun h' => hj (Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero hD) h')
      · intro hi
        rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa using hi), map_zero, map_zero]
  · have h₁ (y : CohomologyGroup R X p) : y = 0 := by
      obtain ⟨f, hf⟩ := hφs (cohomologyOf p y)
      have h₂ := hcomp f p
      rw [hf, DirectSum.component.lof_self] at h₂
      rw [h₂]
      exact Finset.sum_eq_zero fun j _ => hzero f j p fun h' => hp ⟨j, h'.symm⟩
    rw [h₁ y, h₁ z]

end General

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d m : ℕ} {F : Fin m → Finset ι}

/-- **The Betti numbers of a quasitoric manifold** (M. W. Davis and T. Januszkiewicz, *Convex
polytopes, Coxeter orbifolds and torus actions*, 1991): for a shellable complex `K` the cohomology
group `H²ⁱ(M(K, Λ); R)` is free of rank `h_i(K)`, for every commutative ring `R ≠ 0`. -/
theorem finrank_quasitoricCohomology (R : Type) [CommRing R] [Nontrivial R] (hm : 0 < m)
    (hF : IsShellingOrder d F) {Λ : Matrix (Fin (d + 1)) ι ℤ}
    (hΛ : IsCharacteristic (ofFacets F) Λ) (i : ℕ) :
    Module.Free R (CohomologyGroup R (TopCat.of (quasitoricSpace (ofFacets F) Λ)) (2 * i)) ∧
      (finrank R (CohomologyGroup R (TopCat.of (quasitoricSpace (ofFacets F) Λ)) (2 * i)) : ℤ) =
        (ofFacets F).hNumber (d + 1) i := by
  obtain ⟨e, he⟩ := exists_circlePowerRingEquiv_fintype ι R
  obtain ⟨b⟩ := nonempty_basis_toricSpaceCohomology (E := ℂ) (circleClass R)
    BorelCech.isFiniteDimRealLieGroup_circle e he hm hF hΛ (2 * i)
  refine ⟨.of_basis b, ?_⟩
  rw [finrank_eq_card_basis b, hF.hNumber_ofFacets hm, Fintype.card_subtype]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 2 * _ = _ ↔ _
  omega

/-- The cohomology of a quasitoric manifold vanishes in the odd degrees, for every commutative ring
of coefficients. -/
theorem subsingleton_quasitoricCohomology (R : Type) [CommRing R] (hm : 0 < m)
    (hF : IsShellingOrder d F) {Λ : Matrix (Fin (d + 1)) ι ℤ}
    (hΛ : IsCharacteristic (ofFacets F) Λ) {p : ℕ} (hp : Odd p) :
    Subsingleton (CohomologyGroup R (TopCat.of (quasitoricSpace (ofFacets F) Λ)) p) := by
  obtain ⟨e, he⟩ := exists_circlePowerRingEquiv_fintype ι R
  obtain ⟨b⟩ := nonempty_basis_toricSpaceCohomology (E := ℂ) (circleClass R)
    BorelCech.isFiniteDimRealLieGroup_circle e he hm hF hΛ p
  have : IsEmpty {j // (circleClass R).degree * (restrictionSet F j).card = p} := by
    refine ⟨fun ⟨j, hj⟩ => ?_⟩
    obtain ⟨q, rfl⟩ := hp
    change 2 * _ = _ at hj
    omega
  exact b.repr.toEquiv.subsingleton

/-- **The mod 2 Betti numbers of a small cover** (M. W. Davis and T. Januszkiewicz, *Convex
polytopes, Coxeter orbifolds and torus actions*, 1991): for a shellable complex `K` the dimension of
`Hⁱ(M(K, Λ); 𝔽₂)` is `h_i(K)`. -/
theorem finrank_smallCoverCohomology (hm : 0 < m) (hF : IsShellingOrder d F)
    {Λ : Matrix (Fin (d + 1)) ι (ZMod 2)} (hΛ : IsCharacteristic (ofFacets F) Λ) (i : ℕ) :
    (finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of (smallCover (ofFacets F) Λ)) i) : ℤ) =
      (ofFacets F).hNumber (d + 1) i := by
  obtain ⟨e, he⟩ := exists_signPowerRingEquiv ι
  obtain ⟨b⟩ := nonempty_basis_toricSpaceCohomology (E := ℝ) signClass
    isFiniteDimRealLieGroup_of_finite e he hm hF hΛ i
  rw [finrank_eq_card_basis b, hF.hNumber_ofFacets hm, Fintype.card_subtype]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 1 * _ = _ ↔ _
  rw [one_mul]

end TopComb.QuasitoricManifolds

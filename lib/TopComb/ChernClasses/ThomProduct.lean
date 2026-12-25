module

public import TopComb.ChernClasses.ThomClass
public import TopComb.ChernClasses.LineBundles
public import TopComb.ChernClasses.Whitney
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# The Thom class of a sum of complex vector bundles

For complex vector bundles `E`, `E'` over `X`, given as families of projections, the relative cup
product of the open pairs gives the product
`H^p(E, E − 0) × H^q(E', E' − 0) → H^{p+q}(E ⊕ E', (E ⊕ E') − 0)`, `(a, b) ↦ p₁^*a ⌣ p₂^*b`
(`thomCup`).

* `HasRank.thomCup_thomClass`: **the Thom class is multiplicative**,
  `u_{E ⊕ E'} = p₁^*u_E ⌣ p₂^*u_{E'}`.

Both sides are natural and generate the cohomology of the fibres, so that they differ by a factor
`ε ∈ K` that depends only on the ranks `r` and `s`. The restriction to the zero section gives
`c_r(E) c_s(E') = ε c_{r+s}(E ⊕ E')`. For the `r`-fold and the `s`-fold multiple of the tautological
line bundle over a projective space of dimension `r + s` this is `x^{r+s} = ε x^{r+s}`, so `ε = 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti Polynomial MonoidalCategory

namespace TopComb.ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (E : ComplexProjectionBundle X V) (E' : ComplexProjectionBundle X W) (K : Type) [CommRing K]

/-! ### The product of classes of Thom pairs -/

/-- The projection of `E ⊕ E'` onto `E`. -/
def totFst : C((E.sum E').Tot, E.Tot) :=
  ⟨fun z ↦ .of z.pt z.vec.fst (E.mem_fiber_sum.1 z.vec_mem).1, Tot.continuous_iff.2
    ⟨Tot.continuous_pt, (WithLp.fstL 2 ℂ V W).continuous.comp Tot.continuous_vec⟩⟩

/-- The projection of `E ⊕ E'` onto `E'`. -/
def totSnd : C((E.sum E').Tot, E'.Tot) :=
  ⟨fun z ↦ .of z.pt z.vec.snd (E.mem_fiber_sum.1 z.vec_mem).2, Tot.continuous_iff.2
    ⟨Tot.continuous_pt, (WithLp.sndL 2 ℂ V W).continuous.comp Tot.continuous_vec⟩⟩

theorem isOpen_vec_ne_zero : IsOpen {z : E.Tot | z.vec ≠ 0} :=
  isOpen_ne_fun Tot.continuous_vec continuous_const

theorem vec_ne_zero_subset : {z : (E.sum E').Tot | z.vec ≠ 0} ⊆
    TopCat.ofHom (E.totFst E') ⁻¹' {z | z.vec ≠ 0} ∪
      TopCat.ofHom (E.totSnd E') ⁻¹' {z | z.vec ≠ 0} := fun z hz ↦ by
  by_contra h
  exact hz (WithLp.ofLp_injective 2 (Prod.ext (not_not.1 fun h0 ↦ h (.inl h0))
    (not_not.1 fun h0 ↦ h (.inr h0))))

/-- **The product** `(a, b) ↦ p₁^*a ⌣ p₂^*b` of classes of the Thom pairs of `E` and `E'`. -/
def thomCup {p q n : ℕ} (h : p + q = n) : PairCohomology.Group K E.thomPair p →ₗ[K]
    PairCohomology.Group K E'.thomPair q →ₗ[K] PairCohomology.Group K (E.sum E').thomPair n :=
  TopCat.singularRelativeCupPullback K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
    (TopCat.ofHom (E.totFst E')) (TopCat.ofHom (E.totSnd E')) E.isOpen_vec_ne_zero
    E'.isOpen_vec_ne_zero (E.vec_ne_zero_subset E') p q n h

variable {E E'}

section Naturality

variable {Y V' W' : Type} [TopologicalSpace Y] [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] {F : ComplexProjectionBundle Y V'}
  {F' : ComplexProjectionBundle Y W'} {g : C(X, Y)} (φ : FiberMap g E F) (ψ : FiberMap g E' F')

theorem FiberMap.mapsTo_totMap :
    MapsTo (TopCat.ofHom φ.totMap) {z : E.Tot | z.vec ≠ 0} {z : F.Tot | z.vec ≠ 0} :=
  fun z hz h ↦ hz (φ.inj _ _ z.vec_mem h)

theorem FiberMap.thomMap_eq :
    φ.thomMap = TopPair.ofSubsetMap (TopCat.ofHom φ.totMap) φ.mapsTo_totMap :=
  pair_hom_ext fun x ↦ (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom φ.totMap)
    φ.mapsTo_totMap x).symm

/-- **Naturality of the product.** -/
theorem FiberMap.thomMap_thomCup {p q n : ℕ} (h : p + q = n)
    (a : PairCohomology.Group K F.thomPair p) (b : PairCohomology.Group K F'.thomPair q) :
    PairLocalization.rel (ModuleCat.of K K) (φ.sum ψ).thomMap n (F.thomCup F' K h a b) =
      E.thomCup E' K h (PairLocalization.rel (ModuleCat.of K K) φ.thomMap p a)
        (PairLocalization.rel (ModuleCat.of K K) ψ.thomMap q b) := by
  rw [φ.thomMap_eq, ψ.thomMap_eq, (φ.sum ψ).thomMap_eq]
  have h₁ : TopCat.ofHom (φ.sum ψ).totMap ≫ TopCat.ofHom (F.totFst F') =
      TopCat.ofHom (E.totFst E') ≫ TopCat.ofHom φ.totMap := rfl
  have h₂ : TopCat.ofHom (φ.sum ψ).totMap ≫ TopCat.ofHom (F.totSnd F') =
      TopCat.ofHom (E.totSnd E') ≫ TopCat.ofHom ψ.totMap := rfl
  have hZ : {z : (E.sum E').Tot | z.vec ≠ 0} ⊆
      (TopCat.ofHom (φ.sum ψ).totMap ≫ TopCat.ofHom (F.totFst F')) ⁻¹' {z | z.vec ≠ 0} ∪
        (TopCat.ofHom (φ.sum ψ).totMap ≫ TopCat.ofHom (F.totSnd F')) ⁻¹' {z | z.vec ≠ 0} :=
    fun z hz ↦ F.vec_ne_zero_subset F' ((φ.sum ψ).mapsTo_totMap hz)
  refine (TopCat.singularCohomologyMap_singularRelativeCupPullback K _ _ _ _ _ _ _ _ _ hZ p q n h
    a b).trans ?_
  exact (TopCat.singularRelativeCupPullback_singularCohomologyMap K _ _ (TopCat.ofHom (E.totFst E'))
    (TopCat.ofHom (E.totSnd E')) (TopCat.ofHom φ.totMap) (TopCat.ofHom ψ.totMap)
    F.isOpen_vec_ne_zero F'.isOpen_vec_ne_zero E.isOpen_vec_ne_zero E'.isOpen_vec_ne_zero
    φ.mapsTo_totMap ψ.mapsTo_totMap (E.vec_ne_zero_subset E') hZ p q n h a b).symm

end Naturality

/-- The restriction of the product to the zero section. -/
theorem zeroSection_thomCup {p q n : ℕ} (h : p + q = n) (a : PairCohomology.Group K E.thomPair p)
    (b : PairCohomology.Group K E'.thomPair q) :
    cohomologyMap (TopCat.ofHom (E.sum E').zeroSection) n
      ((E.sum E').thomForget K n (E.thomCup E' K h a b)) =
        cohomologyCup h (cohomologyMap (TopCat.ofHom E.zeroSection) p (E.thomForget K p a))
          (cohomologyMap (TopCat.ofHom E'.zeroSection) q (E'.thomForget K q b)) := by
  have h₁ : (E.sum E').thomForget K n (E.thomCup E' K h a b) =
      cohomologyCup h (cohomologyMap (TopCat.ofHom (E.totFst E')) p (E.thomForget K p a))
        (cohomologyMap (TopCat.ofHom (E.totSnd E')) q (E'.thomForget K q b)) :=
    TopCat.singularCohomologyπ_singularRelativeCupPullback K _ _ _ _ _ _ _ p q n h a b
  rw [h₁, cohomologyMap_cup, ← cohomologyMap_comp, ← cohomologyMap_comp]
  rfl

/-! ### The Thom class of a sum -/

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {r s : ℕ}

/-- A linear isometry of `ℂ^r` with the fibre over a point. -/
def HasRank.fibreIsometry (hr : E.HasRank r) (p : X) :
    EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] E.fiber p :=
  ((stdOrthonormalBasis ℂ (E.fiber p)).reindex (finCongr (hr p))).repr.symm

/-- A linear isometry of `ℂ^r` onto the fibre over a point, as a map of bundles. -/
def HasRank.fibreChart (hr : E.HasRank r) (p : X) :
    FiberMap (.const Unit p) (modelBundle r) E where
  op := .const _ ((E.fiber p).subtypeL.comp
    ((hr.fibreIsometry p).toContinuousLinearEquiv : _ →L[ℂ] _))
  mem _ _ _ := (hr.fibreIsometry p _).2
  inj _ _ _ h := (hr.fibreIsometry p).map_eq_zero_iff.1 (Subtype.ext h)

theorem two_mul_add_two_mul (r s : ℕ) : 2 * r + 2 * s = 2 * (r + s) := (mul_add 2 r s).symm

/-- The two Thom classes of a sum differ by a factor that depends only on the ranks. -/
theorem exists_thomCup_eq (r s : ℕ) (K : Type) [CommRing K] : ∃ ε : K, ∀ {X V W : Type}
    [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {E : ComplexProjectionBundle X V} {E' : ComplexProjectionBundle X W} (hr : E.HasRank r)
    (hs : E'.HasRank s), E.thomCup E' K (two_mul_add_two_mul r s) (hr.thomClass K)
      (hs.thomClass K) = ε • (hr.sum hs).thomClass K := by
  have hm (k : ℕ) : (modelBundle k).HasRank k :=
    fun x ↦ (hasRank_trivial x).trans finrank_euclideanSpace_fin
  obtain ⟨ε, hε⟩ := ((hm r).sum (hm s)).bijective_smul_thomClass K |>.2
    ((modelBundle r).thomCup (modelBundle s) K (two_mul_add_two_mul r s) ((hm r).thomClass K)
      ((hm s).thomClass K))
  refine ⟨ε, fun {X V W} _ _ _ _ _ _ _ {E E'} hr hs ↦ sub_eq_zero.1 ?_⟩
  refine (hr.sum hs).eq_zero_of_maps K (fun _ ↦ (hm r).sum (hm s))
    (fun p ↦ (hr.fibreChart p).sum (hs.fibreChart p)) _ fun p ↦ ?_
  rw [map_sub, map_smul, FiberMap.thomMap_thomCup, (hr.fibreChart p).thomMap_thomClass (hm r) K hr,
    (hs.fibreChart p).thomMap_thomClass (hm s) K hs,
    ((hr.fibreChart p).sum (hs.fibreChart p)).thomMap_thomClass ((hm r).sum (hm s)) K (hr.sum hs)]
  exact sub_eq_zero.2 hε.symm

/-- Bundles whose Chern polynomial is a power of that of a line bundle. -/
theorem HasRank.exists_multiple (hL : E.HasRank 1) (r : ℕ) : ∃ (U : Type)
    (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : FiniteDimensional ℂ U)
    (F : ComplexProjectionBundle X U) (hF : F.HasRank r), hF.chernPoly K = hL.chernPoly K ^ r := by
  induction r with
  | zero =>
    have h : (zero X V).HasRank 0 := hasRank_zero
    refine ⟨V, _, _, inferInstance, zero X V, h, ?_⟩
    rw [pow_zero]
    exact (h.isMonicOfRank_chernPoly K).eq_X_pow
  | succ r ih =>
    obtain ⟨U, _, _, _, F, hF, h⟩ := ih
    exact ⟨_, _, _, inferInstance, F.sum E, hF.sum hL, by
      rw [hF.chernPoly_sum K hL, h, pow_succ]⟩

/-- The top Chern class is the constant coefficient of the Chern polynomial. -/
theorem HasRank.coeff_zero_chernPoly (hr : E.HasRank r) :
    (hr.chernPoly K).coeff 0 = hr.evenChern K r := by
  rw [← hr.coeff_chernPoly K le_rfl, Nat.sub_self]

/-- **The Thom class is multiplicative**: `p₁^*u_E ⌣ p₂^*u_{E'} = u_{E ⊕ E'}`. -/
theorem HasRank.thomCup_thomClass (hr : E.HasRank r) (hs : E'.HasRank s) :
    E.thomCup E' K (two_mul_add_two_mul r s) (hr.thomClass K) (hs.thomClass K) =
      (hr.sum hs).thomClass K := by
  obtain ⟨ε, hε⟩ := exists_thomCup_eq r s K
  suffices h : ε = 1 by rw [hε hr hs, h, one_smul]
  let M := modelBundle (r + s + 1)
  have hL := M.hasRank_tautLine
  obtain ⟨U, _, _, _, F, hF, h₁⟩ := hL.exists_multiple K r
  obtain ⟨U', _, _, _, F', hF', h₂⟩ := hL.exists_multiple K s
  have h₃ := congrArg (fun y ↦ cohomologyMap (TopCat.ofHom (F.sum F').zeroSection) _
    ((F.sum F').thomForget K _ y)) (hε hF hF')
  simp only [zeroSection_thomCup, map_smul, HasRank.zeroSection_thomClass] at h₃
  have h₄ : hF.evenChern K r * hF'.evenChern K s = ε • (hF.sum hF').evenChern K (r + s) :=
    (evenClass_mul _ _ (even_two_mul (r + s)) _ _ _).trans
      ((congrArg (evenClass (even_two_mul (r + s))) h₃).trans (map_smul _ _ _))
  have h₅ : (hL.chernPoly K).coeff 0 = -M.evenTaut K := by
    rw [hL.coeff_zero_chernPoly K, HasRank.evenChern, M.chernClass_tautLine K, map_neg]
    rfl
  have hc (k : ℕ) : (hL.chernPoly K ^ k).coeff 0 = (-M.evenTaut K) ^ k := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, h₅]
  rw [← hF.coeff_zero_chernPoly K, ← hF'.coeff_zero_chernPoly K,
    ← (hF.sum hF').coeff_zero_chernPoly K, hF.chernPoly_sum K hF', mul_coeff_zero, h₁, h₂, hc, hc,
    ← pow_add, neg_pow, ← mul_smul_comm] at h₄
  have h₆ : M.evenTaut K ^ (r + s) = ε • M.evenTaut K ^ (r + s) :=
    ((isUnit_one.neg.pow _).mul_right_inj).1 h₄
  have h₇ : (M.evenTaut K ^ (r + s)).val = cohomologyOf (2 * (r + s))
      (degreePow (M.taut K) (r + s)) := (map_pow _ _ _).trans (cohomologyOf_degreePow _ _).symm
  have h₈ := congrArg EvenCohomology.val h₆
  rw [EvenCohomology.val_smul, h₇, ← map_smul] at h₈
  refine (bijective_smul_modelTaut (r + s) K le_rfl).1 ?_
  exact (DirectSum.of_injective _ h₈).symm.trans (one_smul K _).symm

end TopComb.ComplexProjectionBundle

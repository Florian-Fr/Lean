module

public import TopComb.ConfigurationProducts.JointKernel
public import TopComb.ConfigurationProducts.ProductRing

/-!
# Decomposable classes in the homology of the unordered configurations

Let `d = k + 2` and let `T_d = ⨁ H_*(C_d(n)/𝔖_n; 𝔽₂)` be the ring `CubesRing k`. The products of
classes of positive weight span the space `D(n, i) ⊆ H_i(C_d(n)/𝔖_n)` of the *decomposable* classes
(`decomposables`).

* `homotopic_spherePairAt`: the evaluation at the centres of the cubes transforms the map `P_c` for
  the pair of cubes `sphereCubes s`, up to homotopy, into the map
  `({pᵢ}, {qⱼ}) ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`;
* `evaluation_cubesProduct`: hence the product of `T_d` is given by these maps;
* `pull_pairUnion_eq_zero`: a cohomology class that vanishes on `D(n, i)` restricts to zero along
  all maps `P_c`; hence it corresponds to a class in the joint kernel;
* `exists_indecomposables`: for `n ≥ 1` there are classes in `H_i(C_d(n)/𝔖_n)`, indexed by the
  sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d - 1` with `2 ^ s = n` and `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s = i`, which
  generate this group together with the decomposable classes.

See Section 4.3 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Examples TopComb.InverseBundle TopComb.Configuration
open TopComb.Height
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull pull_comp pull_homotopic)
open TopComb.ConfigurationCells hiding proj
open TopComb.ConfigurationRestriction
open TopComb.ProjectionBundle (sphereVec norm_sphereVec)
open scoped ContinuousMap

namespace TopComb.ConfigurationProducts

section Comparison

variable {k a b : ℕ}

/-! ### The maps `P_c` and the unordered configurations of points -/

/-- The centres of the cubes in the union of two configurations. -/
def unionConf (s : Sphere k) :
    C(Conf (k + 1) a × Conf (k + 1) b, Conf (k + 1) (a + b)) :=
  ⟨fun z ↦ centreConf (pairConf (sphereCubes s) (largestCubes z.1) (largestCubes z.2)),
    (evCentres _ _).continuous.comp (continuous_pairConf.comp (continuous_const.prodMk
      ((continuous_largestCubes.comp continuous_fst).prodMk
        (continuous_largestCubes.comp continuous_snd))))⟩

theorem unionConf_eq (s : Sphere k) (z : Conf (k + 1) a × Conf (k + 1) b) :
    (unionConf s z).1 = Fin.append (fun i ↦ cubePoint (sphereVec k s) (z.1.1 i))
      fun j ↦ cubePoint (-sphereVec k s) (z.2.1 j) := by
  have h (i) (r) : (unionConf s z).1 i r = ((pairConf (sphereCubes s) (largestCubes z.1)
    (largestCubes z.2)).cube i).centre r := rfl
  funext i
  induction i using Fin.addCases with
  | left i =>
    ext r
    rw [Fin.append_left, h, cube_pairConf, Fin.append_left, centre_comp_largestCubes]
    simp only [Matrix.cons_val_zero, one_mul]
    rfl
  | right i =>
    ext r
    rw [Fin.append_right, h, cube_pairConf, Fin.append_right, centre_comp_largestCubes]
    rw [show (![1, -1] : Fin 2 → ℝ) 1 = -1 from rfl, neg_one_mul, ← neg_div]
    rfl

/-- The points `s + σ(pᵢ)/2` and `-s + σ(qⱼ)/2`. -/
def ballConf (s : Sphere k) : C(Conf (k + 1) a × Conf (k + 1) b, Conf (k + 1) (a + b)) :=
  (appendConf (plusMap k) (minusMap k) plusMap_injective minusMap_injective
    plusMap_ne_minusMap).comp ⟨fun z ↦ (s, z), by fun_prop⟩

theorem ballConf_eq (s : Sphere k) (z : Conf (k + 1) a × Conf (k + 1) b) :
    (ballConf s z).1 = Fin.append
      (fun i ↦ sphereVec k s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) (z.1.1 i))
      fun j ↦ -sphereVec k s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) (z.2.1 j) := rfl

/-- **The map `P_c` in terms of points**: for the pair `c` of the cubes with the centres
`(1/2, …, 1/2) ± s/4` the evaluations at the centres transform `P_c`, up to homotopy, into the map
`({pᵢ}, {qⱼ}) ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`. -/
theorem homotopic_spherePairAt (s : Sphere k) :
    (((unorderedCubesEquiv (k + 1) (a + b)).toFun.comp (pairUnion a b (sphereCubes s))).comp
      ((unorderedCubesEquiv (k + 1) a).invFun.prodMap (unorderedCubesEquiv (k + 1) b).invFun)
        ).Homotopic (spherePairAt k a b s) := by
  have h1 (z : Conf (k + 1) a × Conf (k + 1) b) : spherePairAt k a b s
      ((proj (k + 1) a).prodMap (proj (k + 1) b) z) = proj (k + 1) (a + b) (ballConf s z) := by
    rw [ballConf, ContinuousMap.comp_apply]
    exact spherePairAt_proj k a b s z.1 z.2
  refine homotopic_of_line (q := (proj (k + 1) a).prodMap (proj (k + 1) b))
    ((isOpenQuotientMap_proj _ _).prodMap (isOpenQuotientMap_proj _ _)) (unionConf s) (ballConf s)
    (fun ⟨p, q⟩ ↦ ?_) h1 (fun t z ↦ ?_)
    fun ⟨p, q⟩ ⟨p', q'⟩ h ↦ ?_
  · have h1 : pairUnion a b (sphereCubes s) ((unorderedCubesEquiv (k + 1) a).symm (proj _ a p),
        (unorderedCubesEquiv (k + 1) b).symm (proj _ b q)) = cubesProj _ _
          (pairConf (sphereCubes s) (largestCubes p) (largestCubes q)) := by
      rw [unorderedCubesEquiv_symm_proj, unorderedCubesEquiv_symm_proj, pairUnion_proj]
    exact (congrArg (unorderedCubesEquiv (k + 1) (a + b)) h1).trans (unorderedCubesEquiv_proj _)
  · have h : (fun i ↦ (1 - (t : ℝ)) • (unionConf s z).1 i + (t : ℝ) • (ballConf s z).1 i) =
        Fin.append (fun i ↦ linePoint t (sphereVec k s) (z.1.1 i))
          fun j ↦ linePoint t (-sphereVec k s) (z.2.1 j) := by
      funext i
      rw [unionConf_eq, ballConf_eq]
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left, linePoint]
      | right i => simp only [Fin.append_right, linePoint]
    rw [h]
    exact Fin.append_injective_iff.2 ⟨(linePoint_injective t _).comp z.1.2,
      (linePoint_injective t _).comp z.2.2, fun _ _ ↦ linePoint_ne t (norm_sphereVec s) _ _⟩
  · obtain ⟨σ, hσ⟩ := proj_eq_iff.1 (congrArg Prod.fst h : proj _ a p = proj _ a p')
    obtain ⟨τ, hτ⟩ := proj_eq_iff.1 (congrArg Prod.snd h : proj _ b q = proj _ b q')
    refine ⟨finSumFinEquiv.permCongr (Equiv.sumCongr σ τ), fun i ↦ ?_⟩
    rw [unionConf_eq, unionConf_eq, ballConf_eq, ballConf_eq]
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
      simp only [Fin.append_left, hσ, and_self]
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_right]
      simp only [Fin.append_right, hτ, and_self]

/-- If the restriction along `P_c` of the class that corresponds to `y` vanishes, then the
restriction of `y` to the pairs of configurations of points vanishes. -/
theorem pull_spherePairAt_eq_zero {n i : ℕ} (h : a + b = n) (s : Sphere k)
    {y : H (UnorderedEuclidean (k + 1) n) i}
    (hy : pull ((castCubes _ h).comp (pairUnion a b (sphereCubes s))) R i
      (pull (unorderedCubesEquiv (k + 1) n).toFun R i y) = 0) :
    pull ((castMap (k + 1) h).comp (spherePairAt k a b s)) R i y = 0 := by
  subst h
  change pull (pairUnion a b (sphereCubes s)) R i _ = 0 at hy
  change pull (spherePairAt k a b s) R i y = 0
  rw [← pull_homotopic (homotopic_spherePairAt s), pull_comp, pull_comp, hy, map_zero]

end Comparison

variable {k a b n i : ℕ}

/-- **The product in terms of points**: the evaluation at the centres of the cubes transforms the
product of `T_d` into the product of `⨁ H_*(F(ℝ^d, n)/𝔖_n; 𝔽₂)` that is given by the map
`({pᵢ}, {qⱼ}) ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`, for every unit vector `s`. -/
theorem evaluation_cubesProduct (s : Sphere (k + 1)) (u : CubesHomology k a)
    (v : CubesHomology k b) : pushSumEquiv (unorderedCubesEquiv (k + 2) (a + b))
      (cubesProduct k a b u v) = pushSum (spherePairAt (k + 1) a b s)
        (crossSum (pushSumEquiv (unorderedCubesEquiv (k + 2) a) u)
          (pushSumEquiv (unorderedCubesEquiv (k + 2) b) v)) := by
  obtain ⟨u, rfl⟩ := (pushSumEquiv (unorderedCubesEquiv (k + 2) a)).symm.surjective u
  obtain ⟨v, rfl⟩ := (pushSumEquiv (unorderedCubesEquiv (k + 2) b)).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, cubesProduct_eq (sphereCubes s),
    pushSumEquiv_symm_apply, pushSumEquiv_symm_apply,
    ← pushSum_prodMap_crossSum (finite_cohomology_cubes _ _), pushSumEquiv_apply, ← pushSum_comp,
    ← pushSum_comp, pushSum_homotopic (homotopic_spherePairAt s)]

/-! ### Decomposable classes -/

variable (k n i) in
/-- **The decomposable classes** in `H_i(C_d(n)/𝔖_n; 𝔽₂)`: the span of the products of classes of
positive weight. -/
def decomposables : Submodule F (HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i) :=
  Submodule.span F {w | ∃ (a b p q : ℕ) (u : HomologyGroup (UnorderedCubes (Fin (k + 2)) a) p)
    (v : HomologyGroup (UnorderedCubes (Fin (k + 2)) b) q), 1 ≤ a ∧ 1 ≤ b ∧ a + b = n ∧
      bidegreeClass k n i w = bidegreeClass k a p u * bidegreeClass k b q v}

/-- A class in `Hⁱ` that vanishes on the decomposable classes restricts to zero along the maps
`P_c`. -/
theorem pull_pairUnion_eq_zero (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a + b = n)
    (c : CubeConfiguration (Fin (k + 2)) 2) {x : H (UnorderedCubes (Fin (k + 2)) n) i}
    (hx : ∀ w ∈ decomposables k n i, dualEquiv _ i x w = 0) :
    pull ((castCubes _ h).comp (pairUnion a b c)) R i x = 0 := by
  subst h
  change pull (pairUnion a b c) R i x = 0
  have h1 : (cls i (pull (pairUnion a b c) R i x) : HRing _) = 0 := by
    refine eq_zero_of_crossSum (finite_cohomology_cubes _ _) (finite_cohomology_cubes _ _)
      fun p q u v ↦ ?_
    rw [crossSum_hcls]
    by_cases hi : i = p + q
    · subst hi
      rw [evalRing_cls_hcls, dualEquiv_pull]
      exact hx _ (Submodule.subset_span ⟨a, b, p, q, u, v, ha, hb, rfl,
        (bidegreeClass_mul c u v).symm⟩)
    · exact evalRing_cls_hcls_ne hi _ _
  rw [← cls_apply_same i (pull (pairUnion a b c) R i x), h1]
  rfl

/-- The dimension of `H_i(C_d(n)/𝔖_n; 𝔽₂)`. -/
theorem finrank_homology_cubes (k n i : ℕ) :
    finrank F (HomologyGroup (UnorderedCubes (Fin (k + 1)) n) i) =
      Nat.card (IndexMonomial k n i) := by
  rw [← finrank_eq_homology, ← finrank_unorderedEuclidean]
  exact (LinearEquiv.ofBijective (pull (unorderedCubesEquiv (k + 1) n).toFun R i).hom
    ⟨pull_homotopyEquiv_injective _ i, pull_homotopyEquiv_surjective _ i⟩).finrank_eq.symm

instance finite_homology_cubes (d n i : ℕ) :
    Module.Finite F (HomologyGroup (UnorderedCubes (Fin d) n) i) :=
  (finite_iff_homology i).1 (finite_cohomology_cubes d n i)

/-- **The indecomposable quotient**: for `n ≥ 2` the codimension of the space of the decomposable
classes is at most the number of the sequences. -/
theorem finrank_le_decomposables_add (hn : 2 ≤ n) (i : ℕ) :
    finrank F (HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i) ≤
      finrank F (decomposables k n i) + Nat.card (SequenceOf (k + 1) n i) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  let e : H (UnorderedEuclidean (k + 2) (N + 1)) i ≃ₗ[F]
      H (UnorderedCubes (Fin (k + 2)) (N + 1)) i :=
    LinearEquiv.ofBijective (pull (unorderedCubesEquiv (k + 2) (N + 1)).toFun R i).hom
      ⟨pull_homotopyEquiv_injective _ i, pull_homotopyEquiv_surjective _ i⟩
  let f := ((dualEquiv (UnorderedCubes (Fin (k + 2)) (N + 1)) i).symm.trans e.symm)
  have h1 : (decomposables k (N + 1) i).dualAnnihilator.map f.toLinearMap ≤
      jointKernel (k + 1) N i := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine mem_jointKernel.2 fun c ↦ ?_
    refine pull_spherePairAt_eq_zero (cut_add c) (leftPole (k + 1)) ?_
    have h2 : pull (unorderedCubesEquiv (k + 2) (N + 1)).toFun R i (f φ) =
      (dualEquiv (UnorderedCubes (Fin (k + 2)) (N + 1)) i).symm φ := e.apply_symm_apply _
    refine (congrArg _ h2).trans (pull_pairUnion_eq_zero (Nat.le_add_left _ _) (by omega)
      (cut_add c) _ fun w hw ↦ ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact (Submodule.mem_dualAnnihilator φ).1 hφ w hw
  have h3 := Submodule.finrank_mono h1
  rw [LinearEquiv.finrank_map_eq] at h3
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (decomposables k (N + 1) i)
  have h5 := h3.trans (finrank_jointKernel_le (k := k + 1) (N := N) (by omega) i)
  omega

/-- For `n = 1` the dimension is at most the number of the sequences. -/
theorem finrank_homology_one_le (k i : ℕ) :
    finrank F (HomologyGroup (UnorderedCubes (Fin (k + 1)) 1) i) ≤ Nat.card (SequenceOf k 1 i) := by
  rw [finrank_homology_cubes]
  let f (I : SequenceOf k 1 i) : IndexMonomial k 1 i := ⟨{I.1}, by simpa using I.2.1,
    by simpa using I.2.2⟩
  refine Nat.card_le_card_of_surjective f fun ⟨s, h1, h2⟩ ↦ ?_
  have h3 : s.card = 1 := by
    have h4 : s.card ≤ 1 := by
      have := Multiset.card_nsmul_le_sum (s := s.map fun I ↦ 2 ^ I.1.length) (a := 1) (by
        simp only [Multiset.mem_map]
        rintro _ ⟨I, -, rfl⟩
        exact Nat.one_le_two_pow)
      simpa [h1] using this
    refine le_antisymm h4 (Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_)
    rw [Multiset.card_eq_zero.1 h0] at h1
    exact absurd h1 (by simp)
  obtain ⟨I, rfl⟩ := Multiset.card_eq_one.1 h3
  exact ⟨⟨I, by simpa using h1, by simpa using h2⟩, rfl⟩

/-- A subspace `D` of codimension at most the number of the elements of `J` is a direct summand up
to the span of a family of vectors indexed by `J`. -/
theorem exists_family_sup_span_eq_top {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite J] (D : Submodule K V)
    (h : finrank K V ≤ finrank K D + Nat.card J) :
    ∃ v : J → V, D ⊔ Submodule.span K (Set.range v) = ⊤ := by
  have := Fintype.ofFinite J
  have h1 := D.finrank_quotient_add_finrank
  have h2 : Fintype.card (Fin (finrank K (V ⧸ D))) ≤ Fintype.card J := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h2
  let β := finBasis K (V ⧸ D)
  choose g hg using fun j ↦ D.mkQ_surjective (β j)
  refine ⟨Function.extend e g 0, (Submodule.map_mkQ_eq_top _ _).1 (top_unique ?_)⟩
  rw [← β.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨g j, Submodule.subset_span ⟨e j, e.injective.extend_apply _ _ _⟩, hg j⟩

/-- **Indecomposable classes.** For `n ≥ 1` there are classes in `H_i(C_d(n)/𝔖_n; 𝔽₂)`, indexed by
the sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d - 1` with `2 ^ s = n` and `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s = i`,
which generate this group together with the decomposable classes. -/
theorem exists_indecomposables (hn : 1 ≤ n) (i : ℕ) :
    ∃ v : SequenceOf (k + 1) n i → HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i,
      decomposables k n i ⊔ Submodule.span F (Set.range v) = ⊤ := by
  refine exists_family_sup_span_eq_top _ ?_
  rcases hn.eq_or_lt with rfl | hn
  · exact (finrank_homology_one_le (k + 1) i).trans (Nat.le_add_left _ _)
  · exact finrank_le_decomposables_add hn i

end TopComb.ConfigurationProducts

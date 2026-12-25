module

public import TopComb.GenusLocalization.LocalContributions
public import TopComb.GenusLocalization.NormalEuler
public import TopComb.StageLocalization.Submanifold

/-!
# The sum of the contributions in a component of the fixed set of an element

Let `z` be an element of finite order of the circle, let `N` be a component of the fixed set of
`w = z²` in a closed manifold `M`, such that the tangent bundle of the complement of a point is
stably trivial. The coefficients of `u⁻ʲ`, `j > 0`, of the contributions at `z eᵘ` of the components
of the fixed set of the circle that lie in `N` add up to zero.

* `TopComb.GenusLocalization.normalSign_mul_neg_one_pow`: the product of the sign of a component
  with the sign of the restriction of the local class;
* `TopComb.GenusLocalization.map_localClass_restrict`: the restriction of the local class of `N`;
* `TopComb.GenusLocalization.sum_localCoeff_eq_zero`: the vanishing of the sum.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns ComplexProjectionBundle

/-- The sign `δ` of a component and the sign of the restriction of the local class have the product
`∏ ε_i^{r_i}`. -/
theorem normalSign_mul_neg_one_pow (z : Circle) {m : ℕ} (r : Fin m → ℕ) :
    normalSign z r * (-1) ^ (∑ i : Fin m,
      if (((z ^ 2) ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then r i else 0) =
        ∏ i : Fin m, signOf z (i + 1) ^ r i := by
  classical
  rw [normalSign, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [← mul_pow, mul_right_comm, neg_one_mul, neg_neg, one_mul]
  · rw [pow_zero, mul_one, one_mul]

/-- Every class of the degree `2n` in the even cohomology is given by one of `H^{2n}`. -/
theorem exists_evenClass_eq {K : Type} [CommRing K] {X : TopCat.{0}} {i : ℕ}
    {x : EvenCohomology K X} (h : x ∈ evenDegree K X i) :
    ∃ a : CohomologyGroup K X (2 * i), evenClass (even_two_mul i) a = x := h

/-- The product over all weights is the product of the Euler class for the weights `i` with
`wⁱ = 1` and of the factors for the others. -/
theorem fixedStageEuler_mul_prod {n m : ℕ} {F : Type} [TopologicalSpace F] [MulAction Circle F]
    (hF : ∀ (g : Circle) (x : F), g • x = x) (S : CircleBundle F n) {r : Fin m → ℕ}
    (hr : ∀ i : Fin m, (S.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r i)) (N : ℕ)
    (w : Circle) [DecidablePred fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1] :
    fixedStageEuler hF S hr N w * ∏ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1},
      WeightModel.eulerFactor hF (fun i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1} ↦ hr i) N ℂ
        (fun i ↦ ((i : Fin m) : ℕ) + 1) i =
          ∏ i, WeightModel.eulerFactor hF hr N ℂ (fun i ↦ (i : ℕ) + 1) i := by
  classical
  let g (i : Fin m) := WeightModel.eulerFactor hF hr N ℂ (fun i ↦ (i : ℕ) + 1) i
  let g₁ (i : Fin m) := if w ^ ((i : ℕ) + 1) = 1 then g i else 1
  have h₁ : ∏ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}, g₁ i = 1 :=
    Finset.prod_eq_one fun i _ ↦ ite_eq_right i.2
  have h₂ : ∏ i : {i : Fin m // ¬ w ^ ((i : ℕ) + 1) ≠ 1}, g₁ i =
      ∏ i : {i : Fin m // ¬ w ^ ((i : ℕ) + 1) ≠ 1}, g i :=
    Finset.prod_congr rfl fun i _ ↦ ite_eq_left (not_not.1 i.2)
  have h₃ : fixedStageEuler hF S hr N w = ∏ i, g₁ i := by
    rw [fixedStageEuler]
  have h₄ := Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1) g₁
  have h₅ := Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1) g
  rw [h₁, one_mul, h₂] at h₄
  rw [h₃, ← h₄, mul_comm]
  exact h₅

/-- The weights `i` with `wⁱ = 1` and those with `wⁱ ≠ 1` make up all weights. -/
theorem fixedPartRank_add {m : ℕ} (r : Fin m → ℕ) (w : Circle)
    [DecidablePred fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1] :
    fixedPartRank r w + ∑ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}, r i = ∑ i, r i := by
  classical
  let g (i : Fin m) := if w ^ ((i : ℕ) + 1) = 1 then r i else 0
  have h₁ : ∑ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}, g i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right i.2
  have h₂ : ∑ i : {i : Fin m // ¬ w ^ ((i : ℕ) + 1) ≠ 1}, g i =
      ∑ i : {i : Fin m // ¬ w ^ ((i : ℕ) + 1) ≠ 1}, r i :=
    Finset.sum_congr rfl fun i _ ↦ ite_eq_left (not_not.1 i.2)
  have h₃ : fixedPartRank r w = ∑ i, g i := by
    rw [fixedPartRank]
  have h₄ := Fintype.sum_subtype_add_sum_subtype (fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1) g
  have h₅ := Fintype.sum_subtype_add_sum_subtype (fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1) r
  rw [h₁, zero_add, h₂] at h₄
  rw [h₃, ← h₄, add_comm]
  exact h₅

section Restrict

variable {n : ℕ} {M : Type} [TopologicalSpace M] [MulAction Circle M] {E : CircleBundle M n}

/-- **The restriction of the local class** of a subspace `A` to a set `B ⊆ A` of fixed points. -/
theorem map_localClass_restrict (J : RealStructure E) {A : Type} [TopologicalSpace A]
    [MulAction Circle A] [ConnectedSpace A] (f : C(A, M))
    (hf : ∀ (g : Circle) x, f (g • x) = g • f x) {w : Circle} (hw : ∀ x : A, w • x = x)
    {B : SubMulAction Circle M} [ConnectedSpace B] (hB : ∀ (g : Circle) (x : B), g • x = x)
    (ι : C(B, A)) (hι : ∀ (g : Circle) x, ι (g • x) = g • ι x) (hfι : ∀ x, f (ι x) = x) (N : ℕ)
    {m : ℕ} (hm : ∀ i, |E.weight i| ≤ m) {r : Fin m → ℕ}
    (hr : ∀ i : Fin m, ((E.restrict B).weightPart hB ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r i)) :
    PowerSeries.map (evenMap (TopCat.ofHom (stageMap (ScalarSphere N) ι hι))).toRingHom
      ((E.pullback f hf).localClass w hw N) =
        (-1) ^ (∑ i : Fin m, if ((w ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then r i else 0) *
          PowerSeries.map (CircleBundle.stageEval hB N) ((E.restrict B).liftedClass hB w m) := by
  have key : (E.pullback f hf).pullback ι hι = E.restrict B := by
    have h (g : C(B, M)) (hg : ∀ (c : Circle) x, g (c • x) = c • g x) (hg' : g = subInclusion B) :
        E.pullback g hg = E.restrict B := by
      subst hg'
      rfl
    exact h (f.comp ι) (fun c x ↦ (congrArg f (hι c x)).trans (hf c _)) (ContinuousMap.ext hfι)
  revert hr
  rw [← key]
  exact fun hr ↦ (J.pullback f hf).map_localClass hw hB ι hι N hm hr

end Restrict

section Sum

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M] {E : CircleBundle M n} {EA : Type}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type}
  [TopologicalSpace HC] {I₁ : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [ConnectedSpace M] [ContinuousSMul Circle M]
  [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M] {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
  (hfr : HasFraming IM U V V') (hd : 3 ≤ finrank ℝ EM) {f : C(A, M)} (hf : IsEmbedding f)
  (hfs : ∀ (g : Circle) x, f (g • x) = g • f x)
  (T : TangentModel IM E) [IsManifold IA ∞ A]
  {ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A} {φ : ξ.Total → M}
  (hφ : IsInvariantTube Circle IA IM f φ) (hcl : IsClosed (range f)) {z : Circle}
  (hw : ∀ x, z ^ 2 • f x = f x) (hwA : ∀ x : A, z ^ 2 • x = x)
  (hξ : ∀ x (v : ξ.Fiber x), z ^ 2 • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩ → v = 0)
  [PathConnectedSpace A] [LocallyPathConnectedSpace A]
  (hA : (∀ y : M, z ^ 2 • y = y) → Surjective f) (hz : IsOfFinOrder z)
  {q m : ℕ} (hq : finrank ℝ EM = 2 * q) (hm : ∀ l, |E.weight l| ≤ m) {J : Type} [Fintype J]
  {B : J → SubMulAction Circle M} [∀ j, PathConnectedSpace (B j)] {τ : ∀ j, EquivariantTube M (B j)}
  (hB : ∀ j (g : Circle) (x : B j), g • x = x)
  (W : ∀ j, WeightModel (τ j) (fun i : Fin m ↦ (i : ℕ) + 1) fun i ↦
    ((E.restrict (B j)).weightPart (hB j) ((i : ℕ) + 1 : ℕ)).bundle) {r : J → Fin m → ℕ}
  (hr : ∀ j (i : Fin m), ((E.restrict (B j)).weightPart (hB j)
    ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r j i))
  (hdis : Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed))
  (hfix : fixedPoints Circle M ⊆ ⋃ j, range (τ j).embed) (hcore : ∀ j x, (τ j).core x = x)
  {k : J → ℕ} (hk : ∀ j, 2 * k j + 2 * ∑ i, r j i = finrank ℝ EM)
  (ε : CohomologyGroup ℂ (TopCat.of M) (finrank ℝ EM) →ₗ[ℂ] ℂ)
  (hlow : ∀ j i, k j < i → ∀ a ∈ evenDegree ℂ (TopCat.of (B j)) i, a = 0)
  (hn : ∀ j, ∃ i, r j i ≠ 0) (t : ∀ j, EvenCohomology ℂ (TopCat.of (B j)))
  (ht : ∀ j, gradedHom (evenDegree ℂ (TopCat.of (B j))) (t j) =
    tangentSeries ((E.restrict (B j)).weightPart (hB j) 0).bundle)
  (hP : ∀ j, (B j : Set M) ⊆ range f ∨ Disjoint (B j : Set M) (range f))

include hU hfr hd hf hfs T hφ hcl hw hwA hξ hA hz hq hm hdis hfix hcore ht hP in
/-- **The sum of the contributions in a component.** Let `A` be a component of the fixed set of
`w = z²`. The coefficients of `u⁻ˡ`, `l > 0`, of the contributions at `z eᵘ` of the components
`B_j ⊆ A` of the fixed set of the circle add up to zero. -/
theorem sum_localCoeff_eq_zero {l : ℕ} (hl : l ≠ 0) :
    open Classical in ∑ j : {j // (B j : Set M) ⊆ range f},
      (fixedComponent (hB j) (E.restrict (B j)) (W j) (hr j) (hk j) ε (hlow j) (hn j)
        (t j)).localCoeff (fun i : Fin m ↦ signOf z ((i : ℕ) + 1))
        (rootFactor m (z ^ 2)) l = 0 := by
  classical
  let κ := {j // (B j : Set M) ⊆ range f}
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · exact Fintype.sum_empty _
  -- the inclusions
  choose ι₀ hι₀ using fun (j : κ) (x : B j) ↦ j.2 x.2
  let ι (j : κ) : C(B j, A) := ⟨ι₀ j, hf.continuous_iff.2
    (continuous_subtype_val.congr fun x ↦ (hι₀ j x).symm)⟩
  have hfι (j : κ) (x) : f (ι j x) = x := hι₀ j x
  have hι (j : κ) (g : Circle) (x) : ι j (g • x) = g • ι j x :=
    hf.injective (by rw [hfι, hfs, hfι]; rfl)
  -- the ranks
  have hM (g : Circle) : MDifferentiable IM IM (g • · : M → M) :=
    (contMDiff_const_smul (n := ∞) g).mdifferentiable (by simp)
  have hmodel (j : κ) := exists_weightModel_restricted T ξ hfs hφ hM hwA hξ (hB j) (ι j) (hι j)
    (hfι j) hm
  let D (j : κ) : NormalPart T ξ φ f (z ^ 2) m :=
    { carrier := B j
      trivial := hB j
      incl := ι j
      incl_smul := hι j
      apply_incl := hfι j
      model := (hmodel j).1.choose
      model_map := (hmodel j).1.choose_spec
      rank := r j
      hasRank := hr j
      finrank_eq := (hmodel j).2 (r j) (hr j) }
  have hDP (j : κ) : PathConnectedSpace (D j).carrier := inferInstanceAs (PathConnectedSpace (B j))
  let R := (D j₀).normalRank
  have hR (j : κ) : finrank ℝ ξ.Model = 2 * (D j).normalRank :=
    (D j).finrank_model (Classical.arbitrary (B j))
  have hRj (j : κ) : (D j).normalRank = R := by
    have h₁ := hR j
    have h₂ := hR j₀
    change _ = 2 * R at h₂
    omega
  have hRr (j : κ) : fixedPartRank (r j) (z ^ 2) + R = ∑ i, r j i := by
    rw [← hRj j]
    exact fixedPartRank_add (r j) (z ^ 2)
  have hdim (j : κ) : fixedDim (k j) (r j) (z ^ 2) + R = q := by
    have h₁ := hk j
    have h₂ := hRr j
    rw [fixedDim]
    omega
  by_cases hlq : l + R ≤ q
  swap
  · refine Finset.sum_eq_zero fun j _ ↦ localCoeff_eq_zero _ _ _ _ _ _ _ _ _ _ ?_ _
    have := hdim j
    omega
  -- the localization formula
  let σ := smoothTube ξ hφ hcl
  have hσ (j : κ) (x) : σ.core (ι j x) = (τ j).core x :=
    (smoothTube_core ξ hφ hcl _).trans ((hfι j x).trans (hcore j x).symm)
  have hP' (j : J) (hj : ¬ (B j : Set M) ⊆ range f) (x) : (τ j).core x ∉ range σ.core := by
    rintro ⟨y, hy⟩
    rw [hcore] at hy
    exact disjoint_left.1 ((hP j).resolve_left hj) x.2
      ⟨y, (smoothTube_core ξ hφ hcl y).symm.trans hy⟩
  obtain ⟨N, hN⟩ := exists_sum_submanifold_eq_zero τ hdis hfix σ (fun j ↦ (B j : Set M) ⊆ range f)
    ι hι hσ hP' (finrank ℝ EM)
  obtain ⟨s, hs⟩ := exists_normalClass hU hfr hd hf hφ hcl hw hwA hξ hA hz hq hm D
    ((hR j₀).trans rfl : _ = 2 * R) N
  let z₀ : ScalarSphere N := Classical.arbitrary _
  -- the class of `A`
  obtain ⟨β, hβ⟩ := (E.pullback f hfs).coeff_localClass_mem (z ^ 2) hwA N (q - R - l)
  obtain ⟨u, hu⟩ : ∃ u : CohomologyGroup ℂ (TopCat.of (MilnorJoin.Base Circle)) (2 * l),
      evenClass (even_two_mul l) u = ((2⁻¹ : ℂ) • evenClass even_two (chernGenerator ℂ)) ^ l := by
    have h := SetLike.pow_mem_graded (A := evenDegree ℂ (TopCat.of (MilnorJoin.Base Circle))) l
      (Submodule.smul_mem _ (2⁻¹ : ℂ) (⟨chernGenerator ℂ, rfl⟩ :
        evenClass even_two (chernGenerator ℂ) ∈ evenDegree ℂ _ 1))
    rwa [smul_eq_mul, mul_one] at h
  choose e he using fun j : κ ↦ fixedStageEuler_mem (hB j) (E.restrict (B j)) (hr j) N (z ^ 2)
  have hG (j : κ) := hasRank_stageBundle (hB j) (hr j) (fun i ↦ (i : ℕ) + 1) N
  choose b hb hbt using fun j : κ ↦ exists_localCoeff_eq (hB j) (E.restrict (B j)) (W j) (hr j)
    (hk j) ε (hlow j) (hn j) (t j) N (z ^ 2) (ht j) (hG j) z₀ (j := l)
      (by have := hdim j; omega)
  let δ (j : κ) : ℂ := (-1) ^ (∑ i : Fin m,
    if (((z ^ 2) ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then r j i else 0)
  have key := hN ℂ (fun _ h a ↦ eq_zero_of_finrank_lt IM h a) N le_rfl ε z₀ s
    (fun j ↦ (W j).thom (hB j) N (hG j) ℂ) e (fun j ↦ normalSign z (r j))
    (fun j ↦ normalSign_mul_self _ _) (fun j ↦ by rw [← hRr j]; ring) (fun j ↦ ?_)
    (m := 2 * (q - R)) (by omega) (p := fun j ↦ 2 * k j) (fun j ↦ by
      have := hdim j
      rw [fixedDim] at this
      omega) (fun j ↦ hk j) (i := 2 * (q - R - l)) (q := 2 * l) (by omega) (by omega) β u
    (fun j ↦ δ j • b j) (fun j ↦ ?_)
  · refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) key
    rw [map_smul, smul_eq_mul, ← mul_assoc, normalSign_mul_neg_one_pow]
    exact hbt j _
  · -- the Euler classes
    refine evenClass_injective (even_two_mul _) ?_
    refine ((W j).evenClass_euler_thom (hB j) (hr j) N ℂ).trans ?_
    have h₁ : evenClass (even_two_mul R) (pull (stageMap (ScalarSphere N) (ι j) (hι j)) (2 * R)
        (Tube.euler s)) = normalSign z (r j) • _ := hs j
    rw [map_smul, ← evenClass_mul (even_two_mul _) (even_two_mul R), h₁, he, mul_smul_comm,
      smul_smul, normalSign_mul_self, one_smul]
    exact (fixedStageEuler_mul_prod (hB j) (E.restrict (B j)) (hr j) N (z ^ 2)).symm
  · -- the classes on the components
    refine evenClass_injective (even_two_mul _) ?_
    rw [← evenClass_mul (even_two_mul _) (even_two_mul _), he, map_smul, smul_mul_assoc, hb,
      ← evenMap_evenClass, ← evenClass_mul (even_two_mul _) (even_two_mul _), map_mul, hβ]
    have h₁ := congrArg (PowerSeries.coeff (q - R - l)) (map_localClass_restrict T.toRealStructure f
      hfs hwA (hB j) (ι j) (hι j) (hfι j) N hm (hr j))
    have h₂ : ((-1) ^ (∑ i : Fin m, if (((z ^ 2) ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then
        r j i else 0) : PowerSeries (EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) (B j))))) =
          PowerSeries.C (algebraMap ℂ _ (δ j)) := by
      rw [map_pow, map_pow, map_neg, map_neg, map_one, map_one]
    rw [h₂, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_map] at h₁
    have h₃ : fixedDim (k j) (r j) (z ^ 2) - l = q - R - l := by
      have := hdim j
      omega
    rw [h₃]
    refine (Algebra.smul_def _ _).trans ((mul_assoc _ _ _).symm.trans
      (congrArg₂ (· * ·) h₁.symm ?_))
    have h₄ := stageProj_comp_stageMap (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N)
      (ι j) (hι j)
    have h₅ := (congrArg (evenClass (even_two_mul l)) (pull_comp
      (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) A)
        (stageMap (ScalarSphere N) (ι j) (hι j)) _ u)).symm.trans
          (congrArg (fun g ↦ evenClass (even_two_mul l) (pull g (2 * l) u)) h₄)
    refine Eq.trans ?_ ((evenMap_evenClass _ _ _).trans h₅).symm
    refine Eq.trans ?_ (evenMap_evenClass (TopCat.ofHom (stageProj (ScalarSphere.toJoin N)
      (ScalarSphere.toJoin_smul N) (B j))) (even_two_mul l) u)
    rw [hu, map_pow, map_smul, evenMap_evenClass]
    rfl

end Sum

end TopComb.GenusLocalization

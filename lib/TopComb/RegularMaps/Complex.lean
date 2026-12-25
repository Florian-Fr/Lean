module

public import TopComb.RegularMaps.AffineIndependenceOver
public import TopComb.RegularMaps.BinaryDigits
public import TopComb.RegularMaps.BoundComparison
public import TopComb.RegularMaps.DimensionBounds
public import TopComb.WreathSquare.TowerDoubles
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex regular and complex skew maps

* `RegularMaps.IsComplexRegular k f`: the map `f : X → W` to a complex vector space is continuous
  and takes any `k` distinct points to vectors that are linearly independent over `ℂ`;
* `RegularMaps.IsComplexSkew l f`: the map `f : E → W` between complex vector spaces is
  continuously differentiable over `ℂ`, and for distinct points `y₁, …, y_l` the relations
  `∑ aᵢ = 0` and `∑ (aᵢ f(yᵢ) + df_{yᵢ}(vᵢ)) = 0` with complex coefficients hold only for `aᵢ = 0`,
  `vᵢ = 0`. For `l ≥ 1` this is the affine independence of the tangent spaces
  (`RegularMaps.isComplexSkew_iff`), and `RegularMaps.IsComplexSkewEmbedding` is the notion for
  smooth complex embeddings.

Let `c = 2^t + e` with `0 ≤ e < 2^t`, and write `α(k)` for the sum of the binary digits of `k` and
`ε(k) = k mod 2`.

* `RegularMaps.le_finrank_of_isComplexRegular`: a complex `k`-regular map from a real vector space
  of dimension at least `2c - 1` to `ℂ^N` needs `N ≥ (c - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k`;
* `RegularMaps.le_finrank_of_isComplexSkew`: a complex `l`-skew map `ℂ^c → ℂ^N` needs
  `N + 1 ≥ (c - 2e - 1) (l - α(l)) + (c + 1) l`.

This is Theorem 6.23 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350; the printed form is
`RegularMaps.not_isComplexRegular` and `RegularMaps.not_isComplexSkew`. If `f(p₁), …, f(p_k)` are
linearly independent over `ℂ`, then the real linear map `(v, w) ↦ ∑ (vⱼ + i wⱼ) f(pⱼ)` is injective,
so that a complex `k`-regular map gives a fibrewise injective map from two copies of a real bundle.
For `k = 2` the bound is attained (`RegularMaps.exists_isComplexRegular_two_iff`).
-/

@[expose] public section

noncomputable section

open Module
open TopComb.ProjectionBundle TopComb.WreathTower

namespace TopComb.RegularMaps

/-! ### The notions -/

section Definitions

/-- **Complex regular maps** (Definition 5.23 of arXiv:2004.12350). A continuous map to a complex
vector space is complex `k`-regular if it takes any `k` distinct points to vectors that are linearly
independent over `ℂ`. -/
def IsComplexRegular {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k : ℕ) (f : X → W) : Prop :=
  Continuous f ∧ ∀ x : Fin k → X, Function.Injective x → LinearIndependent ℂ (f ∘ x)

/-- **Complex skew maps.** A map `f`, continuously differentiable over `ℂ`, is complex `l`-skew if
for distinct points `y₁, …, y_l` the relations `∑ aᵢ = 0`, `∑ (aᵢ f(yᵢ) + df_{yᵢ}(vᵢ)) = 0` with
complex coefficients hold only for `aᵢ = 0`, `vᵢ = 0`. -/
def IsComplexSkew {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (l : ℕ) (f : E → W) : Prop :=
  ContDiff ℂ 1 f ∧ ∀ y : Fin l → E, Function.Injective y → ∀ (a : Fin l → ℂ) (v : Fin l → E),
    ∑ i, a i = 0 → ∑ i, (a i • f (y i) + fderiv ℂ f (y i) (v i)) = 0 → a = 0 ∧ v = 0

variable {X Y W W' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup W'] [NormedSpace ℂ W']

/-- Complex regular maps restrict along injective maps and compose with linear isomorphisms. -/
theorem IsComplexRegular.comp {k : ℕ} {f : X → W} (hf : IsComplexRegular k f) {g : Y → X}
    (hg : Continuous g) (hg' : Function.Injective g) (b : W ≃L[ℂ] W') :
    IsComplexRegular k (b ∘ f ∘ g) :=
  ⟨b.continuous.comp (hf.1.comp hg), fun x hx =>
    (hf.2 (g ∘ x) (hg'.comp hx)).map' b.toLinearEquiv.toLinearMap b.toLinearEquiv.ker⟩

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- Complex skew maps composed with linear isomorphisms. -/
theorem IsComplexSkew.comp_equiv {l : ℕ} {f : E → W} (hf : IsComplexSkew l f) (b : W ≃L[ℂ] W') :
    IsComplexSkew l (b ∘ f) := by
  refine ⟨b.contDiff.comp hf.1, fun y hy a v h1 h2 => ?_⟩
  refine hf.2 y hy a v h1 (b.injective ?_)
  rw [map_zero, ← h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_smul, b.comp_fderiv]; rfl

/-- A complex `k`-regular map is `k`-regular as a map between real vector spaces. -/
theorem IsComplexRegular.isRegular {M : Type*} [NormedAddCommGroup M] {k : ℕ} {f : M → W}
    (hf : IsComplexRegular k f) : IsRegular k f :=
  ⟨hf.1, fun x hx => (hf.2 x hx).restrict_scalars' ℝ⟩

/-- A complex `l`-skew map is `l`-skew as a map between real vector spaces. -/
theorem IsComplexSkew.isSkew {l : ℕ} {f : E → W} (hf : IsComplexSkew l f) : IsSkew l f := by
  refine ⟨hf.1.restrict_scalars ℝ, fun y hy a v h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := hf.2 y hy (fun i => (a i : ℂ)) v (by exact_mod_cast h1) (by
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [((hf.1.differentiable one_ne_zero) (y i)).fderiv_restrictScalars ℝ, Complex.coe_smul]
    rfl)
  exact ⟨funext fun i => Complex.ofReal_injective (congrFun h3 i), h4⟩

/-- The complex affine tangent space `f(y) + df_y(E)` of a map at the point `y`. -/
def complexTangentPlane (f : E → W) (y : E) : AffineSubspace ℂ W :=
  AffineSubspace.mk' (f y) (fderiv ℂ f y).range

/-- **Comparison with tangent spaces.** For `l ≥ 1` a map is complex `l`-skew if and only if it is
continuously differentiable over `ℂ`, and at any `l` distinct points the differentials are injective
and the complex affine tangent spaces are affinely independent. -/
theorem isComplexSkew_iff [FiniteDimensional ℂ W] {l : ℕ} (hl : 1 ≤ l) (f : E → W) :
    IsComplexSkew l f ↔ ContDiff ℂ 1 f ∧ ∀ y : Fin l → E, Function.Injective y →
      (∀ i, Function.Injective (fderiv ℂ f (y i))) ∧
        AffineIndependentOver ℂ fun i => complexTangentPlane f (y i) := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  refine and_congr_right fun _ => forall₂_congr fun y _ => ?_
  refine Iff.trans ?_ (and_congr_right fun _ => (affineIndependentOver_mk'_iff (f ∘ y) _).symm)
  constructor
  · intro h
    refine ⟨fun i => (injective_iff_map_eq_zero _).2 fun v hv => ?_, fun a s hs ha h2 => ?_⟩
    · have h3 := (h 0 (Pi.single i v) (by simp) (Finset.sum_eq_zero fun m _ => by
        rw [Pi.zero_apply, zero_smul, zero_add]
        rcases eq_or_ne m i with rfl | hm
        · rw [Pi.single_eq_same, hv]
        · rw [Pi.single_eq_of_ne hm, map_zero])).2
      simpa using congrFun h3 i
    · choose v hv using hs
      obtain ⟨h3, h4⟩ := h a v ha (by
        rw [← h2]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (hv i))
      refine ⟨h3, funext fun i => ?_⟩
      rw [← hv i, h4]
      exact map_zero _
  · rintro ⟨hinj, h⟩ a v h1 h2
    obtain ⟨h3, h4⟩ := h a (fun i => fderiv ℂ f (y i) (v i)) (fun i => ⟨v i, rfl⟩) h1 h2
    exact ⟨h3, funext fun i => hinj i ((congrFun h4 i).trans (map_zero _).symm)⟩

/-- **Complex skew embeddings** (Definition 5.24 of arXiv:2004.12350): topological embeddings that
are smooth over `ℂ` with injective differentials, such that the complex affine tangent spaces at any
`l` distinct points are affinely independent. -/
structure IsComplexSkewEmbedding (l : ℕ) (f : E → W) : Prop where
  /-- The map is smooth over `ℂ`. -/
  contDiff : ContDiff ℂ (⊤ : ℕ∞) f
  /-- The map is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f
  /-- The differentials are injective. -/
  injective_fderiv : ∀ x, Function.Injective (fderiv ℂ f x)
  /-- The tangent spaces are affinely independent. -/
  independent : ∀ y : Fin l → E, Function.Injective y →
    AffineIndependentOver ℂ fun i => complexTangentPlane f (y i)

/-- Complex skew embeddings are complex skew maps. -/
theorem IsComplexSkewEmbedding.isComplexSkew [FiniteDimensional ℂ W] {l : ℕ} (hl : 1 ≤ l)
    {f : E → W} (hf : IsComplexSkewEmbedding l f) : IsComplexSkew l f :=
  (isComplexSkew_iff hl f).2 ⟨hf.contDiff.of_le (by exact_mod_cast le_top), fun y hy =>
    ⟨fun i => hf.injective_fderiv (y i), hf.independent y hy⟩⟩

end Definitions

/-! ### Complex coordinates from pairs of real coordinates -/

section Pairs

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The numbers `1` and `i`. -/
def unitPair : Fin 2 → ℂ := ![1, Complex.I]

theorem eq_zero_of_sum_unitPair {a : Fin 2 → ℝ} (h : ∑ s, unitPair s * a s = 0) : a = 0 := by
  rw [Fin.sum_univ_two] at h
  have h1 : (a 0 : ℂ) + a 1 * Complex.I = 0 := by
    rw [← h]
    simp [unitPair, mul_comm]
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  funext s
  fin_cases s
  · simpa using h2
  · simpa using h3

/-- The real linear map `w ↦ ∑ θ w_{(s, j), j}`, `θ = 1, i` for `s = 0, 1`. -/
def pairSum (n : ℕ) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] :
    PiLp 2 (fun _ : Fin (2 * n) => PiLp 2 (fun _ : Fin n => U)) →L[ℝ] U :=
  letI : FiniteDimensional ℝ U := .complexToReal U
  LinearMap.toContinuousLinearMap
    { toFun w := ∑ s : Fin 2, ∑ j : Fin n, unitPair s • w (finProdFinEquiv (s, j)) j
      map_add' v w := by simp [Finset.sum_add_distrib]
      map_smul' r v := by
        simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }

theorem pairSum_apply {n : ℕ} [FiniteDimensional ℂ U]
    (w : PiLp 2 (fun _ : Fin (2 * n) => PiLp 2 (fun _ : Fin n => U))) :
    pairSum n U w = ∑ s : Fin 2, ∑ j : Fin n, unitPair s • w (finProdFinEquiv (s, j)) j := rfl

/-- **The criterion with complex coordinates.** Let `F` be a bundle with maps given by `l` points of
`M` such that `2n` copies of `F` have a nonzero dual class in a degree `≥ b`, and let
`g₁, …, g_n : M → U` be continuous functions to a complex vector space such that
`∑ᵢ ∑ⱼ Aᵢⱼ gⱼ(pᵢ) = 0` for distinct points `p₁, …, p_l` holds only for `A = 0`. Then
`2 dim U ≥ b + 2nl`. -/
theorem HasDualBundle.le_finrank_of_complex {M : Type} [NormedAddCommGroup M]
    [FiniteDimensional ℂ U] {n l b : ℕ} (h : HasDualBundle M (2 * n) l b)
    (g : C(M, PiLp 2 (fun _ : Fin n => U)))
    (hg : ∀ p : Fin l → M, Function.Injective p → ∀ A : Fin l → Fin n → ℂ,
      ∑ i, ∑ j, A i j • g (p i) j = 0 → A = 0) :
    b + 2 * n * l ≤ 2 * finrank ℂ U := by
  let : InnerProductSpace ℝ U := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ U := .complexToReal U
  obtain ⟨X, V, _, _, _, _, _, F, hr, hF, i, hi, h0⟩ := h
  obtain ⟨Ψ, hΨ⟩ := hF _ g
  rw [← finrank_real_of_complex]
  by_contra! hlt
  refine h0 ((hr.copies (2 * n)).dualSW_eq_zero_of_injective
    ⟨fun x => (pairSum n U).comp (copiesOp (2 * n) (Ψ ((0, 1), x))),
      continuous_const.clm_comp (continuous_copiesOp (2 * n)
        (Ψ.comp ⟨fun x => ((0, 1), x), by fun_prop⟩))⟩ (fun x v hv hv0 => ?_) (by omega))
  obtain ⟨p, a, hp, -, ha, hs⟩ := hΨ 0 1 x one_pos
  have hv' := mem_fiber_copies.1 hv
  have h1 := hg p hp
    (fun i j => ∑ s : Fin 2, unitPair s * (a (v (finProdFinEquiv (s, j))) i : ℂ)) (by
      refine Eq.trans ?_ hv0
      change _ = ∑ s : Fin 2, ∑ j : Fin n, unitPair s •
        (Ψ ((0, 1), x) (v (finProdFinEquiv (s, j)))) j
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hs _ (hv' _), Finset.sum_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        Finset.smul_sum, mul_smul, Complex.coe_smul]
      exact Finset.sum_comm)
  refine PiLp.ext fun q => ha _ (hv' q) (funext fun i => ?_)
  obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  exact congrFun (eq_zero_of_sum_unitPair (a := fun s => a (v (finProdFinEquiv (s, j))) i)
    (congrFun (congrFun h1 i) j)) s

end Pairs

/-! ### Bundles for complex maps -/

variable {c t e : ℕ}

/-- The lower bound for the degree of a nonzero dual class of two copies of a bundle for `k` points
of `ℝ^{2c-1}`; compare Corollary 6.22 of arXiv:2004.12350. -/
theorem hasDualBundle_two (hd : c = 2 ^ t + e) (he : e < 2 ^ t) (k : ℕ) :
    HasDualBundle (EuclideanSpace ℝ (Fin (2 * c - 1))) (2 * 1) k
      (2 * ((c - e - 1) * (k - (Nat.digits 2 k).sum) +
        e * ((Nat.digits 2 k).sum - k % 2))) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h1 : ∀ m, HasDualBundle (EuclideanSpace ℝ (Fin (2 * n + 1))) (2 * 1) (2 ^ m)
      (2 * (n * (2 ^ m - 1) - 2 * (2 ^ (m - 1) - 1) * e)) := fun m => by
    obtain ⟨a, ha, -, h0⟩ := exists_dualSW_two_copies_bundle_ne_zero hd he m
    refine ⟨WreathTower (2 * n) m, Ambient (2 * n) m, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, bundle (2 * n) m, hasRank_bundle (2 * n) m,
      hasPointMaps_bundle (2 * n) m, ⟨a, le_trans (le_of_eq ?_) ha, h0⟩⟩
    rw [topDegree, Nat.mul_sub]
    ring_nf
  have h2 := HasDualBundle.list_sum h1 k.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices, List.sum_map_mul_left] at h2
  refine h2.mono (Nat.mul_le_mul_left 2 ?_)
  rw [show n + 1 - e - 1 = n - e by omega]
  exact le_sum_regular (by omega) k

/-- The lower bound for the degree of a nonzero dual class of `2 (c + 1)` copies of a bundle for `l`
points of `ℝ^{2c-1}`; compare Corollary 6.22 of arXiv:2004.12350. -/
theorem hasDualBundle_two_mul (hd : c = 2 ^ t + e) (he : e < 2 ^ t) (l : ℕ) :
    HasDualBundle (EuclideanSpace ℝ (Fin (2 * c - 1))) (2 * (c + 1)) l
      (2 * ((c - 2 * e - 1) * (l - (Nat.digits 2 l).sum))) := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h1 : ∀ m, HasDualBundle (EuclideanSpace ℝ (Fin (2 * n + 1))) (2 * (n + 1 + 1)) (2 ^ m)
      (2 * (n * (2 ^ m - 1) - 2 * (2 ^ m - 1) * e)) := fun m => by
    obtain ⟨a, ha, -, h0⟩ := exists_dualSW_two_mul_copies_bundle_ne_zero hd he m
    refine ⟨WreathTower (2 * n) m, Ambient (2 * n) m, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, bundle (2 * n) m, hasRank_bundle (2 * n) m,
      hasPointMaps_bundle (2 * n) m, ⟨a, le_trans (le_of_eq ?_) ha, h0⟩⟩
    rw [topDegree, Nat.mul_sub]
    ring_nf
  have h2 := HasDualBundle.list_sum h1 l.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices, List.sum_map_mul_left] at h2
  refine h2.mono (Nat.mul_le_mul_left 2 ?_)
  rw [show n + 1 - 2 * e - 1 = n - 2 * e by omega]
  exact le_sum_skew n e l

/-! ### The bounds -/

/-- A real vector space of dimension at least `n` contains `ℝⁿ`. -/
theorem exists_injective_of_le_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hn : n ≤ finrank ℝ E) : ∃ g : EuclideanSpace ℝ (Fin n) →L[ℝ] E, Function.Injective g := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hn
  refine ⟨LinearMap.toContinuousLinearMap
    ((Fintype.linearCombination ℝ v) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap), ?_⟩
  exact (linearIndependent_iff_injective_fintypeLinearCombination.1 hv).comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective

/-- **The dimension of complex regular maps.** Let `E` be a real vector space of dimension at least
`2c - 1`, `c = 2^t + e` with `e < 2^t`. If there is a complex `k`-regular map `E → W`, then
`dim_ℂ W ≥ (c - e - 1) (k - α(k)) + e (α(k) - ε(k)) + k`, where `α(k)` is the sum of the binary
digits of `k` and `ε(k) = k mod 2`. This is Theorem 6.23 (i) of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350. -/
theorem le_finrank_of_isComplexRegular {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (hE : 2 * c - 1 ≤ finrank ℝ E) (hd : c = 2 ^ t + e) (he : e < 2 ^ t) {k : ℕ} {f : E → W}
    (hf : IsComplexRegular k f) :
    (c - e - 1) * (k - (Nat.digits 2 k).sum) + e * ((Nat.digits 2 k).sum - k % 2) + k ≤
      finrank ℂ W := by
  obtain ⟨ι, hι⟩ := exists_injective_of_le_finrank hE
  have h1 := hf.comp ι.continuous hι (ContinuousLinearEquiv.ofFinrankEq
    (F := EuclideanSpace ℂ (Fin (finrank ℂ W))) finrank_euclideanSpace_fin.symm)
  have h2 := (hasDualBundle_two hd he k).le_finrank_of_complex
    ⟨fun p => WithLp.toLp 2 fun _ => _, (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => h1.1)⟩ fun p hp A hA => by
        funext i j
        obtain rfl := Subsingleton.elim j 0
        exact Fintype.linearIndependent_iff.1 (h1.2 p hp) (fun i => A i 0) (by simpa using hA) i
  rw [finrank_euclideanSpace_fin] at h2
  omega

/-- The functions `p ↦ (1, f(p))` and `p ↦ (0, df_p(B_s))` with values in `ℂ ⊕ W`. -/
def complexJet {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {f : E → W} (hf : ContDiff ℂ 1 f) (B : Fin c → E) :
    C(E, PiLp 2 (fun _ : Fin (c + 1) => WithLp 2 (ℂ × W))) where
  toFun p := WithLp.toLp 2 (Fin.cons (WithLp.toLp 2 (1, f p)) fun s =>
    WithLp.toLp 2 (0, fderiv ℂ f p (B s)))
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    induction i using Fin.cases with
    | zero => exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk hf.continuous)
    | succ s => exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- **The dimension of complex skew maps.** Let `E` be a complex vector space of dimension
`c = 2^t + e` with `e < 2^t`. If there is a complex `l`-skew map `E → W`, then
`dim_ℂ W + 1 ≥ (c - 2e - 1) (l - α(l)) + (c + 1) l`, where `α(l)` is the sum of the binary digits of
`l`. This is Theorem 6.23 (ii) of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. -/
theorem le_finrank_of_isComplexSkew {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (hE : finrank ℂ E = c) (hd : c = 2 ^ t + e) (he : e < 2 ^ t) {l : ℕ} {f : E → W}
    (hf : IsComplexSkew l f) :
    (c - 2 * e - 1) * (l - (Nat.digits 2 l).sum) + (c + 1) * l ≤ finrank ℂ W + 1 := by
  obtain ⟨ι, hι⟩ := exists_injective_of_le_finrank (E := E) (n := 2 * c - 1)
    (by rw [finrank_real_of_complex, hE]; omega)
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; omega)
  let B : Basis (Fin c) ℂ E := finBasisOfFinrankEq ℂ E hE
  let b := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℂ)
    (F := EuclideanSpace ℂ (Fin (finrank ℂ W))) finrank_euclideanSpace_fin.symm
  have hf := hf.comp_equiv b
  set f' := b ∘ f
  let g := (complexJet hf.1 B).comp ⟨ι, ι.continuous⟩
  have h2 := (hasDualBundle_two_mul hd he l).le_finrank_of_complex g fun p hp A hA => by
    have h3 : ∀ i, ∑ j, A i j • g (p i) j = WithLp.toLp 2 (A i 0, A i 0 • f' (ι (p i)) +
        fderiv ℂ f' (ι (p i)) (∑ s, A i s.succ • B s)) := fun i => by
      have h4 : ∀ s : Fin c, g (p i) s.succ =
          WithLp.toLp 2 (0, fderiv ℂ f' (ι (p i)) (B s)) := fun _ => rfl
      have h5 : g (p i) 0 = WithLp.toLp 2 (1, f' (ι (p i))) := rfl
      rw [Fin.sum_univ_succ, h5]
      simp only [h4]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    simp only [h3] at hA
    obtain ⟨h4, h5⟩ := hf.2 (ι ∘ p) (hι.comp hp) (fun i => A i 0)
      (fun i => ∑ s, A i s.succ • B s) (by
        simpa using congrArg (WithLp.fstL 2 ℂ ℂ _) hA) (by
        simpa using congrArg (WithLp.sndL 2 ℂ ℂ _) hA)
    funext i j
    induction j using Fin.cases with
    | zero => exact congrFun h4 i
    | succ s => exact Fintype.linearIndependent_iff.1 B.linearIndependent _ (congrFun h5 i) s
  have h6 : finrank ℂ (WithLp 2 (ℂ × EuclideanSpace ℂ (Fin (finrank ℂ W)))) = finrank ℂ W + 1 := by
    rw [(WithLp.linearEquiv 2 ℂ (ℂ × _)).finrank_eq, finrank_prod, finrank_self,
      finrank_euclideanSpace_fin, add_comm]
  rw [h6, mul_assoc] at h2
  omega

/-! ### The printed form -/

section Printed

variable {N k l : ℕ}

/-- **Theorem 6.23 (i)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. Let
`c = 2^t + e`, `t ≥ 1`, `0 ≤ e < 2^t` and `k ≥ 1`. There is no complex `k`-regular map
`ℝ^{2c-1} → ℂ^N` if `N ≤ (c - 1 - e) (k - α(k)) + e (α(k) - ε(k)) + k - 1`. -/
theorem not_isComplexRegular (_ht : 1 ≤ t) (he : e < 2 ^ t) (hd : c = 2 ^ t + e) (hk : 1 ≤ k)
    (hN : N ≤ (c - 1 - e) * (k - (Nat.digits 2 k).sum) +
      e * ((Nat.digits 2 k).sum - k % 2) + k - 1) :
    ¬∃ f : EuclideanSpace ℝ (Fin (2 * c - 1)) → EuclideanSpace ℂ (Fin N),
      IsComplexRegular k f := by
  rintro ⟨f, hf⟩
  have h := le_finrank_of_isComplexRegular finrank_euclideanSpace_fin.ge hd he hf
  rw [finrank_euclideanSpace_fin, Nat.sub_right_comm] at h
  omega

/-- **Theorem 6.23 (ii)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
continuously differentiable maps. Let `c = 2^t + e`, `t ≥ 1`, `0 ≤ e < 2^t` and `l ≥ 1`. There is no
complex `l`-skew map `ℂ^c → ℂ^N` if `N ≤ (c - 1 - 2e) (l - α(l)) + (c + 1) l - 2`. -/
theorem not_isComplexSkew (_ht : 1 ≤ t) (he : e < 2 ^ t) (hd : c = 2 ^ t + e) (hl : 1 ≤ l)
    (hN : N ≤ (c - 1 - 2 * e) * (l - (Nat.digits 2 l).sum) + (c + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℂ (Fin c) → EuclideanSpace ℂ (Fin N), IsComplexSkew l f := by
  rintro ⟨f, hf⟩
  have h := le_finrank_of_isComplexSkew finrank_euclideanSpace_fin hd he hf
  rw [finrank_euclideanSpace_fin, Nat.sub_right_comm] at h
  have : c + 1 ≤ (c + 1) * l := Nat.le_mul_of_pos_right _ hl
  have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

/-- Theorem 6.23 (ii) of arXiv:2004.12350 for smooth complex embeddings, with affinely independent
tangent spaces as in Definition 5.24 there. -/
theorem not_isComplexSkewEmbedding (ht : 1 ≤ t) (he : e < 2 ^ t) (hd : c = 2 ^ t + e) (hl : 1 ≤ l)
    (hN : N ≤ (c - 1 - 2 * e) * (l - (Nat.digits 2 l).sum) + (c + 1) * l - 2) :
    ¬∃ f : EuclideanSpace ℂ (Fin c) → EuclideanSpace ℂ (Fin N), IsComplexSkewEmbedding l f :=
  fun ⟨f, hf⟩ => not_isComplexSkew ht he hd hl hN ⟨f, hf.isComplexSkew hl⟩

end Printed

/-! ### Two points -/

/-- If `g` is continuous and injective, then `x ↦ (1, g(x))` is complex `2`-regular. -/
theorem isComplexRegular_two {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {g : X → W} (hg : Continuous g) (hg' : Function.Injective g) :
    IsComplexRegular 2 fun x => ((1 : ℂ), g x) := by
  refine ⟨continuous_const.prodMk hg, fun x hx => Fintype.linearIndependent_iff.2 fun a h => ?_⟩
  rw [Fin.sum_univ_two] at h
  have h1 : a 0 + a 1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : a 0 • g (x 0) + a 1 • g (x 1) = 0 := congrArg Prod.snd h
  have h3 : a 1 = -a 0 := by linear_combination h1
  rw [h3, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_eq_zero, sub_eq_zero] at h2
  rcases h2 with h2 | h2
  · intro i
    fin_cases i
    · exact h2
    · exact h3.trans (by rw [h2, neg_zero])
  · exact absurd (hx (hg' h2)) (zero_ne_one (α := Fin 2))

/-- **The case of two points.** For `c ≥ 1` there is a complex `2`-regular map `ℝ^{2c-1} → ℂ^N` if
and only if `N ≥ c + 1`: the lower bound of Theorem 6.23 (i) of arXiv:2004.12350 for `k = 2` is
attained. -/
theorem exists_isComplexRegular_two_iff {N : ℕ} (hc : 1 ≤ c) :
    (∃ f : EuclideanSpace ℝ (Fin (2 * c - 1)) → EuclideanSpace ℂ (Fin N), IsComplexRegular 2 f) ↔
      c + 1 ≤ N := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, h1, h2⟩ := exists_eq_two_pow_add hc
    have h := le_finrank_of_isComplexRegular finrank_euclideanSpace_fin.ge h1 h2 hf
    rw [finrank_euclideanSpace_fin, show (Nat.digits 2 2).sum = 1 by norm_num, Nat.mod_self,
      show 2 - 1 = 1 from rfl, mul_one, mul_one] at h
    omega
  · intro hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
    have h1 : finrank ℂ (EuclideanSpace ℂ (Fin (c + n))) = c + n := finrank_euclideanSpace_fin
    obtain ⟨ι, hι⟩ := exists_injective_of_le_finrank (E := EuclideanSpace ℂ (Fin (c + n)))
      (n := 2 * c - 1) (by rw [finrank_real_of_complex, h1]; omega)
    let b : (ℂ × EuclideanSpace ℂ (Fin (c + n))) ≃L[ℂ] EuclideanSpace ℂ (Fin (c + 1 + n)) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [finrank_prod, finrank_self, h1, finrank_euclideanSpace_fin]; omega)
    exact ⟨_, (isComplexRegular_two ι.continuous hι).comp continuous_id Function.injective_id b⟩

end TopComb.RegularMaps

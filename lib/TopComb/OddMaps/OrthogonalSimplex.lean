module

public import TopComb.Index.OrthogonalHeight
public import TopComb.Index.Use
public import TopComb.MetricThickening.Circle.OddMaps

@[expose] public section

/-!
# Zeros of odd maps on products with orthogonal groups

Let `X` be a free `ℤ/2`-space of Stiefel–Whitney height at least `d` with an odd map to `O(N)`, for
example `O(N)` or `SO(N)` with the involution `g ↦ -g` (`TopComb.ht_antipodalO`).

* `TopComb.OddMaps.exists_zero_of_flip`, `TopComb.OddMaps.exists_zero_of_involution`: zeros of
  continuous maps `σ : X × U → ℝᵐ` with `σ(x, -u) = -σ(x, u)` and `σ(-x, u) = -σ(x, T u)`, for a
  linear involution `T` of `U`;
* `TopComb.OddMaps.exists_zero_mem_convexHull_of_involution`: the form for the convex hull of
  `f(±pᵢ(x))`, for an odd map `f` and a family of points `pᵢ(x)`;
* `TopComb.OddMaps.extendO`: the extension of `g ∈ O(W)` to an isometry of `E ⊇ W` that is the
  identity on the orthogonal complement.

This is the topological part of the proofs of Theorem 3.1 and Lemma 3.4 of M. C. Crabb, *On
Borsuk–Ulam theorems and convex sets*, Mathematika 69 (2023), 366–370, arXiv:2108.10705, in terms of
the height of twisted products (`TopComb.Z2.HeightGE.twistProd_sphere`). The odd map `X → O(N)`
turns the involution `(x, u) ↦ (-x, -T u)`, whose eigenvalue `-1` has multiplicity `1 + a N`, into
the reflection in one coordinate; in the paper this is the triviality of the bundle `N L`.
-/

noncomputable section

open Topology Module Set Metric
open scoped RealInnerProductSpace
open TopComb.Examples

namespace TopComb.OddMaps

/-! ### A zero of an odd map on a twisted product -/

/-- Let `X` be a free `ℤ/2`-space of height at least `d`, and let `φ : X × Sᴷ → ℝᵉ`, `e ≤ d + K`,
be a continuous map with `φ(x, -z) = -φ(x, z)` and `φ(-x, T z) = φ(x, z)`, for the reflection `T`
in the first coordinate. Then `φ` has a zero. -/
theorem exists_zero_of_flip {X : Type} [TopologicalSpace X] [T2Space X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] {d K : ℕ} (h : Z2.HeightGE X d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F ≤ d + K)
    {φ : X × Sphere K → F} (hφ : Continuous φ) (hodd : ∀ x z, φ (x, -z) = -φ (x, z))
    (hflip : ∀ x z, φ ((-1 : ℤˣ) • x, (Z2.flipZero K).map z) = φ (x, z)) : ∃ p, φ p = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : F →ₗ[ℝ] (Fin (d + K) → ℝ), Function.Injective L := by
    obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (d + K))) :=
      EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hF)
    let e : F ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := LinearEquiv.ofFinrankEq _ _ (by simp)
    exact ⟨(WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ L.toLinearMap ∘ₗ e.toLinearMap,
      (WithLp.linearEquiv 2 ℝ _).injective.comp (L.injective.comp e.injective)⟩
  let Φ := Z2.TwistProd.lift (X := X) (Z2.flipZero K) ⟨φ, hφ⟩ hflip
  have hΦ : ∀ x z, Φ (Z2.TwistProd.mk _ (x, z)) = φ (x, z) := fun x z =>
    Z2.TwistProd.lift_mk _ _ _ _
  obtain ⟨q, hq⟩ := (h.twistProd_sphere K).exists_zero (f := fun q => L (Φ q))
    (L.continuous_of_finiteDimensional.comp Φ.continuous) fun q => by
      obtain ⟨x, z, rfl⟩ := Z2.TwistProd.exists_mk _ q
      rw [Z2.TwistProd.smul_mk, hΦ, hΦ, TauCeti.Sphere.neg_one_smul, hodd, map_neg]
  obtain ⟨x, z, rfl⟩ := Z2.TwistProd.exists_mk _ q
  rw [hΦ] at hq
  exact ⟨(x, z), hL (hq.trans (map_zero L).symm)⟩

/-- Let `X` be a free `ℤ/2`-space of height at least `d` with an odd map `M : X → O(N)`, and let `T`
be a linear involution of `U` that is `+1` on a space of dimension `1 + a N` and `-1` on a
complement of dimension `q`; this is given by a linear injection `e : ℝ × (ℝᴺ)ᵃ × ℝ^q → U` with `T
e(t, v, w) = e(t, v, -w)`. If `σ : X × U → ℝᵐ`, `m ≤ d + a N + q`, is continuous with `σ(x, -u) =
-σ(x, u)` and `σ(-x, u) = -σ(x, T u)`, then `σ(x, u) = 0` for some `x` and `u ≠ 0`. -/
theorem exists_zero_of_involution {X : Type} [TopologicalSpace X] [T2Space X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] {d N a q : ℕ} (h : Z2.HeightGE X d)
    (M : EquivariantMap ℤˣ X (AntipodalO N))
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [ContinuousSMul ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F ≤ d + (a * N + q)) (T : U → U)
    (e : (ℝ × (Fin a → Fin N → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] U) (he : Function.Injective e)
    (hT : ∀ t v w, T (e (t, v, w)) = e (t, v, -w))
    {σ : X × U → F} (hσ : Continuous σ) (hodd : ∀ x u, σ (x, -u) = -σ (x, u))
    (hinv : ∀ x u, σ ((-1 : ℤˣ) • x, u) = -σ (x, T u)) : ∃ x u, u ≠ 0 ∧ σ (x, u) = 0 := by
  let m (x : X) : Matrix (Fin N) (Fin N) ℝ := (M.toContinuousMap x).mat
  have hm : Continuous m := AntipodalO.continuous_mat.comp M.toContinuousMap.continuous
  have hneg : ∀ x, m ((-1 : ℤˣ) • x) = -m x := fun x =>
    (congrArg AntipodalO.mat (M.map_smul' (-1) x)).trans (AntipodalO.mat_neg_one_smul _)
  let θ : (Fin (a * N + q) → ℝ) ≃ₗ[ℝ] (Fin a → Fin N → ℝ) × (Fin q → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype])
  let g (x : X) (z : EuclideanSpace ℝ (Fin (a * N + q + 1))) : U :=
    e (z 0, fun j => (m x).mulVec ((θ (Fin.tail z)).1 j), (θ (Fin.tail z)).2)
  have hgn : ∀ x z, g x (-z) = -g x z := fun x z => by
    change e _ = -e _
    rw [← map_neg]
    refine congrArg e (Prod.ext rfl (Prod.ext (funext fun j => ?_) ?_))
    · change (m x).mulVec ((θ (-Fin.tail z)).1 j) = -(m x).mulVec _
      rw [map_neg, ← Matrix.mulVec_neg]
      rfl
    · change (θ (-Fin.tail z)).2 = _
      rw [map_neg]
      rfl
  have hθ : Continuous θ := θ.toLinearMap.continuous_of_finiteDimensional
  have hgc : Continuous fun p : X × Sphere (a * N + q) => g p.1 p.2.1 := by
    refine e.continuous_of_finiteDimensional.comp ?_
    have hz : ∀ i, Continuous fun p : X × Sphere (a * N + q) =>
        (p.2 : EuclideanSpace ℝ (Fin (a * N + q + 1))) i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun p : X × Sphere (a * N + q) => θ (Fin.tail p.2.1) :=
      hθ.comp (continuous_pi fun i => hz i.succ)
    exact (hz 0).prodMk ((continuous_pi fun j => (hm.comp continuous_fst).matrix_mulVec
      ((continuous_apply j).comp ht.fst)).prodMk ht.snd)
  obtain ⟨⟨x, z⟩, hz⟩ := exists_zero_of_flip (K := a * N + q) h hF
    (φ := fun p => σ (p.1, g p.1 p.2.1)) (hσ.comp (continuous_fst.prodMk hgc))
    (fun x z => by
      change σ (x, g x (-z.1)) = _
      rw [hgn, hodd])
    (fun x z => by
      have h1 : T (g ((-1 : ℤˣ) • x) ((Z2.flipZero _).map z).1) = -g x z := by
        have h2 : Fin.tail ((Z2.flipZero _).map z).1 = Fin.tail z.1 := funext fun i =>
          (Z2.flipZero_apply z _).trans (ite_eq_right (Fin.succ_ne_zero i))
        have h3 : ((Z2.flipZero _).map z).1 0 = -z.1 0 :=
          (Z2.flipZero_apply z _).trans (ite_eq_left rfl)
        change T (e _) = -e _
        rw [hT, ← map_neg, h2, h3, hneg]
        exact congrArg e (Prod.ext rfl (Prod.ext (funext fun j =>
          Matrix.neg_mulVec ((θ (Fin.tail z.1)).1 j) (m x)) rfl))
      change σ ((-1 : ℤˣ) • x, _) = _
      rw [hinv, h1, hodd, neg_neg])
  refine ⟨x, g x z, fun h0 => ?_, hz⟩
  have h1 := he (h0.trans (map_zero e).symm)
  have h2 : ∀ j, (θ (Fin.tail z.1)).1 j = 0 := fun j => by
    have h3 := congrArg ((m x).transpose.mulVec) (congrFun (congrArg (fun p => p.2.1) h1) j)
    change (m x).transpose.mulVec ((m x).mulVec _) = (m x).transpose.mulVec 0 at h3
    rwa [Matrix.mulVec_mulVec, (M.toContinuousMap x).transpose_mul_mat, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h3
  have h4 : Fin.tail z.1 = 0 :=
    θ.injective ((Prod.ext (funext h2) (congrArg (fun p => p.2.2) h1)).trans (map_zero θ).symm)
  have h5 : (z : EuclideanSpace ℝ (Fin (a * N + q + 1))) = 0 := PiLp.ext fun i => by
    refine Fin.cases (congrArg (fun p => p.1) h1) (fun i => congrFun h4 i) i
  exact ne_zero_of_mem_unit_sphere z h5

/-! ### Convex hulls -/

/-- If `∑ μᵢ f(wᵢ) = 0` for an odd map `f` and `μ ≠ 0`, then `0` lies in the convex hull of the
points `f(±wᵢ)` for a suitable choice of signs. -/
theorem exists_signs_zero_mem_convexHull {ι S F : Type*} [Fintype ι] [InvolutiveNeg S]
    [AddCommGroup F] [Module ℝ F] {f : S → F} (hf : ∀ v, f (-v) = -f v) (w : ι → S) {μ : ι → ℝ}
    (hμ : μ ≠ 0) (h : ∑ i, μ i • f (w i) = 0) :
    ∃ y : ι → S, (∀ i, y i = w i ∨ y i = -w i) ∧ (0 : F) ∈ convexHull ℝ (f '' range y) := by
  classical
  let y (i : ι) : S := if 0 ≤ μ i then w i else -w i
  have hy : ∀ i, |μ i| • f (y i) = μ i • f (w i) := fun i => by
    by_cases hi : 0 ≤ μ i
    · rw [show y i = w i from ite_eq_left hi, abs_of_nonneg hi]
    · rw [show y i = -w i from ite_eq_right hi, abs_of_neg (not_le.1 hi), hf, smul_neg, neg_smul,
        neg_neg]
  refine ⟨y, fun i => ?_, ?_⟩
  · by_cases hi : 0 ≤ μ i
    · exact Or.inl (ite_eq_left hi)
    · exact Or.inr (ite_eq_right hi)
  · have hpos : 0 < ∑ i, |μ i| := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.2 hi⟩
    have h1 := (convex_convexHull ℝ (f '' range y)).centerMass_mem (t := Finset.univ)
      (w := fun i => |μ i|) (z := fun i => f (y i)) (fun _ _ => abs_nonneg _) hpos fun i _ =>
        subset_convexHull ℝ _ (mem_image_of_mem f (mem_range_self i))
    rwa [Finset.centerMass, Finset.sum_congr rfl fun i _ => hy i, h, smul_zero] at h1

/-- The convex-hull form of `exists_zero_of_involution`. Let `X` be a free `ℤ/2`-space of height at
least `d` with an odd map to `O(N)`, and let `pᵢ(x)`, `i ∈ ι`, be points of `S` that depend
continuously on `x ∈ X`, such that `pᵢ(-x) = -p_{τ i}(x)` for an involution `τ` of `ι`. Suppose that
the involution `μ ↦ μ ∘ τ` of `ℝ^ι` has the eigenvalue `+1` on a space of dimension `1 + a N` and
the eigenvalue `-1` on a complement of dimension `q`. Then for every odd map `f : S → ℝᵐ`,
`m ≤ d + a N + q`, there are `x ∈ X` and signs such that `0` lies in the convex hull of the points
`f(±pᵢ(x))`. -/
theorem exists_zero_mem_convexHull_of_involution {X : Type} [TopologicalSpace X] [T2Space X]
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] {d N a q : ℕ}
    (h : Z2.HeightGE X d) (M : EquivariantMap ℤˣ X (AntipodalO N))
    {ι S F : Type*} [Fintype ι] [TopologicalSpace S] [InvolutiveNeg S] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F ≤ d + (a * N + q)) (τ : ι → ι)
    (hτ : Function.Involutive τ) (e : (ℝ × (Fin a → Fin N → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] (ι → ℝ))
    (he : Function.Injective e) (hT : ∀ t v w i, e (t, v, w) (τ i) = e (t, v, -w) i)
    {p : X → ι → S} (hp : ∀ i, Continuous fun x => p x i)
    (hpτ : ∀ x i, p ((-1 : ℤˣ) • x) i = -p x (τ i)) {f : S → F} (hf : Continuous f)
    (hodd : ∀ v, f (-v) = -f v) :
    ∃ (x : X) (y : ι → S), (∀ i, y i = p x i ∨ y i = -p x i) ∧
      (0 : F) ∈ convexHull ℝ (f '' range y) := by
  obtain ⟨x, μ, hμ, h0⟩ := exists_zero_of_involution h M hF (fun μ => μ ∘ τ) e he
    (fun t v w => funext (hT t v w)) (σ := fun z => ∑ i, z.2 i • f (p z.1 i))
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).smul
      (hf.comp ((hp i).comp continuous_fst)))
    (fun x u => by simp [Finset.sum_neg_distrib]) (fun x u => by
      simp only [hpτ, hodd, smul_neg, Finset.sum_neg_distrib, neg_inj, Function.comp_apply]
      refine Fintype.sum_equiv hτ.toPerm _ _ fun i => ?_
      change u i • f (p x (τ i)) = u (τ (τ i)) • f (p x (τ i))
      rw [hτ i])
  obtain ⟨y, hy, h1⟩ := exists_signs_zero_mem_convexHull hodd (p x) hμ h0
  exact ⟨x, y, hy, h1⟩

/-! ### The orthogonal group of a subspace -/

section Extend

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ} {W : Submodule ℝ E}
  (L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] W)

/-- The orthogonal matrix `g`, as a linear map of the subspace `W ≅ ℝᴺ`. -/
def subspaceOp (g : AntipodalO N) : W →ₗ[ℝ] W :=
  L.toLinearEquiv.conj (Matrix.toEuclideanLin g.mat)

theorem subspaceOp_apply (g : AntipodalO N) (w : W) :
    subspaceOp L g w = L (WithLp.toLp 2 (g.mat.mulVec (L.symm w))) := rfl

theorem norm_subspaceOp (g : AntipodalO N) (w : W) : ‖subspaceOp L g w‖ = ‖w‖ := by
  rw [subspaceOp_apply, L.norm_map, ← L.symm.norm_map w, ← sq_eq_sq₀ (norm_nonneg _)
    (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, g.transpose_mul_mat, Matrix.vecMul_one]

theorem subspaceOp_neg (g : AntipodalO N) (w : W) :
    subspaceOp L ((-1 : ℤˣ) • g) w = -subspaceOp L g w := by
  rw [subspaceOp_apply, subspaceOp_apply, AntipodalO.mat_neg_one_smul, Matrix.neg_mulVec, ← map_neg]
  rfl

theorem det_subspaceOp (g : AntipodalO N) : LinearMap.det (subspaceOp L g) = g.mat.det := by
  rw [subspaceOp, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  exact (LinearMap.det_conj _ _).trans (by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin])

variable [FiniteDimensional ℝ E]

/-- The linear map of `E` that is `g` on the subspace `W ≅ ℝᴺ` and the identity on the orthogonal
complement. -/
def extendOp (g : AntipodalO N) : E →ₗ[ℝ] E :=
  W.subtype ∘ₗ subspaceOp L g ∘ₗ W.orthogonalProjectionOnto.toLinearMap +
    Wᗮ.starProjection.toLinearMap

theorem extendOp_add (g : AntipodalO N) (w : W) {u : E} (hu : u ∈ Wᗮ) :
    extendOp L g (w + u) = subspaceOp L g w + u := by
  have h1 : W.orthogonalProjectionOnto (w + u) = w :=
    Subtype.ext (W.eq_starProjection_of_mem_orthogonal' w.2 hu rfl)
  change ((subspaceOp L g (W.orthogonalProjectionOnto (w + u)) : W) : E) +
    Wᗮ.starProjection (w + u) = _
  rw [h1, Submodule.starProjection_orthogonal_val,
    W.eq_starProjection_of_mem_orthogonal' w.2 hu rfl, add_sub_cancel_left]

/-- The extension `O(W) → O(E)`: the isometry of `E` that is `g` on the subspace `W ≅ ℝᴺ` and the
identity on the orthogonal complement. -/
def extendO (g : AntipodalO N) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := extendOp L g
      norm_map' := fun v => by
        have h1 := W.norm_sq_eq_add_norm_sq_projection v
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, ← norm_subspaceOp L g, sq, sq, sq]
        exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          ((W.mem_orthogonal _).1 (Wᗮ.starProjection_apply_mem v) _ (Subtype.property _)) } rfl

theorem extendO_apply (g : AntipodalO N) (v : E) : extendO L g v = extendOp L g v := rfl

/-- The extension fixes the orthogonal complement of `W`. -/
theorem extendO_of_mem_orthogonal (g : AntipodalO N) {u : E} (hu : u ∈ Wᗮ) :
    extendO L g u = u := by
  have h := extendOp_add L g 0 hu
  rwa [map_zero, ZeroMemClass.coe_zero, zero_add] at h

theorem continuous_extendO (v : E) : Continuous fun g => extendO L g v := by
  refine Continuous.add (continuous_subtype_val.comp (L.continuous.comp ?_)) continuous_const
  exact (PiLp.continuous_toLp 2 _).comp (AntipodalO.continuous_mat.matrix_mulVec continuous_const)

/-- If `v` and `v'` are exchanged by the reflection in `W`, then `-g ∈ O(W)` maps `v` to the
negative of the image of `v'` under `g`. -/
theorem extendO_neg (g : AntipodalO N) {v v' : E} (h : v + v' ∈ W) (h' : v - v' ∈ Wᗮ) :
    extendO L ((-1 : ℤˣ) • g) v = -extendO L g v' := by
  let w : W := ⟨(2⁻¹ : ℝ) • (v + v'), W.smul_mem _ h⟩
  have hu : (2⁻¹ : ℝ) • (v - v') ∈ Wᗮ := Wᗮ.smul_mem _ h'
  have h1 : v = w + (2⁻¹ : ℝ) • (v - v') := by
    change v = (2⁻¹ : ℝ) • (v + v') + (2⁻¹ : ℝ) • (v - v')
    module
  have h2 : v' = w + -((2⁻¹ : ℝ) • (v - v')) := by
    change v' = (2⁻¹ : ℝ) • (v + v') + -((2⁻¹ : ℝ) • (v - v'))
    module
  rw [extendO_apply, extendO_apply, h1.trans rfl, congrArg (extendOp L g) h2, extendOp_add L _ w hu,
    extendOp_add L _ w (Wᗮ.neg_mem hu), subspaceOp_neg, NegMemClass.coe_neg, neg_add, neg_neg]

/-- The determinant of the extension is the determinant of `g`. -/
theorem det_extendO (g : AntipodalO N) :
    LinearMap.det (extendO L g).toLinearEquiv.toLinearMap = g.mat.det := by
  let e := Submodule.prodEquivOfIsCompl W Wᗮ W.isCompl_orthogonal
  have h : (extendO L g).toLinearEquiv.toLinearMap =
      e.toLinearMap ∘ₗ (subspaceOp L g).prodMap .id ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨⟨w, u⟩, rfl⟩ := e.surjective v
    change extendOp L g (w + u) = e ((subspaceOp L g).prodMap .id (e.symm (e (w, u))))
    rw [extendOp_add L g w u.2, e.symm_apply_apply]
    rfl
  rw [h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one, det_subspaceOp]

end Extend

end TopComb.OddMaps

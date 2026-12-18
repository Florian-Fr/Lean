module

public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.TransformationGroups.OneTypeExtension
public import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast

/-!
# Stiefel spaces with free actions of `N(H)/H`

The spaces `P` and `Y = (G/H) ×_K P` of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), Section II.9, p. 106, used in the proof of Theorem II.10.1. For a
compact Lie group `G`, a closed subgroup `H` and `K = N(H)/H` (`NormalizerQuotient H`):

* `orthogonalFixedSubspace ρ H`: the fixed space `W = (ℝᵐ)^H` of an orthogonal representation
  `ρ`, invariant under `N(H)`; `normalizerQuotientFixedHom ρ H : K →* O(r)`, `r = dim W`, the
  matrix of `ρ(a)` on `W` in an orthonormal basis, continuous for continuous `ρ`
  (`continuous_normalizerQuotientFixedHom`) and injective when `H` is the isotropy group of a
  vector (`injective_normalizerQuotientFixedHom`);
* `exists_normalizerQuotient_orthogonalHom`: `K` is isomorphic to a closed subgroup of some
  `O(r)` (by Theorem 0.5.2, `H = G_v` for a vector `v` of an orthogonal representation, and
  `N(H)` acts on `W ∋ v` with kernel `H`);
* `StiefelSpace σ n`, for a continuous homomorphism `σ : K →* O(r)`: the orthonormal `r`-frames
  `(u₁, …, u_r)` in `ℝ^(r + n)` (TauCeti's `finiteOrthonormalFrame`), with `K` acting by
  `(k u)ⱼ = ∑ᵢ σ(k)ⱼᵢ uᵢ`, that is, on the matrix with rows `uᵢ` by left multiplication with
  `σ(k)`; it is compact and Hausdorff, the action is continuous (`continuousSMul`), free when `σ`
  is injective (`StiefelSpace.eq_one_of_smul_eq`), and the space is `(n - 1)`-connected
  (`StiefelSpace.isConnBelow`, from TauCeti's connectivity of Stiefel manifolds);
* `StiefelSpace.isEuclideanNeighborhoodRetract`: `O(r + n)` acts transitively on the frames, so
  the frames form a homogeneous space of a compact Lie group, hence a Euclidean neighborhood
  retract;
* `isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace`: `G × O(r + n)` acts transitively
  on `Y = (G/H) ×_K P` (`O(r + n)` on the frames, commuting with `K`), so `Y` is an orthogonal
  neighborhood retract for `G × O(r + n)`, and by restriction for `G`;
* `exists_stiefelSpace`, `exists_stiefelSpace_of_lieGroup`: the packaged form, for every `n`.

In the book, `K ⊆ O(r)` acts on the Stiefel manifold `O(n)\O(r + n)` of orthonormal `r`-frames in
`ℝ^(r + n)`, and `Y` is a coset space of `G × O(r + n)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TopologicalGroup TauCeti

open scoped InnerProductSpace

namespace TopComb

/-! ### `N(H)/H` in an orthogonal group -/

section FixedSubspace

variable {G : Type*} [Group G] {m : ℕ}

/-- **The fixed space of `H`.** For an orthogonal representation `ρ : G →* O(m)` and a subgroup
`H`, the subspace `W = (ℝᵐ)^H` of the vectors fixed by `ρ(h)` for all `h ∈ H`. -/
def orthogonalFixedSubspace (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (H : Subgroup G) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {w | ∀ h ∈ H, orthogonalOp ρ h w = w}
  add_mem' {a b} ha hb h hh := by
    change orthogonalOp ρ h (a + b) = a + b
    rw [map_add, ha h hh, hb h hh]
  zero_mem' h _ := map_zero _
  smul_mem' c w hw h hh := by
    change orthogonalOp ρ h (c • w) = c • w
    rw [map_smul, hw h hh]

variable (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (H : Subgroup G)

/-- A vector lies in `(ℝᵐ)^H` exactly when every `ρ(h)`, `h ∈ H`, fixes it. -/
theorem mem_orthogonalFixedSubspace {w : EuclideanSpace ℝ (Fin m)} :
    w ∈ orthogonalFixedSubspace ρ H ↔ ∀ h ∈ H, orthogonalOp ρ h w = w :=
  Iff.rfl

/-- **`N(H)` preserves the fixed space of `H`.** -/
theorem orthogonalOp_mem_orthogonalFixedSubspace {a : G}
    (ha : a ∈ Subgroup.normalizer (H : Set G)) {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ orthogonalFixedSubspace ρ H) : orthogonalOp ρ a w ∈ orthogonalFixedSubspace ρ H := by
  intro h hh
  have h' : a⁻¹ * h * a⁻¹⁻¹ ∈ H := conj_mem_of_mem_normalizer H (inv_mem ha) h hh
  rw [inv_inv] at h'
  calc orthogonalOp ρ h (orthogonalOp ρ a w)
      = orthogonalOp ρ a (orthogonalOp ρ (a⁻¹ * h * a) w) := by
        rw [← orthogonalOp_mul_apply, ← orthogonalOp_mul_apply,
          show a * (a⁻¹ * h * a) = h * a by group]
    _ = orthogonalOp ρ a w := by rw [hw _ h']

/-- The dimension `r` of the fixed space `W = (ℝᵐ)^H`. -/
abbrev fixedDim : ℕ := Module.finrank ℝ (orthogonalFixedSubspace ρ H)

/-- The orthonormal basis of the fixed space `W` used for the matrices of `ρ(a)` on `W`. -/
abbrev fixedBasis : OrthonormalBasis (Fin (fixedDim ρ H)) ℝ (orthogonalFixedSubspace ρ H) :=
  stdOrthonormalBasis ℝ (orthogonalFixedSubspace ρ H)

/-- The matrix `(⟪bᵢ, ρ(a) bⱼ⟫)` of `ρ(a)` on the fixed space in the basis `fixedBasis`. -/
def fixedMatrix (a : G) : Matrix (Fin (fixedDim ρ H)) (Fin (fixedDim ρ H)) ℝ :=
  Matrix.of fun i j =>
    ⟪(fixedBasis ρ H i : EuclideanSpace ℝ (Fin m)), orthogonalOp ρ a (fixedBasis ρ H j)⟫_ℝ

/-- The entries of `fixedMatrix ρ H a` are `⟪bᵢ, ρ(a) bⱼ⟫`. -/
theorem fixedMatrix_apply (a : G) (i j : Fin (fixedDim ρ H)) :
    fixedMatrix ρ H a i j =
      ⟪(fixedBasis ρ H i : EuclideanSpace ℝ (Fin m)), orthogonalOp ρ a (fixedBasis ρ H j)⟫_ℝ :=
  rfl

/-- A vector of `W` is the sum of its components along the basis. -/
theorem sum_inner_smul_fixedBasis {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ orthogonalFixedSubspace ρ H) :
    ∑ k, ⟪(fixedBasis ρ H k : EuclideanSpace ℝ (Fin m)), w⟫_ℝ •
      (fixedBasis ρ H k : EuclideanSpace ℝ (Fin m)) = w := by
  have h := congrArg Subtype.val ((fixedBasis ρ H).sum_repr' ⟨w, hw⟩)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using h

/-- **Multiplicativity of the matrices on `W`.** For `a' ∈ N(H)`, the matrix of `ρ(a a')` on
`W` is the product of the matrices of `ρ(a)` and `ρ(a')`. -/
theorem fixedMatrix_mul (a : G) {a' : G} (ha' : a' ∈ Subgroup.normalizer (H : Set G)) :
    fixedMatrix ρ H (a * a') = fixedMatrix ρ H a * fixedMatrix ρ H a' := by
  ext i j
  rw [Matrix.mul_apply, fixedMatrix_apply, orthogonalOp_mul_apply]
  have hx := congrArg
    (fun x => ⟪(fixedBasis ρ H i : EuclideanSpace ℝ (Fin m)), orthogonalOp ρ a x⟫_ℝ)
    (sum_inner_smul_fixedBasis ρ H
      (orthogonalOp_mem_orthogonalFixedSubspace ρ H ha' (fixedBasis ρ H j).2))
  rw [← hx]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fixedMatrix_apply, fixedMatrix_apply, mul_comm]

/-- Elements of `H` act on `W = (ℝᵐ)^H` by the identity matrix. -/
theorem fixedMatrix_of_mem {h : G} (hh : h ∈ H) : fixedMatrix ρ H h = 1 := by
  ext i j
  rw [fixedMatrix_apply, (fixedBasis ρ H j).2 h hh, ← Submodule.coe_inner,
    orthonormal_iff_ite.1 (fixedBasis ρ H).orthonormal i j, Matrix.one_apply]

/-- The matrix of `ρ(1)` on `W` is the identity matrix. -/
theorem fixedMatrix_one : fixedMatrix ρ H 1 = 1 :=
  fixedMatrix_of_mem ρ H H.one_mem

/-- The transpose of the matrix of `ρ(a)` on `W` is the matrix of `ρ(a⁻¹)`, as `ρ(a)` is
orthogonal. -/
theorem transpose_fixedMatrix (a : G) : (fixedMatrix ρ H a).transpose = fixedMatrix ρ H a⁻¹ := by
  ext i j
  rw [Matrix.transpose_apply, fixedMatrix_apply, fixedMatrix_apply,
    ← ContinuousLinearMap.inner_map_map_of_mem_unitary (orthogonalOp_mem_unitary ρ a)
      (fixedBasis ρ H i : EuclideanSpace ℝ (Fin m)), ← orthogonalOp_mul_apply,
    mul_inv_cancel, orthogonalOp_one, one_apply_eq_self, real_inner_comm]

/-- For `a ∈ N(H)`, the matrix of `ρ(a)` on `W` is orthogonal. -/
theorem fixedMatrix_mem_orthogonalGroup {a : G} (ha : a ∈ Subgroup.normalizer (H : Set G)) :
    fixedMatrix ρ H a ∈ Matrix.orthogonalGroup (Fin (fixedDim ρ H)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', transpose_fixedMatrix, ← fixedMatrix_mul ρ H _ ha,
    inv_mul_cancel, fixedMatrix_one]

/-- The homomorphism `N(H) →* O(r)`, `a ↦` the matrix of `ρ(a)` on `W = (ℝᵐ)^H`. -/
def normalizerFixedHom :
    Subgroup.normalizer (H : Set G) →* Matrix.orthogonalGroup (Fin (fixedDim ρ H)) ℝ where
  toFun a := ⟨fixedMatrix ρ H a, fixedMatrix_mem_orthogonalGroup ρ H a.2⟩
  map_one' := Subtype.ext (fixedMatrix_one ρ H)
  map_mul' a a' := Subtype.ext (fixedMatrix_mul ρ H a a'.2)

/-- **`N(H)/H` acting on the fixed space.** The homomorphism `N(H)/H →* O(r)` induced by
`normalizerFixedHom`, `H` acting trivially on `W = (ℝᵐ)^H`. -/
def normalizerQuotientFixedHom :
    NormalizerQuotient H →* Matrix.orthogonalGroup (Fin (fixedDim ρ H)) ℝ :=
  QuotientGroup.lift _ (normalizerFixedHom ρ H) fun _ ha =>
    (MonoidHom.mem_ker).2 (Subtype.ext (fixedMatrix_of_mem ρ H (Subgroup.mem_subgroupOf.1 ha)))

/-- On the class of `a ∈ N(H)`, `normalizerQuotientFixedHom ρ H` is the matrix of `ρ(a)` on
`W`. -/
theorem normalizerQuotientFixedHom_mk (a : Subgroup.normalizer (H : Set G)) :
    (normalizerQuotientFixedHom ρ H (a : NormalizerQuotient H) :
      Matrix (Fin (fixedDim ρ H)) (Fin (fixedDim ρ H)) ℝ) = fixedMatrix ρ H a :=
  rfl

/-- **Injectivity of `N(H)/H → O(r)`.** If `H` is the isotropy group of a vector `v`, then
`normalizerQuotientFixedHom ρ H` is injective: an element of `N(H)` acting trivially on `W ∋ v`
fixes `v`, so lies in `H`. -/
theorem injective_normalizerQuotientFixedHom {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ g : G, orthogonalOp ρ g v = v ↔ g ∈ H) :
    Injective (normalizerQuotientFixedHom ρ H) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  induction k using QuotientGroup.induction_on with
  | H a =>
  have hA : fixedMatrix ρ H a = 1 := congrArg Subtype.val hk
  have hfix : ∀ j, orthogonalOp ρ a (fixedBasis ρ H j) =
      (fixedBasis ρ H j : EuclideanSpace ℝ (Fin m)) := by
    intro j
    rw [← sum_inner_smul_fixedBasis ρ H
      (orthogonalOp_mem_orthogonalFixedSubspace ρ H a.2 (fixedBasis ρ H j).2)]
    have hk : ∀ k, ⟪(fixedBasis ρ H k : EuclideanSpace ℝ (Fin m)),
        orthogonalOp ρ a (fixedBasis ρ H j)⟫_ℝ = (1 : Matrix _ _ ℝ) k j := fun k => by
      rw [← hA]
      rfl
    simp_rw [hk, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hvW : v ∈ orthogonalFixedSubspace ρ H := fun h hh => (hv h).2 hh
  have hav : orthogonalOp ρ a v = v := by
    rw [← sum_inner_smul_fixedBasis ρ H hvW, map_sum]
    simp_rw [map_smul, hfix]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ((hv a).1 hav))

/-- **Continuity of `N(H)/H → O(r)`** for a continuous representation `ρ`, `N(H)/H` carrying
the quotient topology. -/
theorem continuous_normalizerQuotientFixedHom [TopologicalSpace G] (hρ : Continuous ρ) :
    Continuous (normalizerQuotientFixedHom ρ H) := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  change Continuous fun a : Subgroup.normalizer (H : Set G) =>
    (⟨fixedMatrix ρ H a, fixedMatrix_mem_orthogonalGroup ρ H a.2⟩ :
      Matrix.orthogonalGroup (Fin (fixedDim ρ H)) ℝ)
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  exact continuous_const.inner
    (((continuous_orthogonalOp ρ hρ).comp continuous_subtype_val).clm_apply continuous_const)

end FixedSubspace

section NormalizerQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **`N(H)/H` is a closed subgroup of an orthogonal group.** For a compact Lie group `G` and a
closed subgroup `H`, there is a continuous injective homomorphism `N(H)/H →* O(r)` for some `r`
(Bredon, *Introduction to Compact Transformation Groups*, p. 106). By Theorem 0.5.2, `H` is the
isotropy group of a vector `v` of an orthogonal representation `ρ` of `G`; `N(H)` acts on the
fixed space `W = (ℝᵐ)^H ∋ v` with kernel `H`. -/
theorem exists_normalizerQuotient_orthogonalHom (hG : IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ (r : ℕ) (σ : NormalizerQuotient H →ₜ* Matrix.orthogonalGroup (Fin r) ℝ), Injective σ := by
  have : T2Space G := hG.t2Space
  obtain ⟨m, ρ, v, hρ, hstab⟩ := exists_orthogonalHom_stabilizer_eq hG H hH
  have hv : ∀ g : G, orthogonalOp ρ g v = v ↔ g ∈ H := fun g =>
    Iff.of_eq (congrArg (g ∈ ·) hstab)
  exact ⟨_, ⟨normalizerQuotientFixedHom ρ H, continuous_normalizerQuotientFixedHom ρ H hρ⟩,
    injective_normalizerQuotientFixedHom ρ H hv⟩

end NormalizerQuotient

/-! ### The Stiefel space `P` -/

section StiefelSpace

variable {K : Type*} [Group K] [TopologicalSpace K] {r : ℕ}

/-- **The Stiefel space with an action of `K ⊆ O(r)`.** For a continuous homomorphism
`σ : K →* O(r)` and `n : ℕ`, the space of orthonormal `r`-frames `(u₁, …, u_r)` in `ℝ^(r + n)`
(TauCeti's `finiteOrthonormalFrame ℝ r (r + n)`, frames as functions `Fin r → Fin (r + n) → ℝ`),
on which `k ∈ K` acts by `(k u)ⱼ = ∑ᵢ σ(k)ⱼᵢ uᵢ` (Bredon, *Introduction to Compact Transformation
Groups*, p. 106). -/
def StiefelSpace (_σ : K →ₜ* Matrix.orthogonalGroup (Fin r) ℝ) (n : ℕ) : Type :=
  finiteOrthonormalFrame ℝ r (r + n)

namespace StiefelSpace

variable (σ : K →ₜ* Matrix.orthogonalGroup (Fin r) ℝ) (n : ℕ)

instance : TopologicalSpace (StiefelSpace σ n) :=
  inferInstanceAs (TopologicalSpace (finiteOrthonormalFrame ℝ r (r + n)))

instance : CompactSpace (StiefelSpace σ n) :=
  inferInstanceAs (CompactSpace (finiteOrthonormalFrame ℝ r (r + n)))

instance : T2Space (StiefelSpace σ n) :=
  inferInstanceAs (T2Space (finiteOrthonormalFrame ℝ r (r + n)))

/-- `K` acts on the frames through `σ` and TauCeti's action of `O(r)` by change of frame. -/
instance : MulAction K (StiefelSpace σ n) :=
  MulAction.compHom (finiteOrthonormalFrame ℝ r (r + n))
    (σ : K →* Matrix.orthogonalGroup (Fin r) ℝ)

/-- The frame of `ℝ^(r + n)` underlying a point of the Stiefel space. -/
def frame (f : StiefelSpace σ n) : Fin r → Fin (r + n) → ℝ :=
  (f : finiteOrthonormalFrame ℝ r (r + n)).1

/-- `k ∈ K` acts on frames by `(k u)ⱼ = ∑ᵢ σ(k)ⱼᵢ uᵢ`. -/
theorem frame_smul (k : K) (f : StiefelSpace σ n) :
    frame σ n (k • f) = fun j => ∑ i, (σ k : Matrix (Fin r) (Fin r) ℝ) j i • frame σ n f i :=
  rfl

/-- The underlying frame depends continuously on the point of the Stiefel space. -/
theorem continuous_frame : Continuous (frame σ n) :=
  continuous_subtype_val

/-- `K` acts continuously on the Stiefel space. -/
instance : ContinuousSMul K (StiefelSpace σ n) := by
  refine ⟨continuous_induced_rng.2 (continuous_pi fun j => ?_)⟩
  change Continuous fun p : K × StiefelSpace σ n =>
    ∑ i, (σ p.1 : Matrix (Fin r) (Fin r) ℝ) j i • frame σ n p.2 i
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_subtype_val.comp (σ.continuous.comp continuous_fst)).matrix_elem j i).smul
    ((continuous_apply i).comp ((continuous_frame σ n).comp continuous_snd))

/-- **The action on the Stiefel space is free** for injective `σ`: the vectors of an orthonormal
frame are linearly independent, so a matrix fixing a frame is the identity. -/
theorem eq_one_of_smul_eq (hσ : Injective σ) (k : K) (f : StiefelSpace σ n) (h : k • f = f) :
    k = 1 := by
  have hli : LinearIndependent ℝ (frame σ n f) :=
    (f : finiteOrthonormalFrame ℝ r (r + n)).2.linearIndependent.map'
      (WithLp.linearEquiv 2 ℝ (Fin (r + n) → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin (r + n) → ℝ)).ker
  apply hσ
  rw [map_one]
  refine Subtype.ext (Matrix.ext fun j i => ?_)
  have hj : ∑ i, (σ k : Matrix (Fin r) (Fin r) ℝ) j i • frame σ n f i = frame σ n f j :=
    congrFun (congrArg (frame σ n) h) j
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun i => (σ k : Matrix (Fin r) (Fin r) ℝ) j i - (1 : Matrix (Fin r) (Fin r) ℝ) j i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hj, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self])
  exact sub_eq_zero.1 (h0 i)

/-- **The Stiefel space is `(n - 1)`-connected**: it is nonempty and its homotopy groups of
degree `< n` vanish (TauCeti's `finiteOrthonormalFrame.subsingleton_homotopyGroup`, the
connectivity of the Stiefel manifold `V_r(ℝ^(r + n))`). -/
theorem isConnBelow : TopologicalSpace.IsConnBelow n (StiefelSpace σ n) :=
  ⟨⟨finiteOrthonormalFrame.standard ℝ (Nat.le_add_right r n)⟩, fun f k hk =>
    finiteOrthonormalFrame.subsingleton_homotopyGroup (M := Fin k)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) f⟩

/-- The action of `O(r + n)` on the Stiefel space, applying a matrix to each vector of a frame
(TauCeti's `finiteOrthonormalFrame.unitaryMap`); it commutes with the action of `K`. It is a
definition, to be used through `letI`. -/
abbrev orthogonalMulAction :
    MulAction (Matrix.orthogonalGroup (Fin (r + n)) ℝ) (StiefelSpace σ n) :=
  finiteOrthonormalFrame.unitaryMulAction ℝ r (r + n)

/-- `O(r + n)` acts continuously on the Stiefel space. -/
theorem continuousSMul_orthogonalMulAction :
    letI := orthogonalMulAction σ n
    ContinuousSMul (Matrix.orthogonalGroup (Fin (r + n)) ℝ) (StiefelSpace σ n) :=
  letI := orthogonalMulAction σ n
  ⟨finiteOrthonormalFrame.continuous_unitaryMap⟩

/-- The actions of `O(r + n)` and of `K` on the Stiefel space commute. -/
theorem orthogonal_smul_smul (A : Matrix.orthogonalGroup (Fin (r + n)) ℝ) (k : K)
    (f : StiefelSpace σ n) :
    letI := orthogonalMulAction σ n
    A • (k • f) = k • (A • f) :=
  finiteOrthonormalFrame.unitaryMap_smul A (σ k) f

/-- Every orthonormal `r`-frame of `ℝ^N` is the image of the standard frame under some `A ∈ O(N)`:
extend it to an orthonormal basis and take the matrix with these columns. -/
theorem exists_unitaryMap_standard_eq {N : ℕ} (h : r ≤ N) (f : finiteOrthonormalFrame ℝ r N) :
    ∃ A : Matrix.orthogonalGroup (Fin N) ℝ,
      finiteOrthonormalFrame.unitaryMap A (finiteOrthonormalFrame.standard ℝ h) = f := by
  classical
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i =>
    if hi : (i : ℕ) < r then WithLp.toLp 2 (f.1 ⟨i, hi⟩) else 0
  let s : Set (Fin N) := {i | (i : ℕ) < r}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    have : s.domRestrict v = (fun i => WithLp.toLp 2 (f.1 i)) ∘
        (fun i : s => (⟨i.1, i.2⟩ : Fin r)) := by
      funext i
      simp only [Set.domRestrict_apply, comp_apply, v, dite_eq_left (show (i.1 : ℕ) < r from i.2)]
    rw [this]
    exact f.2.comp _ fun i j hij => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hij))
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace]) (s := s)
  refine ⟨⟨(EuclideanSpace.basisFun (Fin N) ℝ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin N) ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  refine Subtype.ext (funext fun i => funext fun k => ?_)
  have hi : (Fin.castLE h i : ℕ) < r := by simp
  have hbi : b (Fin.castLE h i) = WithLp.toLp 2 (f.1 i) := by
    rw [hb _ hi]
    exact dite_eq_left hi
  simp only [finiteOrthonormalFrame.coe_unitaryMap, finiteOrthonormalFrame.coe_standard,
    Matrix.mulVec_single_one, Matrix.col_apply, Module.Basis.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin N) ℝ).repr (b (Fin.castLE h i)) k = f.1 i k
  rw [EuclideanSpace.basisFun_repr, hbi]

/-- **`O(r + n)` acts transitively on the Stiefel space.** -/
theorem isPretransitive_orthogonalMulAction :
    letI := orthogonalMulAction σ n
    IsPretransitive (Matrix.orthogonalGroup (Fin (r + n)) ℝ) (StiefelSpace σ n) := by
  let _ := orthogonalMulAction σ n
  refine ⟨fun f f' => ?_⟩
  obtain ⟨A, hA⟩ := exists_unitaryMap_standard_eq (Nat.le_add_right r n) f
  obtain ⟨A', hA'⟩ := exists_unitaryMap_standard_eq (Nat.le_add_right r n) f'
  refine ⟨A' * A⁻¹, ?_⟩
  change finiteOrthonormalFrame.unitaryMap (A' * A⁻¹) f = f'
  rw [← hA, ← finiteOrthonormalFrame.unitaryMap_mul, inv_mul_cancel_right, hA']

/-- **The Stiefel space is a Euclidean neighborhood retract**: it is a homogeneous space of the
compact Lie group `O(r + n)` (`isOrthogonalNeighborhoodRetract_of_isPretransitive`). -/
theorem isEuclideanNeighborhoodRetract : IsEuclideanNeighborhoodRetract (StiefelSpace σ n) := by
  let _ := orthogonalMulAction σ n
  have := continuousSMul_orthogonalMulAction σ n
  have := isPretransitive_orthogonalMulAction σ n
  have : Nonempty (StiefelSpace σ n) := (isConnBelow σ n).1
  exact (isOrthogonalNeighborhoodRetract_of_isPretransitive
    (isFiniteDimRealLieGroup_orthogonalGroup (r + n))).isEuclideanNeighborhoodRetract

end StiefelSpace

end StiefelSpace

/-! ### The space `Y = (G/H) ×_K P` -/

section Bundle

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {r : ℕ}
  (σ : NormalizerQuotient H →ₜ* Matrix.orthogonalGroup (Fin r) ℝ) (n : ℕ)

attribute [local instance] balancedProductSMulLeft

/-- **The action of `G × O(r + n)` on `(G/H) ×_K P`**: `(g, A) [q, u] = [g q, A u]`, with `G`
acting on `G/H` and `O(r + n)` on the frames, both commuting with `K`. It is a definition, to be
used through `letI`. -/
abbrev stiefelBundleMulAction :
    MulAction (G × Matrix.orthogonalGroup (Fin (r + n)) ℝ)
      (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) :=
  letI := StiefelSpace.orthogonalMulAction σ n
  { smul p := Quotient.map' (Prod.map (p.1 • ·) (p.2 • ·)) fun a b ⟨k, hk⟩ => ⟨k, by
      rw [← hk]
      ext
      · exact (smul_comm p.1 k b.1).symm
      · exact (StiefelSpace.orthogonal_smul_smul σ n p.2 k b.2).symm⟩
    one_smul z := Quotient.inductionOn z fun ⟨x, y⟩ => by
      change BalancedProduct.mk _ ((1 : G) • x)
        ((1 : Matrix.orthogonalGroup (Fin (r + n)) ℝ) • y) = _
      rw [one_smul, one_smul]
    mul_smul p p' z := Quotient.inductionOn z fun ⟨x, y⟩ => by
      change BalancedProduct.mk _ ((p.1 * p'.1) • x) ((p.2 * p'.2) • y) =
        BalancedProduct.mk _ (p.1 • p'.1 • x) (p.2 • p'.2 • y)
      rw [mul_smul, mul_smul] }

/-- `(g, A) [q, u] = [g q, A u]`. -/
theorem stiefelBundle_smul_mk (p : G × Matrix.orthogonalGroup (Fin (r + n)) ℝ) (q : G ⧸ H)
    (u : StiefelSpace σ n) :
    letI := stiefelBundleMulAction σ n
    p • BalancedProduct.mk (NormalizerQuotient H) q u =
      BalancedProduct.mk (A := StiefelSpace σ n) (NormalizerQuotient H) (p.1 • q)
        (finiteOrthonormalFrame.unitaryMap p.2 u) :=
  rfl

/-- `G × O(r + n)` acts transitively on `(G/H) ×_K P`. -/
theorem isPretransitive_stiefelBundle :
    letI := stiefelBundleMulAction σ n
    IsPretransitive (G × Matrix.orthogonalGroup (Fin (r + n)) ℝ)
      (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) := by
  let _ := stiefelBundleMulAction σ n
  let _ := StiefelSpace.orthogonalMulAction σ n
  have := StiefelSpace.isPretransitive_orthogonalMulAction σ n
  refine ⟨fun y y' => ?_⟩
  induction y using Quotient.inductionOn with
  | h a =>
  induction y' using Quotient.inductionOn with
  | h a' =>
  obtain ⟨g, hg⟩ := exists_smul_eq G a.1 a'.1
  obtain ⟨A, hA⟩ := exists_smul_eq (Matrix.orthogonalGroup (Fin (r + n)) ℝ) a.2 a'.2
  exact ⟨(g, A), by
    change BalancedProduct.mk _ (g • a.1) (A • a.2) = Quotient.mk _ a'
    rw [hg, hA]⟩

variable [IsTopologicalGroup G]

/-- `G × O(r + n)` acts continuously on `(G/H) ×_K P`. -/
theorem continuousSMul_stiefelBundle :
    letI := stiefelBundleMulAction σ n
    ContinuousSMul (G × Matrix.orthogonalGroup (Fin (r + n)) ℝ)
      (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) := by
  let _ := stiefelBundleMulAction σ n
  let _ := StiefelSpace.orthogonalMulAction σ n
  have := StiefelSpace.continuousSMul_orthogonalMulAction σ n
  refine ⟨?_⟩
  have hq : IsOpenQuotientMap (Prod.map (id : G × Matrix.orthogonalGroup (Fin (r + n)) ℝ → _)
      (Quotient.mk (orbitRel (NormalizerQuotient H) ((G ⧸ H) × StiefelSpace σ n)))) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_balancedProduct_mk
  rw [hq.isQuotientMap.continuous_iff]
  change Continuous fun p : (G × Matrix.orthogonalGroup (Fin (r + n)) ℝ) ×
      ((G ⧸ H) × StiefelSpace σ n) =>
    Quotient.mk (orbitRel (NormalizerQuotient H) ((G ⧸ H) × StiefelSpace σ n))
      (p.1.1 • p.2.1, p.1.2 • p.2.2)
  exact continuous_quotient_mk'.comp
    (((continuous_fst.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).smul (continuous_snd.comp continuous_snd)))

/-- **`Y = (G/H) ×_K P` is an orthogonal neighborhood retract** (Bredon, *Introduction to Compact
Transformation Groups*, p. 106). For a compact Lie group `G`, a closed subgroup `H` and a
continuous homomorphism `σ : N(H)/H →* O(r)`, the space `(G/H) ×_K P` with
`P = StiefelSpace σ n` embeds in an orthogonal action of `G` as a neighborhood equivariant retract:
it is a homogeneous space of the compact Lie group `G × O(r + n)`
(`isOrthogonalNeighborhoodRetract_of_isPretransitive`), and the action of `G` is the restriction
along `g ↦ (g, 1)`. -/
theorem isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace [CompactSpace G]
    (hG : IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G)) :
    IsOrthogonalNeighborhoodRetract G
      (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) := by
  let _ := stiefelBundleMulAction σ n
  have := continuousSMul_stiefelBundle σ n
  have := isPretransitive_stiefelBundle σ n
  have : T2Space (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) :=
    t2Space_balancedProduct hH
  have : Nonempty (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) :=
    let ⟨u⟩ := (StiefelSpace.isConnBelow σ n).1
    ⟨BalancedProduct.mk _ ((1 : G) : G ⧸ H) u⟩
  refine (isOrthogonalNeighborhoodRetract_of_isPretransitive (isFiniteDimRealLieGroup_prod hG
    (isFiniteDimRealLieGroup_orthogonalGroup (r + n)))).of_monoidHom
    (MonoidHom.inl G (Matrix.orthogonalGroup (Fin (r + n)) ℝ))
    (continuous_id.prodMk continuous_const) fun g y => ?_
  induction y using Quotient.inductionOn with
  | h a =>
  exact congrArg (BalancedProduct.mk (A := StiefelSpace σ n) (NormalizerQuotient H) (g • a.1))
    (finiteOrthonormalFrame.unitaryMap_one a.2)

end Bundle

/-! ### The packaged form -/

section Packaged

attribute [local instance] balancedProductSMulLeft

/-- **The spaces `P` and `Y` of Section II.9 for compact Lie groups** (Bredon, *Introduction to
Compact Transformation Groups*, p. 106). For a compact Lie group `G` (PaperLib's
`IsFiniteDimRealLieGroup`), a closed subgroup `H` and `n : ℕ`, there is a continuous injective
homomorphism `σ : N(H)/H →* O(r)` such that the compact Hausdorff space `P = StiefelSpace σ n`
of orthonormal `r`-frames in `ℝ^(r + n)` has a free continuous action of `K = N(H)/H`, is
`(n - 1)`-connected and a Euclidean neighborhood retract, and `(G/H) ×_K P` is an orthogonal
neighborhood retract. -/
theorem exists_stiefelSpace {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hG : IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (n : ℕ) :
    ∃ (r : ℕ) (σ : NormalizerQuotient H →ₜ* Matrix.orthogonalGroup (Fin r) ℝ),
      Injective σ ∧ (∀ (k : NormalizerQuotient H) (p : StiefelSpace σ n), k • p = p → k = 1) ∧
      TopologicalSpace.IsConnBelow n (StiefelSpace σ n) ∧
      IsEuclideanNeighborhoodRetract (StiefelSpace σ n) ∧
      IsOrthogonalNeighborhoodRetract G
        (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) := by
  obtain ⟨r, σ, hσ⟩ := exists_normalizerQuotient_orthogonalHom hG hH
  exact ⟨r, σ, hσ, StiefelSpace.eq_one_of_smul_eq σ n hσ, StiefelSpace.isConnBelow σ n,
    StiefelSpace.isEuclideanNeighborhoodRetract σ n,
    isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace σ n hG hH⟩

open scoped Manifold ContDiff in
/-- **The spaces `P` and `Y` of Section II.9, smooth structure form** (Bredon, *Introduction to
Compact Transformation Groups*, p. 106). `exists_stiefelSpace` for a compact group with a smooth
Lie group structure `LieGroup I ∞ G` on a finite-dimensional model. -/
theorem exists_stiefelSpace_of_lieGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) (n : ℕ) :
    ∃ (r : ℕ) (σ : NormalizerQuotient H →ₜ* Matrix.orthogonalGroup (Fin r) ℝ),
      Injective σ ∧ (∀ (k : NormalizerQuotient H) (p : StiefelSpace σ n), k • p = p → k = 1) ∧
      TopologicalSpace.IsConnBelow n (StiefelSpace σ n) ∧
      IsEuclideanNeighborhoodRetract (StiefelSpace σ n) ∧
      IsOrthogonalNeighborhoodRetract G
        (BalancedProduct (NormalizerQuotient H) (G ⧸ H) (StiefelSpace σ n)) :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exists_stiefelSpace (isFiniteDimRealLieGroup_of_lieGroup I G) hH n

end Packaged

end TopComb

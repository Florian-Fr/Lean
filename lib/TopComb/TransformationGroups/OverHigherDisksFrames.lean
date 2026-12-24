module

public import TopComb.TransformationGroups.OverHigherDisksInvariant
public import TopComb.TransformationGroups.SecondClassificationTheoremContractible

/-!
# Frames, `O(N - m - 1) ⊆ O(N - m)` and the collar of the disk

Preparations for the exhaustion in Exercise V.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 295, for `K = O(N - m)` and `H = O(N - m - 1)`,
the subgroups of `O(N)` fixing the first `m` and the first `m + 1` basis vectors.

* `TopComb.isPreconnected_fixedPointsNormalizer_frame`: `(O(N)/K)^H` is connected, the image of
  `SO(m + 1)`; so `O(N)`-spaces with these orbit types are proper (Bredon, p. 253).
* `TopComb.cosetFrame`: the map `gH ↦ (g e₀, …, g e_m)`.
* `TopComb.compressFrame`: the matrix `n̂ ∈ O(m + 1)` with `n (e₀, …, e_m) = (e₀, …, e_m) n̂` of
  an element `n ∈ N(H)`; it fixes the line of `e_m` when `n ∈ N(H) ∩ N(K)`.
* `TopComb.exists_map_coset_of_contractible`: a `G`-space with one orbit type `G/H` over a
  contractible space has an equivariant map to `G/H`.
* `TopComb.ballCollar`: the collar `(b, t) ↦ (1 - t/3) b` of `S^k` in `D^{k+1}`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix unitInterval Module Topology Filter

namespace TopComb

/-! ### Maps to `G/H` -/

/-- **An equivariant map to `G/H`.** Let `G` be a compact Lie group and `W` a Hausdorff `G`-space
over a contractible space `X`, with orbit type `G/H` everywhere. Then there is an equivariant map
`W → G/H`: the covering homotopy theorem (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.7.3) for a contraction of `X` deforms the identity of `W` to a map into one orbit. -/
theorem exists_map_coset_of_contractible {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type*}
    [TopologicalSpace X] [ContractibleSpace X] (hX : HereditarilyParacompact X)
    {τ : X → OrbitType G} {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    [T2Space W] (s : SpaceOver τ W) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hτ : ∀ x, τ x = OrbitType.mk H) :
    ∃ κ : C(W, G ⧸ H), ∀ (g : G) w, κ (g • w) = g • κ w := by
  have := hG.isTopologicalGroup
  have hW : ∀ w : W, IsOrbitOfType (orbit G w) H := fun w =>
    orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ((s.orbitTypeOf_eq w).trans (hτ _))
  obtain ⟨x₀, ⟨C⟩⟩ := (contractible_iff_id_nullhomotopic X).1 ‹_›
  let F' : C(orbitRel.Quotient G W × I, orbitRel.Quotient G W) :=
    ⟨fun p => s.homeo.symm (C (p.2, s.homeo p.1)), s.homeo.symm.continuous.comp
      (C.continuous.comp (continuous_snd.prodMk (s.homeo.continuous.comp continuous_fst)))⟩
  have hst : ∀ q, orbitStructure G q = OrbitType.mk H := fun q =>
    (s.orbitStructure_homeo q).symm.trans (hτ _)
  obtain ⟨F, hFG, hFp, -⟩ := exists_covering_homotopy hG (hX.of_homeomorph s.homeo.symm)
    (EquivariantMap.id G W) F' (fun q t => (hst _).trans (hst _).symm) fun q => by
      induction q using Quotient.inductionOn with
      | h w =>
      change s.homeo.symm (C (0, s.homeo _)) = _
      rw [C.apply_zero, ContinuousMap.id_apply, Homeomorph.symm_apply_apply]
      rfl
  obtain ⟨w₁, hw₁⟩ := Quotient.mk_surjective (s.homeo.symm x₀)
  obtain ⟨g₁, hg₁⟩ := exists_smul_mem_fixedSubMulAction hW w₁
  let w₀ : fixedSubMulAction H W := ⟨g₁ • w₁, hg₁⟩
  have hι := isClosedEmbedding_cosetSMul hH w₀ (stabilizer_eq_of_mem_fixedSubMulAction hW hg₁)
  obtain ⟨κ, hκ⟩ := exists_continuous_lift_of_isEmbedding hι.isEmbedding
    (F.continuous.comp (continuous_id.prodMk (continuous_const (y := (1 : I))))) fun w => by
      have h1 : Quotient.mk (orbitRel G W) (F (w, 1)) = Quotient.mk _ w₁ := by
        rw [hFp, hw₁]
        change s.homeo.symm (C (1, _)) = _
        rw [C.apply_one]
        rfl
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h1))
      refine ⟨((g * g₁⁻¹ : G) : G ⧸ H), ?_⟩
      change (g * g₁⁻¹) • g₁ • w₁ = F (w, 1)
      rw [mul_smul, inv_smul_smul, hg]
  refine ⟨κ, fun g w => hι.injective ?_⟩
  rw [hκ, cosetSMul_smul, hκ]
  exact hFG g w 1

variable {k m N : ℕ}

/-- The disk `D^{k+1}`. -/
local notation "𝔻" k => closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The sphere `S^k`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-! ### The frames `F_l = (e₀, …, e_{l-1}, 0, …, 0)` -/

section Frames

/-- `J = (e₀, …, e_m)`, an `N × (m+1)` matrix. -/
local notation "J" => frameMatrix N (m + 1) (m + 1)

theorem frame_mul_one_sub_outer :
    J * (1 - outer (lastVector m)) = frameMatrix N (m + 1) m := by
  rw [one_sub_outer_lastVector]
  ext i c
  rw [Matrix.mul_diagonal, frameMatrix_apply, frameMatrix_apply]
  have hc' : (c : ℕ) < m + 1 := c.2
  by_cases hc : (c : ℕ) < m <;> simp [hc, hc']

theorem isClosed_orthogonalStabilizer (N l : ℕ) :
    IsClosed (orthogonalStabilizer N l : Set (orthogonalGroup (Fin N) ℝ)) := by
  have : (orthogonalStabilizer N l : Set (orthogonalGroup (Fin N) ℝ)) =
      ⋂ (i : Fin N) (j : Fin N) (_ : (j : ℕ) < l),
        {g | g.1 i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j} := by
    ext g
    simp only [SetLike.mem_coe, mem_orthogonalStabilizer_iff, mem_iInter, mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_subtype_val.matrix_elem i j) continuous_const

theorem orthogonalStabilizer_antitone (N : ℕ) {l l' : ℕ} (h : l ≤ l') :
    orthogonalStabilizer N l' ≤ orthogonalStabilizer N l := fun _ hg =>
  mem_orthogonalStabilizer_iff.2 fun i j hj => mem_orthogonalStabilizer_iff.1 hg i j (hj.trans_le h)

/-- **The frame `g F_l` of a coset** `g O(N - l)`. -/
def cosetFrame {r l : ℕ} (hr : r ≤ N) (hl : l ≤ r) :
    C(orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N l, Matrix (Fin N) (Fin r) ℝ) :=
  ⟨Quotient.lift (fun g : orthogonalGroup (Fin N) ℝ => g.1 * frameMatrix N r l) fun a b hab => by
      have h := (mul_frameMatrix_eq_iff hr hl).2 (QuotientGroup.leftRel_apply.1 hab)
      have h2 : (a⁻¹ * b : orthogonalGroup (Fin N) ℝ).1 = a.1ᵀ * b.1 := rfl
      rw [h2] at h
      have h1 := congrArg (a.1 * ·) h
      simp only [← Matrix.mul_assoc, orthogonalGroup_mul_transpose, Matrix.one_mul] at h1
      exact h1.symm,
    (continuous_subtype_val.matrix_mul continuous_const).quotient_lift _⟩

theorem cosetFrame_mk {r l : ℕ} (hr : r ≤ N) (hl : l ≤ r) (g : orthogonalGroup (Fin N) ℝ) :
    cosetFrame hr hl (g : orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N l) =
      g.1 * frameMatrix N r l :=
  rfl

theorem cosetFrame_smul {r l : ℕ} (hr : r ≤ N) (hl : l ≤ r) (g : orthogonalGroup (Fin N) ℝ)
    (q : orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N l) :
    cosetFrame hr hl (g • q) = g.1 * cosetFrame hr hl q := by
  induction q using QuotientGroup.induction_on with
  | H a =>
    rw [MulAction.Quotient.smul_coe, cosetFrame_mk, cosetFrame_mk, ← Matrix.mul_assoc]
    rfl

/-- A matrix fixed by `O(N - l)` has its columns in the span of `e₀, …, e_{l-1}`. -/
theorem frame_mul_transpose_mul_eq_of_forall {r l : ℕ} (hl : l ≤ r) {ι : Type*}
    {M : Matrix (Fin N) ι ℝ} (h : ∀ g ∈ orthogonalStabilizer N l, g.1 * M = M) :
    frameMatrix N r l * ((frameMatrix N r l)ᵀ * M) = M :=
  frame_mul_transpose_mul_eq hl (h _ (frameSign_mem N l))

variable (m) in
/-- **The matrix `n̂ = Jᵀ n J`** of `n ∈ O(N)`. -/
def compressFrame (n : orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (J)ᵀ * (n.1 * J)

/-- For `n` in the normalizer of `O(N - l)`, the frame `n F_l` is fixed by `O(N - l)`. -/
theorem mul_mul_frame_of_mem_normalizer {r l : ℕ} (hr : r ≤ N) (hl : l ≤ r)
    {n : orthogonalGroup (Fin N) ℝ}
    (hn : n ∈ Subgroup.normalizer (orthogonalStabilizer N l : Set (orthogonalGroup (Fin N) ℝ))) :
    frameMatrix N r l * ((frameMatrix N r l)ᵀ * (n.1 * frameMatrix N r l)) =
      n.1 * frameMatrix N r l := by
  refine frame_mul_transpose_mul_eq_of_forall hl fun g hg => ?_
  have h1 : n⁻¹ * g * n ∈ orthogonalStabilizer N l :=
    (Subgroup.mem_normalizer_iff''.1 hn g).1 hg
  have h2 := (mul_frameMatrix_eq_iff hr hl).2 h1
  have h3 : (n⁻¹ * g * n : orthogonalGroup (Fin N) ℝ).1 = n.1ᵀ * g.1 * n.1 := rfl
  rw [h3] at h2
  have h4 := congrArg (n.1 * ·) h2
  simp only [← Matrix.mul_assoc, orthogonalGroup_mul_transpose, Matrix.one_mul] at h4
  rw [← Matrix.mul_assoc]
  exact h4

/-- `n J = J n̂` for `n ∈ N(O(N - m - 1))`. -/
theorem mul_frame_eq (hN : m + 1 ≤ N) {n : orthogonalGroup (Fin N) ℝ}
    (hn : n ∈ Subgroup.normalizer
      (orthogonalStabilizer N (m + 1) : Set (orthogonalGroup (Fin N) ℝ))) :
    n.1 * J = J * compressFrame m n :=
  (mul_mul_frame_of_mem_normalizer hN le_rfl hn).symm

/-- `n̂ ∈ O(m + 1)` for `n ∈ N(O(N - m - 1))`. -/
theorem transpose_compressFrame_mul (hN : m + 1 ≤ N) {n : orthogonalGroup (Fin N) ℝ}
    (hn : n ∈ Subgroup.normalizer
      (orthogonalStabilizer N (m + 1) : Set (orthogonalGroup (Fin N) ℝ))) :
    (compressFrame m n)ᵀ * compressFrame m n = 1 := by
  have h : (J * compressFrame m n)ᵀ * (J * compressFrame m n) = 1 := by
    rw [← mul_frame_eq hN hn, transpose_mul_self_smul, transpose_frame_mul_frame hN]
  rwa [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J)ᵀ, transpose_frame_mul_frame hN,
    Matrix.one_mul] at h

theorem compressFrame_inv (n : orthogonalGroup (Fin N) ℝ) :
    compressFrame m n⁻¹ = (compressFrame m n)ᵀ := by
  rw [compressFrame, compressFrame, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]
  rfl

/-- **`n̂` fixes the line of `e_m`** for `n ∈ N(O(N - m - 1)) ∩ N(O(N - m))`: it commutes with
`e_m e_mᵀ`. -/
theorem compressFrame_mul_outer (hN : m + 1 ≤ N) {n : orthogonalGroup (Fin N) ℝ}
    (hn : n ∈ Subgroup.normalizer
      (orthogonalStabilizer N (m + 1) : Set (orthogonalGroup (Fin N) ℝ)))
    (hn' : n ∈ Subgroup.normalizer
      (orthogonalStabilizer N m : Set (orthogonalGroup (Fin N) ℝ))) :
    compressFrame m n * outer (lastVector m) = outer (lastVector m) * compressFrame m n := by
  set E := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - outer (lastVector m) with hE
  have hET : Eᵀ = E := by rw [hE, transpose_sub, transpose_one, transpose_outer]
  have key : ∀ n : orthogonalGroup (Fin N) ℝ, n ∈ Subgroup.normalizer
      (orthogonalStabilizer N (m + 1) : Set (orthogonalGroup (Fin N) ℝ)) →
      n ∈ Subgroup.normalizer (orthogonalStabilizer N m : Set (orthogonalGroup (Fin N) ℝ)) →
        E * (compressFrame m n * E) = compressFrame m n * E := fun n hn hn' => by
    have h := mul_mul_frame_of_mem_normalizer hN (Nat.le_succ m) hn'
    rw [← frame_mul_one_sub_outer, ← hE, transpose_mul, hET, ← Matrix.mul_assoc n.1,
      mul_frame_eq hN hn] at h
    have h1 := congrArg ((J)ᵀ * ·) h
    simp only [Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc (J)ᵀ J, transpose_frame_mul_frame hN, Matrix.one_mul,
      ← Matrix.mul_assoc (J)ᵀ J, transpose_frame_mul_frame hN, Matrix.one_mul] at h1
    have hEE : E * E = E := by
      rw [hE, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, outer_mul_outer,
        norm_lastVector, one_pow, one_smul, sub_self, sub_zero]
    rwa [← Matrix.mul_assoc E E, hEE] at h1
  have h1 := key n hn hn'
  have h2 := congrArg Matrix.transpose (key n⁻¹ (Subgroup.inv_mem _ hn) (Subgroup.inv_mem _ hn'))
  rw [compressFrame_inv, transpose_mul, transpose_mul, transpose_transpose, hET, Matrix.mul_assoc]
    at h2
  have h3 : compressFrame m n * E = E * compressFrame m n := h1.symm.trans h2
  rw [hE, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul] at h3
  exact sub_right_injective h3

/-- `A(g v) g = g A(v)` for `g ∈ O(r)`. -/
theorem defectRoot_smul_mul {r : ℕ} (g : orthogonalGroup (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) : defectRoot (g • v) * g.1 = g.1 * defectRoot v := by
  rw [defectRoot, defectRoot, rootCoeff, rootCoeff, norm_orthogonalGroup_smul,
    ← mul_outer_mul_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, orthogonalGroup_transpose_mul,
    Matrix.mul_one]

/-- `A(v)` depends on `v vᵀ` and `|v|` only. -/
theorem defectRoot_congr {r : ℕ} {v w : EuclideanSpace ℝ (Fin r)} (h : v = w ∨ v = -w) :
    defectRoot v = defectRoot w := by
  rcases h with rfl | rfl
  · rfl
  · exact defectRoot_neg w

/-! ### `(O(N)/O(N - m))^{O(N - m - 1)}` is connected -/

/-- The matrix `J B Jᵀ + (1 - J Jᵀ)`, that is `B ⊕ 1`, for `B ∈ O(m + 1)`. -/
def extendFrame (hN : m + 1 ≤ N) (B : orthogonalGroup (Fin (m + 1)) ℝ) :
    orthogonalGroup (Fin N) ℝ :=
  ⟨J * B.1 * (J)ᵀ + (1 - J * (J)ᵀ), by
    have hJ := transpose_frame_mul_frame hN
    have h1 : ∀ X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        (J * X * (J)ᵀ) * (J * Y * (J)ᵀ) = J * (X * Y) * (J)ᵀ := fun X Y => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (J)ᵀ J, hJ, Matrix.one_mul]
    have h2 : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        (J * X * (J)ᵀ) * (J * (J)ᵀ) = J * X * (J)ᵀ := fun X => by
      simpa only [Matrix.mul_one] using h1 X 1
    have h3 : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        (J * (J)ᵀ) * (J * X * (J)ᵀ) = J * X * (J)ᵀ := fun X => by
      simpa only [Matrix.mul_one, Matrix.one_mul] using h1 1 X
    have h4 : (J * (J)ᵀ) * (J * (J)ᵀ) = J * (J)ᵀ := by
      simpa only [Matrix.mul_one] using h1 1 1
    rw [mem_orthogonalGroup_iff]
    simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, transpose_one]
    simp only [← Matrix.mul_assoc J, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, h1, h2, h3, h4, orthogonalGroup_mul_transpose, Matrix.mul_one, Matrix.one_mul]
    abel⟩

theorem extendFrame_mul_frame (hN : m + 1 ≤ N) (B : orthogonalGroup (Fin (m + 1)) ℝ) :
    (extendFrame hN B).1 * J = J * B.1 := by
  change (J * B.1 * (J)ᵀ + (1 - J * (J)ᵀ)) * J = _
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc J (J)ᵀ,
    transpose_frame_mul_frame hN, Matrix.mul_one, Matrix.mul_one, sub_self, add_zero]

theorem continuous_extendFrame (hN : m + 1 ≤ N) : Continuous (extendFrame (m := m) hN) :=
  (((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const).add
    continuous_const).subtype_mk _

/-- **`(O(N)/O(N - m))^{O(N - m - 1)}` is connected**: it is the image of `SO(m + 1)` under
`B ↦ (B ⊕ 1) O(N - m)` (Bredon, *Introduction to Compact Transformation Groups*, p. 253). -/
theorem isPreconnected_fixedPointsNormalizer_frame (hN : m + 1 ≤ N) :
    IsPreconnected (fixedPointsNormalizer (orthogonalStabilizer N (m + 1))
      (orthogonalStabilizer N m) :
        Set (orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N m)) := by
  have hrange : (fixedPointsNormalizer (orthogonalStabilizer N (m + 1))
      (orthogonalStabilizer N m) : Set (orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N m)) =
      range fun B : specialOrthogonalGroup (Fin (m + 1)) ℝ =>
        ((extendFrame hN ⟨B.1, B.2.1⟩ : orthogonalGroup (Fin N) ℝ) :
          orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N m) := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hcoe : ∀ a b : orthogonalGroup (Fin N) ℝ,
        (a : orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N m) = b ↔
          a.1 * frameMatrix N (m + 1) m = b.1 * frameMatrix N (m + 1) m := fun a b => by
      rw [QuotientGroup.eq, ← mul_frameMatrix_eq_iff hN (Nat.le_succ m)]
      change a.1ᵀ * b.1 * frameMatrix N (m + 1) m = frameMatrix N (m + 1) m ↔ _
      constructor
      · intro h
        have h1 := congrArg (a.1 * ·) h
        simp only [← Matrix.mul_assoc, orthogonalGroup_mul_transpose, Matrix.one_mul] at h1
        exact h1.symm
      · intro h
        rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, orthogonalGroup_transpose_mul,
          Matrix.one_mul]
    constructor
    · intro hg
      rw [SetLike.mem_coe, mem_fixedPointsNormalizer_mk_iff] at hg
      have h1 : J * ((J)ᵀ * (g.1 * frameMatrix N (m + 1) m)) = g.1 * frameMatrix N (m + 1) m := by
        refine frame_mul_transpose_mul_eq_of_forall le_rfl fun a ha => ?_
        have h2 := (mul_frameMatrix_eq_iff hN (Nat.le_succ m)).2 (hg a ha)
        change g.1ᵀ * a.1 * g.1 * frameMatrix N (m + 1) m = frameMatrix N (m + 1) m at h2
        have h3 := congrArg (g.1 * ·) h2
        simp only [← Matrix.mul_assoc, orthogonalGroup_mul_transpose, Matrix.one_mul] at h3
        rw [← Matrix.mul_assoc]
        exact h3
      set L := (J)ᵀ * (g.1 * frameMatrix N (m + 1) m)
      set E := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - outer (lastVector m) with hE
      have hET : Eᵀ = E := by rw [hE, transpose_sub, transpose_one, transpose_outer]
      have hEE : E * E = E := by
        rw [hE, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, outer_mul_outer,
          norm_lastVector, one_pow, one_smul, sub_self, sub_zero]
      have hL : Eᵀ * E = Lᵀ * L := by
        have h2 : (J * L)ᵀ * (J * L) = Eᵀ * E := by
          rw [h1, transpose_mul_self_smul, ← frame_mul_one_sub_outer, ← hE, transpose_mul,
            Matrix.mul_assoc, ← Matrix.mul_assoc (J)ᵀ, transpose_frame_mul_frame hN,
            Matrix.one_mul]
        rw [← h2, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J)ᵀ,
          transpose_frame_mul_frame hN, Matrix.one_mul]
      obtain ⟨b, hb⟩ := exists_orthogonalGroup_mul_eq hL
      obtain ⟨B, hBd, hB⟩ : ∃ B : orthogonalGroup (Fin (m + 1)) ℝ, B.1.det = 1 ∧ B.1 * E = L := by
        rcases orthogonalGroup_det b with h | h
        · exact ⟨b, h, hb⟩
        · let R : orthogonalGroup (Fin (m + 1)) ℝ := frameSign (m + 1) m
          have hR : R.1 * E = E := by
            rw [hE, one_sub_outer_lastVector]
            change Matrix.diagonal _ * _ = _
            rw [diagonal_mul_diagonal]
            refine congrArg _ (funext fun i => ?_)
            by_cases hi : (i : ℕ) < m <;> simp [hi]
          have hRd : R.1.det = -1 := by
            change (Matrix.diagonal _).det = _
            rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
            simp
          refine ⟨b * R, ?_, ?_⟩
          · change (b.1 * R.1).det = 1
            rw [Matrix.det_mul, h, hRd]
            norm_num
          · change b.1 * R.1 * E = L
            rw [Matrix.mul_assoc, hR, hb]
      refine ⟨⟨B.1, B.2, hBd⟩, (hcoe _ _).2 ?_⟩
      rw [← frame_mul_one_sub_outer, ← hE, ← Matrix.mul_assoc, extendFrame_mul_frame,
        Matrix.mul_assoc, hB, h1, ← frame_mul_one_sub_outer]
    · rintro ⟨B, hB⟩
      change ((extendFrame hN ⟨B.1, B.2.1⟩ : orthogonalGroup (Fin N) ℝ) :
        orthogonalGroup (Fin N) ℝ ⧸ orthogonalStabilizer N m) = g at hB
      rw [← hB, SetLike.mem_coe]
      intro a ha
      rw [MulAction.Quotient.smul_coe, hcoe]
      change a.1 * (extendFrame hN ⟨B.1, B.2.1⟩).1 * frameMatrix N (m + 1) m = _
      rw [← frame_mul_one_sub_outer, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc a.1, extendFrame_mul_frame, ← Matrix.mul_assoc a.1,
        (mul_frameMatrix_eq_iff hN le_rfl).2 ha]
  rw [hrange]
  exact isPreconnected_range (continuous_quotient_mk'.comp ((continuous_extendFrame hN).comp
    (continuous_subtype_val.subtype_mk _)))

end Frames

/-! ### The collar of the disk -/

section Collar

/-- The radius `1 - t/3` of the points of the collar at height `t ∈ [0, 2]`. -/
def collarRadius (t : Icc (0 : ℝ) 2) : I :=
  ⟨1 - (t : ℝ) / 3, by linarith [t.2.2], by linarith [t.2.1]⟩

theorem continuous_collarRadius : Continuous collarRadius := by
  unfold collarRadius
  fun_prop

variable (k) in
/-- **The collar `(b, t) ↦ (1 - t/3) b`** of `S^k` in `D^{k+1}`. -/
def ballCollar : BoundaryCollar (𝕊 k) (𝔻 k) where
  toFun := ⟨fun p => polar (collarRadius p.2) p.1,
    continuous_polar.comp ((continuous_collarRadius.comp continuous_snd).prodMk continuous_fst)⟩
  isClosedEmbedding := by
    refine Continuous.isClosedEmbedding (ContinuousMap.continuous _) ?_
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    change polar (collarRadius t) b = polar (collarRadius t') b' at h
    have h1 : (collarRadius t : ℝ) = collarRadius t' := by
      rw [← norm_polar _ b, h, norm_polar]
    have h2 : (t : ℝ) = t' := by
      change 1 - (t : ℝ) / 3 = 1 - (t' : ℝ) / 3 at h1
      linarith
    have h3 : (collarRadius t : ℝ) ≠ 0 := by
      change 1 - (t : ℝ) / 3 ≠ 0
      linarith [t.2.2]
    have h4 := congrArg Subtype.val h
    rw [coe_polar, coe_polar, ← h1] at h4
    exact Prod.ext (Subtype.ext (smul_right_injective _ h3 h4)) (Subtype.ext h2)
  isOpen_image_lt := by
    have : (fun p : (𝕊 k) × Icc (0 : ℝ) 2 => polar (collarRadius p.2) p.1) ''
        {p | (p.2 : ℝ) < 2} = {x : 𝔻 k | 1 / 3 < ‖x.1‖} := by
      ext x
      constructor
      · rintro ⟨⟨b, t⟩, ht, rfl⟩
        change 1 / 3 < ‖(polar (collarRadius t) b).1‖
        rw [norm_polar]
        change 1 / 3 < 1 - (t : ℝ) / 3
        change (t : ℝ) < 2 at ht
        linarith
      · intro hx
        change 1 / 3 < ‖x.1‖ at hx
        have hx1 := mem_closedBall_zero_iff.1 x.2
        have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
        refine ⟨(sphereDirection x.1 hx0, ⟨3 * (1 - ‖x.1‖), by linarith, by linarith⟩), ?_, ?_⟩
        · change 3 * (1 - ‖x.1‖) < 2
          linarith
        · apply Subtype.ext
          change (1 - 3 * (1 - ‖x.1‖) / 3) • ‖x.1‖⁻¹ • x.1 = x.1
          rw [show 1 - 3 * (1 - ‖x.1‖) / 3 = ‖x.1‖ by ring, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]
    exact this ▸ isOpen_lt continuous_const (by fun_prop)

/-- The radius `1 - t/3` for `t ∈ [0, 1]`. -/
def unitRadius (t : I) : I :=
  ⟨1 - (t : ℝ) / 3, by linarith [t.2.2], by linarith [t.2.1]⟩

theorem continuous_unitRadius : Continuous unitRadius := by
  unfold unitRadius
  fun_prop

theorem diskCollar_onI (b : 𝕊 k) (t : I) : (ballCollar k).onI (b, t) = polar (unitRadius t) b :=
  rfl

theorem diskStructure_diskCollar_zero (b : 𝕊 k) :
    diskStructure k m N ((ballCollar k).onI (b, 0)) =
      OrbitType.mk (orthogonalStabilizer N m) := by
  refine diskStructure_of_norm_eq ?_
  rw [diskCollar_onI, norm_polar]
  simp [unitRadius]

theorem diskStructure_of_ne (x : 𝔻 k) (hx : ∀ b, x ≠ (ballCollar k).onI (b, 0)) :
    diskStructure k m N x = OrbitType.mk (orthogonalStabilizer N (m + 1)) := by
  refine diskStructure_of_norm_ne fun h => hx ⟨x.1, mem_sphere_zero_iff_norm.2 h⟩ ?_
  apply Subtype.ext
  rw [diskCollar_onI, coe_polar]
  simp [unitRadius]

theorem diskCollar_mem_regular_iff (b : 𝕊 k) (t : I) :
    (ballCollar k).onI (b, t) ∈ (ballCollar k).regular ↔ t = 1 := by
  rw [BoundaryCollar.regular, mem_compl_iff, (ballCollar k).injective_onI.mem_set_image]
  change ¬ (t : ℝ) < 1 ↔ _
  rw [not_lt]
  exact ⟨fun h => Subtype.ext (le_antisymm t.2.2 h), fun h => h ▸ le_rfl⟩

end Collar

end TopComb

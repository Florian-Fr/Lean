module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.LinearCombination
public import TopComb.Rigidity.Basic

/-!
# The dimension of the trivial motions and the rank of the rigidity matrix

Let `p : V → Fin d → K` be a framework over a field `K`.

* `TopComb.Rigidity.finrank_trivialMotions`: the space of trivial motions has dimension
  `C(d + 1, 2)` if `d` of the vertices are affinely independent, and
  `TopComb.Rigidity.finrank_trivialMotions_le`: its dimension is at most `C(d + 1, 2)` for every
  framework.
* `TopComb.Rigidity.finrank_motions_add_rank`: the dimension of the space of motions and the rank of
  the rigidity matrix have the sum `d |V|`.
* `TopComb.Rigidity.isInfinitesimallyRigid_iff_rank_add`: if `d` vertices are affinely independent,
  the framework is infinitesimally rigid if and only if the rank of the rigidity matrix is
  `d |V| - C(d + 1, 2)`.
* `TopComb.Rigidity.IsInfinitesimallyRigid.mul_card_le`: in this case `d |V| ≤ |E| + C(d + 1, 2)`,
  and `TopComb.Rigidity.IsInfinitesimallyRigid.finrank_stresses`: the space of stresses has the
  dimension `|E| + C(d + 1, 2) - d |V|`.
* `TopComb.Rigidity.isInfinitesimallyRigid_top`: the complete graph on affinely independent points
  is infinitesimally rigid.
-/

@[expose] public section

open Matrix Module

namespace TopComb.Rigidity

variable {V : Type*} {d : ℕ} {K : Type*} [Field K]

/-! ### Linear algebra -/

/-- If `w` is a linearly independent family of at least `d - 1` vectors of `K^d`, there is a vector
`z` such that a vector orthogonal to `z` and to each `w i` vanishes. -/
theorem exists_forall_dotProduct_eq_zero {ι : Type*} [Fintype ι] {w : ι → Fin d → K}
    (hw : LinearIndependent K w) (hι : d ≤ Fintype.card ι + 1) :
    ∃ z : Fin d → K, ∀ y, (∀ i, w i ⬝ᵥ y = 0) → z ⬝ᵥ y = 0 → y = 0 := by
  have hcard : finrank K (Submodule.span K (Set.range w)) = Fintype.card ι :=
    finrank_span_eq_card hw
  obtain ⟨z, hz⟩ : ∃ z : Fin d → K, Submodule.span K (Set.range w) ⊔ Submodule.span K {z} = ⊤ := by
    by_cases h : Submodule.span K (Set.range w) = ⊤
    · exact ⟨0, by rw [h, top_sup_eq]⟩
    · obtain ⟨z, -, hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
      refine ⟨z, Submodule.eq_top_of_finrank_eq ?_⟩
      have hlt : Submodule.span K (Set.range w) <
          Submodule.span K (Set.range w) ⊔ Submodule.span K {z} :=
        left_lt_sup.mpr fun hle => hz (hle (Submodule.mem_span_singleton_self z))
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := Submodule.finrank_le
        (Submodule.span K (Set.range w) ⊔ Submodule.span K {z})
      rw [finrank_fin_fun] at h2 ⊢
      omega
  refine ⟨z, fun y hy hzy => dotProduct_eq_zero y fun x => ?_⟩
  let f : (Fin d → K) →ₗ[K] K := dotProductEquiv K (Fin d) y
  have hle : Submodule.span K (Set.range w) ⊔ Submodule.span K {z} ≤ LinearMap.ker f := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact (dotProduct_comm _ _).trans (hy i)
    · rintro _ rfl
      exact (dotProduct_comm _ _).trans hzy
  exact hle (hz ▸ Submodule.mem_top (x := x))

/-- A linearly independent family of vectors of `K^d` has a dual family. -/
theorem exists_dual_family {ι : Type*} [Finite ι] [DecidableEq ι] {w : ι → Fin d → K}
    (hw : LinearIndependent K w) :
    ∃ u : ι → Fin d → K, ∀ i j, u i ⬝ᵥ w j = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination K w)
    (LinearMap.ker_eq_bot.mpr hw.fintypeLinearCombination_injective)
  refine ⟨fun i => (dotProductEquiv K (Fin d)).symm ((LinearMap.proj i).comp h), fun i j => ?_⟩
  have h1 := LinearEquiv.apply_symm_apply (dotProductEquiv K (Fin d)) ((LinearMap.proj i).comp h)
  have h2 := LinearMap.congr_fun h1 (w j)
  have h3 := LinearMap.congr_fun hh (Pi.single j 1)
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h3
  refine h2.trans ?_
  rw [LinearMap.comp_apply, h3, LinearMap.proj_apply, LinearMap.id_apply, Pi.single_apply]

/-- A trivial motion that vanishes at `d` affinely independent points of `K^d` is zero. -/
theorem eq_zero_of_affineIndependent {ι : Type*} [Fintype ι] {q : ι → Fin d → K}
    (hq : AffineIndependent K q) (hι : d ≤ Fintype.card ι) {A : Matrix (Fin d) (Fin d) K}
    (hA : A ∈ alternatingMatrices d K) {b : Fin d → K} (h : ∀ i, A *ᵥ q i + b = 0) :
    A = 0 ∧ b = 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (hd.trans_le hι)
  have hli := (affineIndependent_iff_linearIndependent_vsub K q i₀).mp hq
  have hAw : ∀ i : {x // x ≠ i₀}, A *ᵥ (q i -ᵥ q i₀) = 0 := fun i => by
    rw [vsub_eq_sub, Matrix.mulVec_sub, ← add_sub_add_right_eq_sub _ _ b, h, h, sub_zero]
  obtain ⟨z, hz⟩ := exists_forall_dotProduct_eq_zero hli (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
  have hAz : A *ᵥ z = 0 := hz _ (fun i => by
    rw [dotProduct_mulVec_comm hA, hAw, dotProduct_zero, neg_zero]) (dotProduct_mulVec_self hA z)
  have hA0 : ∀ x, A *ᵥ x = 0 := fun x => hz _ (fun i => by
    rw [dotProduct_mulVec_comm hA, hAw, dotProduct_zero, neg_zero]) (by
    rw [dotProduct_mulVec_comm hA, hAz, dotProduct_zero, neg_zero])
  refine ⟨Matrix.ext_of_mulVec_single fun i => by rw [hA0, Matrix.zero_mulVec], ?_⟩
  have := h i₀
  rwa [hA0, zero_add] at this

/-! ### The dimension of the space of trivial motions -/

/-- An alternating matrix is determined by the entries above the diagonal. -/
def alternatingEquiv : alternatingMatrices d K ≃ₗ[K] ({x : Fin d × Fin d // x.1 < x.2} → K) where
  toFun A x := A.1 x.1.1 x.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨Matrix.of fun i j => if h : i < j then a ⟨(i, j), h⟩ else
      if h : j < i then -a ⟨(j, i), h⟩ else 0, fun i => by simp, fun i j => by
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]⟩
  left_inv A := by
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [A.2.1 i]
    · simp [h, h.not_gt, A.2.2 i j]
  right_inv a := by
    funext x
    simp [x.2]

theorem card_pairs_lt (d : ℕ) : Fintype.card {x : Fin d × Fin d // x.1 < x.2} = d.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  have : ∀ j : Fin d, ∑ i : Fin d, (if i < j then 1 else 0) = (j : ℕ) := fun j => by
    rw [← Finset.card_filter, ← Fin.card_Iio j]
    exact congrArg Finset.card (Finset.ext fun i => by simp)
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]

/-- The space of alternating `d × d`-matrices has dimension `C(d, 2)`. -/
theorem finrank_alternatingMatrices : finrank K (alternatingMatrices d K) = d.choose 2 := by
  rw [alternatingEquiv.finrank_eq, finrank_fintype_fun_eq_card, card_pairs_lt]

/-- The trivial motion of the framework `p` that is given by an alternating matrix and a vector. -/
def trivialMotionMap (p : V → Fin d → K) :
    alternatingMatrices d K × (Fin d → K) →ₗ[K] V → Fin d → K where
  toFun x v := x.1.1 *ᵥ p v + x.2
  map_add' x y := by
    funext v
    change (x.1.1 + y.1.1) *ᵥ p v + (x.2 + y.2) = (x.1.1 *ᵥ p v + x.2) + (y.1.1 *ᵥ p v + y.2)
    rw [Matrix.add_mulVec]
    abel
  map_smul' c x := by
    funext v
    change (c • x.1.1) *ᵥ p v + c • x.2 = c • (x.1.1 *ᵥ p v + x.2)
    rw [Matrix.smul_mulVec, smul_add]

theorem range_trivialMotionMap (p : V → Fin d → K) :
    LinearMap.range (trivialMotionMap p) = trivialMotions p := by
  ext m
  constructor
  · rintro ⟨⟨A, b⟩, rfl⟩
    exact ⟨A, A.2, b, fun _ => rfl⟩
  · rintro ⟨A, hA, b, h⟩
    exact ⟨(⟨A, hA⟩, b), funext fun v => (h v).symm⟩

theorem finrank_alternatingMatrices_prod :
    finrank K (alternatingMatrices d K × (Fin d → K)) = (d + 1).choose 2 := by
  rw [finrank_prod, finrank_alternatingMatrices, finrank_fin_fun, Nat.choose_succ_succ' d 1,
    Nat.choose_one_right, add_comm]

/-- The space of trivial motions has dimension at most `C(d + 1, 2)`. -/
theorem finrank_trivialMotions_le (p : V → Fin d → K) :
    finrank K (trivialMotions p) ≤ (d + 1).choose 2 := by
  rw [← range_trivialMotionMap, ← finrank_alternatingMatrices_prod (K := K)]
  exact LinearMap.finrank_range_le _

/-- The space of trivial motions has dimension `C(d + 1, 2)` if `d` vertices are affinely
independent. -/
theorem finrank_trivialMotions {p : V → Fin d → K} {ι : Type*} [Fintype ι] {v : ι → V}
    (hv : AffineIndependent K (p ∘ v)) (hι : d ≤ Fintype.card ι) :
    finrank K (trivialMotions p) = (d + 1).choose 2 := by
  rw [← range_trivialMotionMap, ← finrank_alternatingMatrices_prod (K := K)]
  refine LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_))
  rintro ⟨⟨A, hA⟩, b⟩ h
  obtain ⟨rfl, rfl⟩ := eq_zero_of_affineIndependent hv hι hA fun i => congrFun h (v i)
  rfl

/-! ### The rank of the rigidity matrix -/

section Rank

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : V → Fin d → K}

variable (G p) in
theorem map_curry_ker_rigidityMatrix :
    (LinearMap.ker (rigidityMatrix G p).mulVecLin).map (LinearEquiv.curry K K V
      (Fin d)).toLinearMap =
      motions G p := by
  ext m
  rw [← rigidityMatrix_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · exact fun h => ⟨fun x => m x.1 x.2, h, rfl⟩

variable (G p) in
/-- The dimension of the space of infinitesimal motions and the rank of the rigidity matrix have the
sum `d |V|`. -/
theorem finrank_motions_add_rank :
    finrank K (motions G p) + (rigidityMatrix G p).rank = d * Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix G p).mulVecLin
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h
  rw [← map_curry_ker_rigidityMatrix, LinearEquiv.finrank_map_eq, Matrix.rank, add_comm, h,
    mul_comm]

omit [DecidableEq V] in
theorem isInfinitesimallyRigid_iff_finrank_le :
    IsInfinitesimallyRigid G p ↔ finrank K (motions G p) ≤ finrank K (trivialMotions p) :=
  ⟨fun h => Submodule.finrank_mono h, fun h =>
    (Submodule.eq_of_le_of_finrank_le (trivialMotions_le G p) h).ge⟩

/-- **The rank of the rigidity matrix.** If `d` vertices are affinely independent, the framework is
infinitesimally rigid if and only if the rigidity matrix has the rank `d |V| - C(d + 1, 2)`. -/
theorem isInfinitesimallyRigid_iff_rank_add {ι : Type*} [Fintype ι] {v : ι → V}
    (hv : AffineIndependent K (p ∘ v)) (hι : d ≤ Fintype.card ι) :
    IsInfinitesimallyRigid G p ↔
      (rigidityMatrix G p).rank + (d + 1).choose 2 = d * Fintype.card V := by
  have h1 := finrank_motions_add_rank G p
  have h2 := finrank_trivialMotions hv hι
  have h3 := Submodule.finrank_mono (trivialMotions_le G p)
  rw [isInfinitesimallyRigid_iff_finrank_le]
  omega

variable [Fintype G.edgeSet]

/-- An infinitesimally rigid framework has at least `d |V| - C(d + 1, 2)` edges. -/
theorem IsInfinitesimallyRigid.mul_card_le (h : IsInfinitesimallyRigid G p) :
    d * Fintype.card V ≤ Fintype.card G.edgeSet + (d + 1).choose 2 := by
  have h1 := finrank_motions_add_rank G p
  have h2 := (isInfinitesimallyRigid_iff_finrank_le.mp h).trans (finrank_trivialMotions_le p)
  have h3 := (rigidityMatrix G p).rank_le_card_height
  omega

variable (G p) in
/-- The dimension of the space of stresses and the rank of the rigidity matrix have the sum `|E|`.
-/
theorem finrank_stresses_add_rank :
    finrank K (stresses G p) + (rigidityMatrix G p).rank = Fintype.card G.edgeSet := by
  have h := LinearMap.finrank_range_add_finrank_ker (rigidityMatrix G p).vecMulLinear
  rw [finrank_fintype_fun_eq_card] at h
  rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose, stresses, add_comm, h]

/-- **The dimension of the space of stresses** of an infinitesimally rigid framework with `d`
affinely independent vertices is `|E| - d |V| + C(d + 1, 2)`. -/
theorem IsInfinitesimallyRigid.finrank_stresses (h : IsInfinitesimallyRigid G p) {ι : Type*}
    [Fintype ι] {v : ι → V} (hv : AffineIndependent K (p ∘ v)) (hι : d ≤ Fintype.card ι) :
    finrank K (stresses G p) + d * Fintype.card V =
      Fintype.card G.edgeSet + (d + 1).choose 2 := by
  have h1 := finrank_stresses_add_rank G p
  have h2 := (isInfinitesimallyRigid_iff_rank_add hv hι).mp h
  omega

omit [Fintype V] [DecidableEq V] in
theorem rigidityRow_apply_self {R : Type*} [CommRing R] [DecidableEq V] (p : V → Fin d → R)
    {u v : V} (h : u ≠ v) (i : Fin d) : rigidityRow p s(u, v) (u, i) = p u i - p v i := by
  simp [rigidityRow_mk, h]

omit [Fintype V] in
/-- **Equilibrium stresses.** A function `ω` on the edges is a stress if and only if
`∑_{v ~ u} ω(uv) (p u - p v) = 0` at each vertex `u`. -/
theorem mem_stresses_iff [Fintype V] [DecidableRel G.Adj] {ω : G.edgeSet → K} :
    ω ∈ stresses G p ↔
      ∀ u, ∑ v : V, (if h : G.Adj u v then ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ • (p u - p v) else 0) =
        0 := by
  have key : ∀ u i, (ω ᵥ* rigidityMatrix G p) (u, i) =
      (∑ v : V, (if h : G.Adj u v then ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ • (p u - p v) else 0))
        i := by
    intro u i
    rw [Matrix.vecMul, dotProduct, Finset.sum_apply]
    have h0 : ∀ e : G.edgeSet, u ∉ e.1 → ω e * rigidityMatrix G p e (u, i) = 0 := by
      rintro ⟨e, he⟩ hu
      induction e with | _ a b => ?_
      rw [Sym2.mem_iff, not_or] at hu
      change ω _ * rigidityRow p s(a, b) (u, i) = 0
      rw [rigidityRow_mk]
      simp [hu.1, hu.2]
    symm
    refine Finset.sum_bij_ne_zero (fun v _ hv => ⟨s(u, v), by
      by_contra h
      exact hv (by rw [dite_eq_right (fun h' => h (G.mem_edgeSet.mpr h')), Pi.zero_apply])⟩)
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro v _ _ w _ _ h
      exact Sym2.congr_right.mp (congrArg Subtype.val h)
    · intro e _ he
      have hu : u ∈ e.1 := by
        by_contra hu
        exact he (h0 e hu)
      obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hu
      have hadj : G.Adj u v := by
        have := e.2
        rwa [hv] at this
      have hee : e = ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ := Subtype.ext hv
      subst hee
      refine ⟨v, Finset.mem_univ _, ?_, rfl⟩
      rw [dite_eq_left hadj, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        ← rigidityRow_apply_self p hadj.ne]
      exact he
    · intro v _ hv
      have hadj : G.Adj u v := by
        by_contra h
        exact hv (by rw [dite_eq_right h, Pi.zero_apply])
      rw [rigidityMatrix_apply, rigidityRow_apply_self p hadj.ne]
      exact congrFun (dite_eq_left hadj) i
  constructor
  · intro h u
    funext i
    rw [← key, show ω ᵥ* rigidityMatrix G p = 0 from h]
    rfl
  · intro h
    refine LinearMap.mem_ker.mpr (funext fun x => ?_)
    exact (key x.1 x.2).trans (by rw [h x.1]; rfl)

end Rank

/-! ### Complete graphs -/

/-- **The complete graph on affinely independent points is infinitesimally rigid.** -/
theorem isInfinitesimallyRigid_top [Finite V] {p : V → Fin d → K} (hp : AffineIndependent K p) :
    IsInfinitesimallyRigid ⊤ p := by
  classical
  intro m hm
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact ⟨0, zero_mem _, 0, fun v => hV.elim v⟩
  have hm' : ∀ u v, (p u - p v) ⬝ᵥ (m u - m v) = 0 := fun u v => by
    rcases eq_or_ne u v with rfl | h
    · rw [sub_self, zero_dotProduct]
    · exact hm u v h
  have := Fintype.ofFinite V
  let I := {x // x ≠ o}
  let w : I → Fin d → K := fun i => p i - p o
  let n : I → Fin d → K := fun i => m i - m o
  have hw : LinearIndependent K w := (affineIndependent_iff_linearIndependent_vsub K p o).mp hp
  have h1 : ∀ i, w i ⬝ᵥ n i = 0 := fun i => hm' i o
  have h2 : ∀ i j, n i ⬝ᵥ w j = -(n j ⬝ᵥ w i) := fun i j => by
    have h := hm' i j
    rw [← sub_sub_sub_cancel_right (p i) (p j) (p o), ← sub_sub_sub_cancel_right (m i) (m j)
      (m o)] at h
    change (w i - w j) ⬝ᵥ (n i - n j) = 0 at h
    have h3 := h1 i
    have h4 := h1 j
    rw [sub_dotProduct, dotProduct_sub (w i), dotProduct_sub (w j), h3, h4, zero_sub, sub_zero] at h
    rw [dotProduct_comm (n i), dotProduct_comm (n j)]
    linear_combination -h
  obtain ⟨u, hu⟩ := exists_dual_family hw
  let A : Matrix (Fin d) (Fin d) K := (∑ i, Matrix.vecMulVec (n i) (u i)) -
    (∑ i, Matrix.vecMulVec (u i) (n i)) +
      ∑ i, ∑ j, (n i ⬝ᵥ w j) • Matrix.vecMulVec (u i) (u j)
  have hA : A ∈ alternatingMatrices d K := by
    refine add_mem ?_ ?_
    · have : (∑ i, Matrix.vecMulVec (u i) (n i)) = (∑ i, Matrix.vecMulVec (n i) (u i))ᵀ := by
        rw [Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun i _ => (Matrix.transpose_vecMulVec _ _).symm
      rw [this]
      exact sub_transpose_mem _
    · refine ⟨fun a => ?_, fun a b => ?_⟩
      · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        rw [← Fintype.sum_prod_type' (f := fun i j => n i ⬝ᵥ w j * (u i a * u j a))]
        refine Finset.sum_involution (fun x _ => (x.2, x.1)) (fun x _ => ?_) (fun x _ hx h => hx ?_)
          (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
        · rw [h2 x.1 x.2]
          ring
        · have : x.1 = x.2 := congrArg Prod.snd h
          rw [← this, dotProduct_comm, h1, zero_mul]
      · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h2 j i]
        ring
  have hvec : ∀ a b x : Fin d → K, Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := fun a b x => by
    rw [Matrix.vecMulVec_mulVec]
    exact funext fun i => mul_comm _ _
  have hAw : ∀ j, A *ᵥ w j = n j := by
    intro j
    simp only [A, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      hvec, hu, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      smul_ite, smul_zero]
    abel
  refine ⟨A, hA, m o - A *ᵥ p o, fun v => ?_⟩
  rcases eq_or_ne v o with rfl | hv
  · abel
  · have h := hAw ⟨v, hv⟩
    rw [show w ⟨v, hv⟩ = p v - p o from rfl, Matrix.mulVec_sub] at h
    rw [show n ⟨v, hv⟩ = m v - m o from rfl] at h
    rw [eq_add_of_sub_eq h.symm]
    abel

end TopComb.Rigidity

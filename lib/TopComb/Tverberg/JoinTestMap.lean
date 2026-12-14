module

public import TopComb.Prime.Cyclic
public import TopComb.Prescribable.Complex
public import TopComb.Basic.Continuity
public import TopComb.Volovikov.Ozaydin

@[expose] public section

/-!
# The test map on the join of `p` copies of a simplex

The join `(Δ_n)^{*p}` of `p` copies of `Δ_n` is recorded, like the deleted join `J p n`, by
`z i = λᵢ xᵢ` for the point `λ₁x₁ + ⋯ + λ_p x_p` (`λᵢ ≥ 0`, `∑ λᵢ = 1`, `xᵢ ∈ Δ_n`): the set
`SimplexJoin p n` of nonnegative `z` with total sum one. The supports of the `z i` need not be
disjoint. For a map `f : Δ_n → ℝ^d` the test map of arXiv:2005.05251, proof of Theorem 4.3, is

  `Φ(λ₁x₁ + ⋯ + λ_p x_p) = (λ₁, λ₁ f(x₁), …, λ_p, λ_p f(x_p))`,

`simplexJoinTestMap f z i = (λᵢ, λᵢ f(z i / λᵢ))` with `λᵢ = ∑_v z i v` (and `0` in place of
`λᵢ f(⋯)` where `λᵢ = 0`).

* `continuousOn_simplexJoinTestMap`: it is continuous on `SimplexJoin p n` when `f` is continuous
  on `Δ_n` (`λᵢ f(⋯)` tends to `0` with `λᵢ`, as `f` is bounded on the compact simplex);
* `simplexJoinTestMap_tupAct`: it is equivariant for the permutations of the `p` copies;
* `imagesMeet_of_simplexJoinTestMap_eq`: if its `p` entries agree at `z`, then all `λᵢ = 1/p`,
  the supports of the `z i` are nonempty faces, and their images under `f` meet;
* `exists_imagesMeet_of_cyclic`: Dold's theorem for `ℤ/p` turns a `((p−1)(d+1) − 1)`-connected
  `ℤ/p`-space mapping equivariantly to `SimplexJoin p n` into `p` faces with meeting images whose
  supports come from the space (the argument of Theorems 3.1 and 4.3 of arXiv:2005.05251).
-/

noncomputable section

open Finset

namespace TopComb

variable {p n d : ℕ}

/-- The join `(Δ_n)^{*p}` of `p` copies of `Δ_n`: `z i = λᵢ xᵢ` with `λᵢ ≥ 0`, `∑ λᵢ = 1` and
`xᵢ ∈ Δ_n`; that is, `z ≥ 0` with total sum one. -/
def SimplexJoin (p n : ℕ) : Set (Fin p → Fin (n + 1) → ℝ) :=
  {z | (∀ i v, 0 ≤ z i v) ∧ ∑ i, ∑ v, z i v = 1}

/-- The deleted join is a subset of the join. -/
theorem J_subset_simplexJoin : J p n ⊆ SimplexJoin p n := fun _ hz => ⟨hz.1, hz.2.1⟩

/-- The weight `λᵢ = ∑_v z i v` of the `i`-th copy. -/
def joinWeight (z : Fin p → Fin (n + 1) → ℝ) (i : Fin p) : ℝ := ∑ v, z i v

/-- The test map `z ↦ (λᵢ, λᵢ f(z i / λᵢ))ᵢ` of arXiv:2005.05251, proof of Theorem 4.3. -/
def simplexJoinTestMap (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (z : Fin p → Fin (n + 1) → ℝ) :
    Fin p → Fin (d + 1) → ℝ :=
  fun i => Fin.cons (joinWeight z i)
    (if 0 < joinWeight z i then joinWeight z i • f ((joinWeight z i)⁻¹ • z i) else 0)

theorem continuous_joinWeight (i : Fin p) :
    Continuous fun z : Fin p → Fin (n + 1) → ℝ => joinWeight z i := by
  unfold joinWeight
  fun_prop

theorem joinWeight_nonneg {z : Fin p → Fin (n + 1) → ℝ} (hz : z ∈ SimplexJoin p n) (i : Fin p) :
    0 ≤ joinWeight z i :=
  sum_nonneg fun v _ => hz.1 i v

/-- The normalized copy `z i / λᵢ` is a point of `Δ_n` when `λᵢ > 0`. -/
theorem inv_smul_mem_simplex {z : Fin p → Fin (n + 1) → ℝ} (hz : z ∈ SimplexJoin p n)
    {i : Fin p} (hi : 0 < joinWeight z i) : (joinWeight z i)⁻¹ • z i ∈ Simplex n := by
  refine ⟨fun v => mul_nonneg (inv_nonneg.2 hi.le) (hz.1 i v), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hi.ne'

/-- **Continuity of the join test map** on `(Δ_n)^{*p}`, for `f` continuous on `Δ_n`. -/
theorem continuousOn_simplexJoinTestMap {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) :
    ContinuousOn (simplexJoinTestMap (p := p) f) (SimplexJoin p n) := by
  obtain ⟨C, hC⟩ := norm_le_of_isCompact_continuousOn (isCompact_Simplex n) hf
  refine continuousOn_pi.2 fun i => ?_
  have hw : ContinuousOn (fun z : Fin p → Fin (n + 1) → ℝ => joinWeight z i) (SimplexJoin p n) :=
    (continuous_joinWeight i).continuousOn
  have hn : ContinuousOn (fun z : Fin p → Fin (n + 1) → ℝ => (joinWeight z i)⁻¹ • z i)
      {z | z ∈ SimplexJoin p n ∧ 0 < joinWeight z i} :=
    ((continuous_joinWeight i).continuousOn.inv₀
      fun z (hz : z ∈ {z | z ∈ SimplexJoin p n ∧ 0 < joinWeight z i}) => hz.2.ne').smul
      (continuous_apply i).continuousOn
  have hg : ContinuousOn (fun z : Fin p → Fin (n + 1) → ℝ => f ((joinWeight z i)⁻¹ • z i))
      {z | z ∈ SimplexJoin p n ∧ 0 < joinWeight z i} :=
    hf.comp hn fun z hz => inv_smul_mem_simplex hz.1 hz.2
  have hs := continuousOn_ite_pos_smul hw
    (fun z (hz : z ∈ SimplexJoin p n) => joinWeight_nonneg hz i) hg
    (fun z (hz : z ∈ SimplexJoin p n) hpos => hC _ (inv_smul_mem_simplex hz hpos))
  refine continuousOn_pi.2 fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · simpa only [simplexJoinTestMap, Fin.cons_zero] using hw
  · simp only [simplexJoinTestMap, Fin.cons_succ]
    exact (continuous_apply k).comp_continuousOn hs

theorem joinWeight_tupAct (π : Equiv.Perm (Fin p)) (z : Fin p → Fin (n + 1) → ℝ) (i : Fin p) :
    joinWeight (tupAct π z) i = joinWeight z (π.symm i) := rfl

/-- **Equivariance of the join test map** for the permutations of the copies. -/
theorem simplexJoinTestMap_tupAct (π : Equiv.Perm (Fin p)) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (z : Fin p → Fin (n + 1) → ℝ) :
    simplexJoinTestMap f (tupAct π z) = tupAct π (simplexJoinTestMap f z) := rfl

theorem tupAct_mem_simplexJoin (π : Equiv.Perm (Fin p)) {z : Fin p → Fin (n + 1) → ℝ}
    (hz : z ∈ SimplexJoin p n) : tupAct π z ∈ SimplexJoin p n :=
  ⟨fun i v => hz.1 _ v, by rw [← hz.2]; exact Equiv.sum_comp π.symm fun i => ∑ v, z i v⟩

/-- **The diagonal of the join test map**: if the `p` entries of `simplexJoinTestMap f z` agree,
then every `λᵢ` is `1/p`, the supports of the `z i` are nonempty, and their images under `f`
meet (arXiv:2005.05251, proof of Theorem 4.3). -/
theorem imagesMeet_of_simplexJoinTestMap_eq {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    {z : Fin p → Fin (n + 1) → ℝ} (hz : z ∈ SimplexJoin p n)
    (heq : ∀ i j, simplexJoinTestMap f z i = simplexJoinTestMap f z j) :
    (∀ i, (supp (z i)).Nonempty) ∧ ImagesMeet f fun i => supp (z i) := by
  classical
  have hw : ∀ i j, joinWeight z i = joinWeight z j := fun i j => by
    simpa only [simplexJoinTestMap, Fin.cons_zero] using congrFun (heq i j) 0
  -- The weights agree and sum to one, so `p ≥ 1` and every weight is positive.
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [SimplexJoin] at hz
    · exact hp
  let i₀ : Fin p := ⟨0, hp⟩
  have hsum : (p : ℝ) * joinWeight z i₀ = 1 :=
    calc (p : ℝ) * joinWeight z i₀ = ∑ _i : Fin p, joinWeight z i₀ := by simp
      _ = ∑ i, joinWeight z i := Finset.sum_congr rfl fun i _ => (hw i i₀).symm
      _ = 1 := hz.2
  have hpos : ∀ i, 0 < joinWeight z i := fun i => by
    rw [hw i i₀]
    by_contra h
    push Not at h
    have : (p : ℝ) * joinWeight z i₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  let x : Fin p → Fin (n + 1) → ℝ := fun i => (joinWeight z i)⁻¹ • z i
  have hx : ∀ i, x i ∈ Simplex n := fun i => inv_smul_mem_simplex hz (hpos i)
  have hsupp : ∀ i, supp (x i) = supp (z i) := fun i => by
    ext v
    simp only [mem_supp, x, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.2, fun h => ⟨inv_ne_zero (hpos i).ne', h⟩⟩
  have hf : ∀ i, f (x i) = f (x i₀) := fun i => by
    have h := congrFun (heq i i₀)
    have hk : ∀ k : Fin d, joinWeight z i • f (x i) k = joinWeight z i₀ • f (x i₀) k := by
      intro k
      have := h k.succ
      simp only [simplexJoinTestMap, Fin.cons_succ, hpos, ↓reduceIte, Pi.smul_apply] at this
      exact this
    funext k
    have := hk k
    rw [hw i i₀, smul_eq_mul, smul_eq_mul] at this
    exact mul_left_cancel₀ (hpos i₀).ne' this
  refine ⟨fun i => hsupp i ▸ supp_nonempty_of_mem_Simplex (hx i),
    f (x i₀), fun i => ⟨x i, ?_, hf i⟩⟩
  show x i ∈ face (supp (z i))
  rw [← hsupp i]
  exact mem_face_supp (hx i)

/-- **Faces with meeting images from a `ℤ/p`-space** (Dold's theorem with the join test map; the
argument of Theorems 3.1 and 4.3 of arXiv:2005.05251): let `p` be prime and let `X` be a
`((p−1)(d+1) − 1)`-connected space with a continuous action of `ℤ/p = ⟨(0 1 ⋯ p−1)⟩` and a
continuous equivariant map `ι : X → (Δ_n)^{*p}`. For every map `f : Δ_n → ℝ^d` there is `x ∈ X`
such that the supports of the `p` coordinates of `ι x` are nonempty faces whose images meet. -/
theorem exists_imagesMeet_of_cyclic (hp : p.Prime) {X : Type} [TopologicalSpace X]
    [MulAction (Subgroup.zpowers (finRotate p)) X]
    [ContinuousConstSMul (Subgroup.zpowers (finRotate p)) X]
    (hX : TopologicalSpace.IsConnBelow ((p - 1) * (d + 1)) X)
    {ι : X → Fin p → Fin (n + 1) → ℝ} (hι : Continuous ι) (hιS : ∀ x, ι x ∈ SimplexJoin p n)
    (hιe : ∀ (h : Subgroup.zpowers (finRotate p)) (x : X),
      ι (h • x) = tupAct (h : Equiv.Perm (Fin p)) (ι x))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) :
    ∃ x, (∀ i, (supp (ι x i)).Nonempty) ∧ ImagesMeet f fun i => supp (ι x i) := by
  have hpos : 0 < (p - 1) * (d + 1) := Nat.mul_pos (by have := hp.two_le; omega) (by omega)
  have hconn : TopologicalSpace.IsNConnected ((p - 1) * (d + 1) - 1) X :=
    isConnBelow_succ_iff_isNConnected.1 (by rwa [Nat.sub_add_cancel hpos])
  obtain ⟨x, hx⟩ := exists_eq_zero_of_cyclic_map hp
    (g := fun x => pr (simplexJoinTestMap f (ι x)))
    (continuous_pr.comp ((continuousOn_simplexJoinTestMap hf).comp_continuous hι hιS))
    (fun x => pr_mem_W _) (fun h x => by simp only [hιe, simplexJoinTestMap_tupAct, pr_tupAct])
    hconn
  exact ⟨x, imagesMeet_of_simplexJoinTestMap_eq (hιS x) (pr_eq_zero_iff.1 hx)⟩

end TopComb

end

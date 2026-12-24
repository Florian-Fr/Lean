module

public import TopComb.EquivariantHomotopy.StableSplittingLie.ClosedExhaustion

/-!
# Exhaustions for unions of families of subgroups

Let `𝔉₀ ⊆ 𝔉₁ ⊆ ⋯` be sets of subgroups of the topological group `G` and let `E` be a numerable
`G`-space for the union `⋃ 𝔉_n`. Then `E` has an exhaustion by closed `G`-subspaces `E_n` such that
`E_n` is `𝔉_n`-numerable (`TopComb.IsFamilyNumerable.exists_closedExhaustion`): for an invariant
partition of unity `(t_j)`, where the support of `t_j` has a `G`-map to `G/H_j`, let `E_n` be the
set of all points at which the sum of the functions `t_j` with `H_j ∈ 𝔉_n` is at least `1/(n + 1)`.

This is used in the proof of the splitting theorem of T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, II.(7.7).
-/

@[expose] public section

noncomputable section

open Set Function Topology

namespace TopComb

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {E : Type u} [TopologicalSpace E]
  [MulAction G E]

/-- **Exhaustions for unions of families.** A numerable `G`-space for the union of the increasing
sequence of the sets `𝔉_n` of subgroups has an exhaustion by closed `G`-subspaces `E_n` such that
`E_n` is `𝔉_n`-numerable. -/
theorem IsFamilyNumerable.exists_closedExhaustion {𝔉 : ℕ → Set (Subgroup G)} (h𝔉 : Monotone 𝔉)
    (hE : IsFamilyNumerable (⋃ n, 𝔉 n) E) :
    ∃ Z : ClosedExhaustion G E, ∀ n, IsFamilyNumerable (𝔉 n) (Z.stage n) := by
  classical
  obtain ⟨J, U, H, f, t, hUo, hH, hfc, hfe, htU, hti⟩ := hE
  -- the sum of the functions which belong to `𝔉_n`
  let s (n : ℕ) (x : E) : ℝ := ∑ᶠ j : {j // H j ∈ 𝔉 n}, t j x
  have hlf (n : ℕ) : LocallyFinite fun j : {j // H j ∈ 𝔉 n} ↦ support (t j) :=
    t.locallyFinite.comp_injective Subtype.val_injective
  have hsc (n : ℕ) : Continuous (s n) := continuous_finsum (fun j ↦ (t j).continuous) (hlf n)
  have hsi (n : ℕ) (g : G) (x : E) : s n (g • x) = s n x := finsum_congr fun j ↦ hti j g x
  have hfin (n : ℕ) (x : E) : (support fun j : {j // H j ∈ 𝔉 n} ↦ t j x).Finite :=
    (hlf n).point_finite x
  have hs (n : ℕ) (x : E) : s n x = ∑ᶠ j, if H j ∈ 𝔉 n then t j x else 0 :=
    (finsum_subtype_eq_finsum_cond (f := fun j ↦ t j x) fun j ↦ H j ∈ 𝔉 n).trans
      (finsum_congr fun j ↦ finsum_eq_if)
  have hfin' (n : ℕ) (x : E) : (support fun j ↦ if H j ∈ 𝔉 n then t j x else 0).Finite :=
    (t.locallyFinite.point_finite x).subset fun j hj h ↦ hj (by
      change (if H j ∈ 𝔉 n then t j x else 0) = 0
      rw [show t j x = 0 from h, ite_self])
  have hnn (n : ℕ) (x : E) (j : J) : 0 ≤ if H j ∈ 𝔉 n then t j x else 0 := by
    split_ifs
    exacts [t.nonneg j x, le_rfl]
  have hmono {n m : ℕ} (h : n ≤ m) (x : E) : s n x ≤ s m x := by
    rw [hs, hs]
    refine finsum_le_finsum (hfin' n x) (hfin' m x) fun j ↦ ?_
    by_cases h1 : H j ∈ 𝔉 n
    · simp [h1, h𝔉 h h1]
    · simp only [h1, ite_false]
      exact hnn m x j
  have hpos (x : E) : ∃ n, 0 < s n x := by
    obtain ⟨j, hj⟩ := t.exists_pos (mem_univ x)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hH j)
    refine ⟨n, hj.trans_le ?_⟩
    rw [hs]
    refine le_trans (le_of_eq ?_) (single_le_finsum j (hfin' n x) (hnn n x))
    simp [hn]
  let Z : ClosedExhaustion G E :=
    { stage := fun n ↦ ⟨{x | 1 / ((n : ℝ) + 1) ≤ s n x}, fun g x hx ↦
        le_of_le_of_eq hx (hsi n g x).symm⟩
      isClosed := fun n ↦ isClosed_le continuous_const (hsc n)
      mono := fun {n m} h x hx ↦ (Nat.one_div_le_one_div h).trans (le_trans hx (hmono h x))
      exists_mem_interior := fun x ↦ by
        obtain ⟨n, hn⟩ := hpos x
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hn
        refine ⟨max n m, mem_interior.2 ⟨{y | 1 / (((max n m : ℕ) : ℝ) + 1) < s (max n m) y},
          fun y (hy : 1 / (((max n m : ℕ) : ℝ) + 1) < s (max n m) y) ↦
            show 1 / (((max n m : ℕ) : ℝ) + 1) ≤ s (max n m) y from hy.le,
          isOpen_lt continuous_const (hsc _), ?_⟩⟩
        exact (Nat.one_div_le_one_div (le_max_right n m)).trans_lt
          (hm.trans_le (hmono (le_max_left n m) x)) }
  have hZ (n : ℕ) (x : Z.stage n) : 0 < s n x := lt_of_lt_of_le Nat.one_div_pos_of_nat x.2
  have hsum (n : ℕ) (x : Z.stage n) : ∑ᶠ j : {j // H j ∈ 𝔉 n}, t j x / s n x = 1 := by
    simp only [div_eq_mul_inv]
    rw [← finsum_mul' _ _ (hfin n x)]
    exact mul_inv_cancel₀ (hZ n x).ne'
  refine ⟨Z, fun n ↦ ⟨{j // H j ∈ 𝔉 n}, fun j ↦ ⟨{x | (x : E) ∈ U j}, fun g x hx ↦
    (U j).smul_mem g hx⟩, fun j ↦ H j, fun j x ↦ f j ⟨x.1.1, x.2⟩,
    { toFun := fun j ↦ ⟨fun x ↦ t j x / s n x, ((t j).continuous.comp continuous_subtype_val).div
        ((hsc n).comp continuous_subtype_val) fun x ↦ (hZ n x).ne'⟩
      locallyFinite' := ((hlf n).preimage_continuous continuous_subtype_val).subset
        fun j x hx h ↦ hx (by
          change t j x / s n x = 0
          rw [h, zero_div])
      nonneg' := fun j x ↦ div_nonneg (t.nonneg j x) (hZ n x).le
      sum_eq_one' := fun x _ ↦ hsum n x
      sum_le_one' := fun x ↦ (hsum n x).le },
    fun j ↦ (hUo j).preimage continuous_subtype_val, fun j ↦ j.2,
    fun j ↦ (hfc j).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
    fun j g x ↦ hfe j g ⟨x.1.1, x.2⟩, fun j x hx ↦ htU j fun h ↦ hx ?_,
    fun j g x ↦ ?_⟩⟩
  · change t j x / s n x = 0
    rw [show t j x = 0 from h, zero_div]
  · change t j (g • (x : E)) / s n (g • (x : E)) = t j x / s n x
    rw [hti, hsi]

end TopComb

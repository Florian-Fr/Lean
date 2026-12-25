module

public import TopComb.ConfigurationCells.CellCoboundary

@[expose] public section

/-!
# The mod-2 Betti numbers of the space of unordered configurations

The mod-2 cohomology of `F(ℝ^d, n)/𝔖_n`, `n = N + 1`, is the cohomology of the complex with basis
the maps `l : Fin N → Fin d` in degree `codim l = ∑ l k` and with the maps `coboundary`, whose
coefficients are the numbers of elements of `rayPerms l a` modulo `2`:

* `finrank_unordered_add_rank`: the Betti number of degree `i + 1` and the ranks of the two maps
  `coboundary` that start and end in degree `i + 1` have as sum the number of cells of codimension
  `i + 1`;
* `nonempty_linearEquiv_cohomology`: `Hⁱ⁺¹(F(ℝ^d, n)/𝔖_n; 𝔽₂)` is isomorphic to the quotient of the
  kernel by the image; `nonempty_linearEquiv_cohomology_zero` is the case of degree zero.

The proof compares the unions `X_j` of the charts of codimension at most `j` for successive `j`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.Postnikov (pull)

variable {d N : ℕ} {a l : Fin N → Fin d} {i k m : ℕ}

/-! ### Restrictions from `X_{k+1}` to `X_k` -/

/-- In the degrees `m` with `m + 1 < codim a` every class of the link of `a` comes from a point. -/
theorem isConstant_of_lt (h : m + 1 < codim a) (x : H ↥(chartSet a \ cellSet a) m) :
    IsConstant x := by
  have hL := (isLink_chartSet a).finrank_eq m
  have := (isLink_chartSet a).finite m
  rcases m with - | m
  · -- the class `1` generates the group of degree zero
    have h₁ : finrank F (H ↥(chartSet a \ cellSet a) 0) = 1 := by
      rw [hL, linkDim_eq]
      split_ifs <;> omega
    obtain ⟨u, hu⟩ := exists_value_eq (fun _ : Unit ↦ (1 : F)) fun _ _ _ ↦ rfl
    obtain ⟨z, hz⟩ := nonempty_of_finrank_ne_zero (h₁ ▸ one_ne_zero)
    have hne : pull (ContinuousMap.const ↥(chartSet a \ cellSet a) ()) R 0 u ≠ 0 := fun h₀ ↦ by
      have := congrArg (value (⟨z, hz⟩ : ↥(chartSet a \ cellSet a))) h₀
      rw [value_pull, hu, map_zero] at this
      exact one_ne_zero this
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h₁ hne x
    exact ⟨c • u, (map_smul (pull (ContinuousMap.const ↥(chartSet a \ cellSet a) ()) R 0).hom
      c u).trans hc⟩
  · have : Subsingleton (H ↥(chartSet a \ cellSet a) (m + 1)) := finrank_zero_iff.mp (by
      rw [hL, linkDim_eq, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)])
    exact ⟨0, Subsingleton.elim _ _⟩

theorem upTo_union (d N k : ℕ) :
    upTo d N k ∪ Finset.univ.filter (fun l ↦ codim l = k + 1) = upTo d N (k + 1) := by
  ext l
  simp only [Finset.mem_union, mem_upTo, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem upTo_subset (h : i ≤ k) : upTo d N i ⊆ upTo d N k :=
  fun _ hl ↦ mem_upTo.mpr ((mem_upTo.mp hl).trans h)

/-- In the degrees `1, …, k` the restriction from `X_{k+1}` to `X_k` is injective. -/
theorem res_upTo_injective (hm : m + 1 ≤ k) : Function.Injective
    (res (chartUnion_mono (upTo_subset (d := d) (N := N) k.le_succ)) (m + 1)) := by
  classical
  have key (T : Finset (Fin N → Fin d)) (hT : ∀ l ∈ T, codim l = k + 1) :
      ∀ (hs : upTo d N k ⊆ upTo d N k ∪ T) (y : H (chartUnion (upTo d N k ∪ T)) (m + 1)),
        res (chartUnion_mono hs) (m + 1) y = 0 → y = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      intro hs y hy
      rwa [res_refl] at hy
    | insert l T hl ih =>
      rw [Finset.union_insert]
      intro hs y hy
      have hlk := hT l (Finset.mem_insert_self l T)
      have hT' (m) (hm : m ∈ T) := hT m (Finset.mem_insert_of_mem hm)
      have hins : insert l (upTo d N k ∪ T) ⊆ upTo d N (k + 1) := by
        intro m hm
        rw [Finset.mem_insert, Finset.mem_union, mem_upTo] at hm
        rcases hm with rfl | hm | hm
        · exact mem_upTo.mpr hlk.le
        · exact mem_upTo.mpr (by omega)
        · exact mem_upTo.mpr (hT' m hm).le
      obtain ⟨t, rfl⟩ := exists_res_cellDelta_eq hlk
        (fun m hm ↦ Finset.mem_union_left _ (mem_upTo.mpr (by omega)))
        (fun m hm ↦ mem_upTo.mp (hins (Finset.mem_insert_of_mem hm)))
        (by simp [hl, hlk]) hins y
        (ih hT' Finset.subset_union_left _ (by rw [res_res, hy]))
      rw [cellDelta_eq_zero_of_isConstant hlk (isConstant_of_lt (by omega) t), map_zero]
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  have hu := upTo_union d N k
  have h := key _ (fun l hl ↦ (Finset.mem_filter.mp hl).2) Finset.subset_union_left
    (res (chartUnion_mono hu.subset) (m + 1) y) (by rw [res_res, hy])
  have := congrArg (res (chartUnion_mono hu.symm.subset) (m + 1)) h
  rwa [res_res, res_refl, map_zero] at this

/-- A class on `X_k` that vanishes on the links of the cells of codimension `k + 1` is the
restriction of a class on `X_{k+1}`. -/
theorem exists_res_upTo_eq (c : H (chartUnion (upTo d N k)) m)
    (hc : ∀ (b : Fin N → Fin d) (h : codim b = k + 1), res (link_subset_chartUnion h) m c = 0) :
    ∃ y, res (chartUnion_mono (upTo_subset (d := d) (N := N) k.le_succ)) m y = c := by
  classical
  have key (T : Finset (Fin N → Fin d)) (hT : ∀ l ∈ T, codim l = k + 1) :
      ∀ hs : upTo d N k ⊆ upTo d N k ∪ T, ∃ y, res (chartUnion_mono hs) m y = c := by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      exact fun hs ↦ ⟨c, res_refl _ _ _⟩
    | insert b T hb ih =>
      rw [Finset.union_insert]
      intro hs
      have hbk := hT b (Finset.mem_insert_self b T)
      have hT' (l) (hl : l ∈ T) := hT l (Finset.mem_insert_of_mem hl)
      obtain ⟨y, hy⟩ := ih hT' Finset.subset_union_left
      have hint := chartUnion_inter_chartSet (l := b) (s := upTo d N k ∪ T)
        (fun l hl ↦ Finset.mem_union_left _ (mem_upTo.mpr (by omega)))
        (fun l hl ↦ (Finset.mem_union.mp hl).elim (fun h ↦ (mem_upTo.mp h).trans (by omega))
          fun h ↦ ((hT' l h).trans hbk.symm).le) (by simp [hb, hbk])
      obtain ⟨z, hz⟩ := exists_res_eq (isOpen_chartUnion _) (isOpen_chartSet b) y (by
        rw [res_eq_zero_congr hint _ ((link_subset_chartUnion hbk).trans
          (chartUnion_mono Finset.subset_union_left)), ← res_res (link_subset_chartUnion hbk)
          (chartUnion_mono Finset.subset_union_left), hy, hc b hbk])
      have e := chartUnion_insert (s := upTo d N k ∪ T) (a := b)
      exact ⟨res e.subset m z, by rw [res_res, ← hy, ← hz, res_res]⟩
  have hu := upTo_union d N k
  obtain ⟨y, hy⟩ := key _ (fun l hl ↦ (Finset.mem_filter.mp hl).2) Finset.subset_union_left
  exact ⟨res (chartUnion_mono hu.symm.subset) m y, by rw [res_res, hy]⟩

/-! ### Dimensions -/

instance finite_upTo (d N k i : ℕ) : Module.Finite F (H (chartUnion (upTo d N k)) i) :=
  (cellBound_chartUnion _ (saturated_upTo d N k)).finite i

/-- The Betti number of degree `m + 1` of `X_k` is the same for all `k ≥ m + 2`. -/
theorem finrank_upTo_succ (hm : m + 1 < k) :
    finrank F (H (chartUnion (upTo d N (k + 1))) (m + 1)) =
      finrank F (H (chartUnion (upTo d N k)) (m + 1)) := by
  refine (LinearEquiv.ofBijective _ ⟨res_upTo_injective hm.le, fun c ↦
    exists_res_upTo_eq c fun b h ↦ ?_⟩).finrank_eq
  have := (isLink_chartSet b).finite (m + 1)
  have : Subsingleton (H ↥(chartSet b \ cellSet b) (m + 1)) := finrank_zero_iff.mp (by
    rw [(isLink_chartSet b).finrank_eq, linkDim_eq, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)])
  exact Subsingleton.elim _ _

/-- The Betti number of degree `i + 1` of `X_{i+2}` is the dimension of the kernel of
`linkValues`. -/
theorem finrank_upTo_add_two (d N i : ℕ) :
    finrank F (H (chartUnion (upTo d N (i + 2))) (i + 1)) =
      finrank F (LinearMap.ker (linkValues d N i)) := by
  have h : LinearMap.range (res (chartUnion_mono (upTo_subset (d := d) (N := N)
      (i + 1).le_succ)) (i + 1)) = LinearMap.ker (linkValues d N i) := by
    ext c
    rw [LinearMap.mem_ker, linkValues_eq_zero_iff]
    constructor
    · rintro ⟨y, rfl⟩ b
      -- the restriction to the link factors through the contractible chart
      have hb : chartSet b.1 ⊆ chartUnion (upTo d N (i + 2)) := fun z hz ↦
        mem_chartUnion.mpr ⟨b.1, mem_upTo.mpr b.2.le, hz⟩
      have : Subsingleton (H (chartSet b.1) (i + 1)) := by
        have := finrank_of_contractibleSpace (X := chartSet b.1) (i + 1)
        have hf := this.1
        exact finrank_zero_iff.mp this.2
      rw [res_res, ← res_res Set.sdiff_subset hb, Subsingleton.elim (res hb (i + 1) y) 0, map_zero]
    · exact fun hc ↦ exists_res_upTo_eq c fun b h ↦ hc ⟨b, h⟩
  rw [← h, LinearMap.finrank_range_of_inj (res_upTo_injective le_rfl)]

theorem upTo_eq_univ (h : N * d ≤ k) : upTo d N k = Finset.univ :=
  Finset.eq_univ_of_forall fun l ↦ mem_upTo.mpr (((Finset.sum_le_sum fun k _ ↦ (l k).2.le).trans
    (by simp)).trans h)

/-- The Betti number of degree `m + 1` of the space of unordered configurations is that of
`X_k`, `k ≥ m + 2`. -/
theorem finrank_unordered_eq_upTo (hm : m + 1 < k) :
    finrank F (H (UnorderedEuclidean d (N + 1)) (m + 1)) =
      finrank F (H (chartUnion (upTo d N k)) (m + 1)) := by
  have key (r : ℕ) : finrank F (H (chartUnion (upTo d N (k + r))) (m + 1)) =
      finrank F (H (chartUnion (upTo d N k)) (m + 1)) := by
    induction r with
    | zero => rfl
    | succ r ih => exact (finrank_upTo_succ (k := k + r) (by omega)).trans ih
  rw [← key (N * d)]
  exact (pullHomotopyEquiv ((Homeomorph.setCongr (by
    rw [upTo_eq_univ (Nat.le_add_left _ k), chartUnion_univ])).trans
      (Homeomorph.Set.univ _)).toHomotopyEquiv (m + 1)).finrank_eq

/-- The dimension of `H⁰` of the union of the charts of codimension at most `k` is the number of
cells of codimension zero. -/
theorem finrank_upTo_zero (d N k : ℕ) :
    finrank F (H (chartUnion (upTo d N k)) 0) = Fintype.card (CellIndex d N 0) := by
  have h := (cellBound_chartUnion _ (saturated_upTo d N k)).finrank_le 0
  have hc : countCells (upTo d N k) 0 = Fintype.card (CellIndex d N 0) := by
    rw [countCells, Fintype.card_subtype]
    congr 1
    ext l
    simp only [Finset.mem_filter, mem_upTo, Finset.mem_univ, true_and]
    omega
  refine le_antisymm (hc ▸ h) ?_
  by_cases hne : Nonempty (CellIndex d N 0)
  · obtain ⟨l⟩ := hne
    have : Subsingleton (CellIndex d N 0) := ⟨fun l l' ↦ Subtype.ext (funext fun k ↦ Fin.ext (by
      rw [Finset.sum_eq_zero_iff.mp l.2 k (Finset.mem_univ k),
        Finset.sum_eq_zero_iff.mp l'.2 k (Finset.mem_univ k)]))⟩
    refine Fintype.card_le_one_iff_subsingleton.mpr this |>.trans ?_
    obtain ⟨p, hp⟩ := nonempty_cell l.1
    let z : chartUnion (upTo d N k) :=
      ⟨proj d N ⟨p, injective_of_mem_chart (cell_subset_chart l.1 hp)⟩, mem_chartUnion.mpr
        ⟨l.1, mem_upTo.mpr (l.2.le.trans (Nat.zero_le k)), _, cell_subset_chart l.1 hp, rfl⟩⟩
    obtain ⟨u, hu⟩ := exists_value_eq (fun _ : chartUnion (upTo d N k) ↦ (1 : F)) fun _ _ _ ↦ rfl
    refine finrank_pos_iff_exists_ne_zero.mpr ⟨u, ?_⟩
    rintro rfl
    exact zero_ne_one ((map_zero (value z)).symm.trans (hu z))
  · rw [not_nonempty_iff] at hne
    simp

/-- The Euler characteristic of `X_k`. -/
theorem sum_finrank_upTo (d N k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * finrank F (H (chartUnion (upTo d N k)) i) =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * Fintype.card (CellIndex d N i) := by
  have hB := cellBound_chartUnion _ (saturated_upTo d N k)
  have h₀ (i : ℕ) (hi : k < i) : countCells (upTo d N k) i = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun l hl h ↦ by
      have := mem_upTo.mp hl
      omega)
  obtain ⟨M, hM⟩ := hB.euler
  have h := (hM (M + (k + 1)) (Nat.le_add_right _ _)).2
  rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_left (k + 1) M)) fun i _ hi ↦ ?_,
    ← Finset.sum_subset (Finset.range_mono (Nat.le_add_left (k + 1) M)) fun i _ hi ↦ ?_] at h
  · rw [h]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [countCells, Fintype.card_subtype]
    congr 3
    ext l
    have := Finset.mem_range.mp hi
    simp only [Finset.mem_filter, mem_upTo, Finset.mem_univ, true_and]
    omega
  · rw [h₀ i (by simpa using hi), Nat.cast_zero, mul_zero]
  · have := hB.finrank_le i
    rw [h₀ i (by simpa using hi), Nat.le_zero] at this
    rw [this, Nat.cast_zero, mul_zero]

/-- The Betti numbers of degree `k + 1` of `X_{k+1}` and of degree `k` of `X_k` and `X_{k+1}`. -/
theorem finrank_upTo_self (d N k : ℕ) :
    finrank F (H (chartUnion (upTo d N (k + 1))) (k + 1)) +
        finrank F (H (chartUnion (upTo d N k)) k) =
      Fintype.card (CellIndex d N (k + 1)) +
        finrank F (H (chartUnion (upTo d N (k + 1))) k) := by
  have h₁ := sum_finrank_upTo d N k
  have h₂ := sum_finrank_upTo d N (k + 1)
  rw [Finset.sum_range_succ] at h₁
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (k + 1)] at h₂
  have h₃ : ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * finrank F (H (chartUnion (upTo d N (k + 1))) i) =
      ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * finrank F (H (chartUnion (upTo d N k)) i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    cases i with
    | zero => rw [finrank_upTo_zero, finrank_upTo_zero]
    | succ i => rw [finrank_upTo_succ (Finset.mem_range.mp hi)]
  rw [h₃, ← h₁, pow_succ] at h₂
  have hs : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  zify
  linear_combination (-(-1 : ℤ) ^ k) * h₂ + (((finrank F (H (chartUnion (upTo d N k)) k) : ℤ) +
    finrank F (H (chartUnion (upTo d N (k + 1))) (k + 1)) -
    Fintype.card (CellIndex d N (k + 1)) -
    finrank F (H (chartUnion (upTo d N (k + 1))) k)) * (-1)) * hs

/-! ### The cohomology of the complex -/

/-- **The mod-2 Betti numbers of `F(ℝ^d, N + 1)/𝔖_{N+1}`.** The Betti number of degree `i + 1` and
the ranks of the maps `coboundary d N i` and `coboundary d N (i + 1)` have as sum the number of the
`l : Fin N → Fin d` with `∑ l k = i + 1`. -/
theorem finrank_unordered_add_rank (d N i : ℕ) :
    finrank F (H (UnorderedEuclidean d (N + 1)) (i + 1)) +
        finrank F (LinearMap.range (coboundary d N i)) +
        finrank F (LinearMap.range (coboundary d N (i + 1))) =
      Fintype.card (CellIndex d N (i + 1)) := by
  have h₁ : finrank F (H (UnorderedEuclidean d (N + 1)) (i + 1)) +
      finrank F (LinearMap.range (coboundary d N (i + 1))) =
        finrank F (H (chartUnion (upTo d N (i + 1))) (i + 1)) := by
    rw [finrank_unordered_eq_upTo (Nat.lt_succ_self (i + 1)), finrank_upTo_add_two,
      ← range_linkValues, add_comm, LinearMap.finrank_range_add_finrank_ker]
  have h₂ : finrank F (H (chartUnion (upTo d N (i + 1))) (i + 1)) +
      finrank F (LinearMap.range (coboundary d N i)) = Fintype.card (CellIndex d N (i + 1)) := by
    have h := finrank_upTo_self d N i
    cases i with
    | zero =>
      rw [finrank_upTo_zero, finrank_upTo_zero, add_right_cancel_iff] at h
      rw [coboundary_zero, LinearMap.range_zero, finrank_bot, h, add_zero]
    | succ i =>
      rw [finrank_upTo_add_two, ← LinearMap.finrank_range_add_finrank_ker (linkValues d N i),
        range_linkValues, ← add_assoc, add_right_cancel_iff] at h
      exact h
  omega

/-- The Betti number of degree `i + 1` is the dimension of the kernel minus the dimension of the
image. -/
theorem finrank_unordered_add_range (d N i : ℕ) :
    finrank F (H (UnorderedEuclidean d (N + 1)) (i + 1)) +
        finrank F (LinearMap.range (coboundary d N i)) =
      finrank F (LinearMap.ker (coboundary d N (i + 1))) := by
  have h₁ := finrank_unordered_add_rank d N i
  have h₂ := LinearMap.finrank_range_add_finrank_ker (coboundary d N (i + 1))
  rw [finrank_fintype_fun_eq_card] at h₂
  omega

theorem range_coboundary_le_ker (d N i : ℕ) :
    LinearMap.range (coboundary d N i) ≤ LinearMap.ker (coboundary d N (i + 1)) :=
  LinearMap.range_le_ker_iff.mpr (coboundary_comp d N i)

/-- **The mod-2 cohomology of `F(ℝ^d, N + 1)/𝔖_{N+1}`** in degree `i + 1` is isomorphic to the
cohomology of the complex with basis the `l : Fin N → Fin d` in degree `∑ l k` and with the
coefficients `(rayPerms l a).card` modulo `2`. -/
theorem nonempty_linearEquiv_cohomology (d N i : ℕ) :
    Nonempty (H (UnorderedEuclidean d (N + 1)) (i + 1) ≃ₗ[F]
      LinearMap.ker (coboundary d N (i + 1)) ⧸
        (LinearMap.range (coboundary d N i)).submoduleOf
          (LinearMap.ker (coboundary d N (i + 1)))) := by
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  have h₁ := finrank_unordered_add_range d N i
  have h₂ := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (coboundary d N i)).submoduleOf (LinearMap.ker (coboundary d N (i + 1))))
  rw [(Submodule.submoduleOfEquivOfLe (range_coboundary_le_ker d N i)).finrank_eq] at h₂
  omega

/-- In degree zero the cohomology of `F(ℝ^d, N + 1)/𝔖_{N+1}` is isomorphic to the kernel of
`coboundary d N 0`. -/
theorem nonempty_linearEquiv_cohomology_zero (d N : ℕ) :
    Nonempty (H (UnorderedEuclidean d (N + 1)) 0 ≃ₗ[F] LinearMap.ker (coboundary d N 0)) := by
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [coboundary_zero, LinearMap.ker_zero, finrank_top, finrank_fintype_fun_eq_card,
    ← finrank_upTo_zero d N (N * d)]
  exact (pullHomotopyEquiv ((Homeomorph.setCongr (by
    rw [upTo_eq_univ le_rfl, chartUnion_univ])).trans
      (Homeomorph.Set.univ _)).toHomotopyEquiv 0).finrank_eq

end TopComb.ConfigurationCells

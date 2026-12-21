module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Order.Group

/-!
# Dold's lemma on partitions of unity and `𝔉`-numerable `G`-spaces

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section I.6, pp. 47–48.

* **Dold's lemma** (I.(6.9), quoted from A. Dold, *Lectures on Algebraic Topology*, Appendix A2,
  Proposition 2.8): a partition of unity `(π_j)` which need not be point-finite (continuous
  `π_j ≥ 0` with `Σ_j π_j = 1` as an unconditional sum) has a locally finite partition of unity
  `(ρ_j)` with `ρ_j⁻¹ ]0, 1] ⊆ π_j⁻¹ ]0, 1]` (`doldPartition`, `doldPartition_ne_zero`). The
  `ρ_j(x)` depend only on the values `π_k(x)` (`doldPartition_apply_eq`), so they are
  `G`-invariant when the `π_j` are (`doldPartition_smul`). The construction is
  `ρ_j = σ_j / Σ_k σ_k` with `σ_j = max(0, π_j − m/2)` and `m = sup_k π_k`, which is continuous.
* **`𝔉`-numerable `G`-spaces** (I.(6.4), (6.5)): `IsFamilyNumerable 𝔉 X`, an open cover by
  `G`-subspaces `U_j` with `G`-maps `U_j → G/G_j`, `G_j ∈ 𝔉`, and a locally finite partition of
  unity by `G`-invariant functions `t_j` with `t_j⁻¹ ]0, 1] ⊆ U_j`; a `G`-space with a `G`-map to an
  `𝔉`-numerable space is `𝔉`-numerable (`IsFamilyNumerable.of_equivariant`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

namespace TopComb

/-! ### Dold's lemma -/

section Dold

variable {X J : Type*} [TopologicalSpace X] (π : J → C(X, ℝ))

/-- The pointwise supremum `m(x) = sup_j π_j(x)`. -/
def doldSup (x : X) : ℝ :=
  ⨆ j, π j x

variable {π} (hπ0 : ∀ j x, 0 ≤ π j x) (hπ1 : ∀ x, HasSum (fun j => π j x) 1)

include hπ0 hπ1

theorem le_one_of_hasSum (j : J) (x : X) : π j x ≤ 1 :=
  le_hasSum (hπ1 x) j fun k _ => hπ0 k x

theorem bddAbove_range_apply (x : X) : BddAbove (range fun j => π j x) :=
  ⟨1, by rintro _ ⟨j, rfl⟩; exact le_one_of_hasSum hπ0 hπ1 j x⟩

theorem le_doldSup (j : J) (x : X) : π j x ≤ doldSup π x :=
  le_ciSup (bddAbove_range_apply hπ0 hπ1 x) j

/-- Near any point, all but finitely many `π_j` are smaller than a given `ε > 0`. -/
theorem exists_finset_eventually_lt (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset J, ∀ᶠ x in 𝓝 x₀, ∀ j ∉ F, π j x < ε := by
  classical
  have h := (hπ1 x₀).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
  obtain ⟨F, hF⟩ := h.exists
  refine ⟨F, ?_⟩
  have hc : Continuous fun x => ∑ j ∈ F, π j x := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hF)] with x hx j hj
  have hle := sum_le_hasSum (insert j F) (fun k _ => hπ0 k x) (hπ1 x)
  rw [Finset.sum_insert hj] at hle
  linarith

/-- The supremum `m(x)` is attained. -/
theorem exists_eq_doldSup (x : X) : ∃ j, π j x = doldSup π x := by
  have hpos : ∃ j, 0 < π j x := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h0 : (fun j => π j x) = 0 := funext fun j => le_antisymm (h j) (hπ0 j x)
    have := (hπ1 x).unique (by rw [h0]; exact hasSum_zero)
    norm_num at this
  obtain ⟨j₀, hj₀⟩ := hpos
  obtain ⟨F, hF⟩ := exists_finset_eventually_lt hπ0 hπ1 x hj₀
  have hF' := hF.self_of_nhds
  have hj₀F : j₀ ∈ F := by
    by_contra h
    exact lt_irrefl _ (hF' j₀ h)
  obtain ⟨j, -, hj⟩ := F.exists_max_image (fun k => π k x) ⟨j₀, hj₀F⟩
  have : Nonempty J := ⟨j₀⟩
  refine ⟨j, le_antisymm (le_doldSup hπ0 hπ1 j x) (ciSup_le fun k => ?_)⟩
  by_cases hk : k ∈ F
  · exact hj k hk
  · exact ((hF' k hk).trans_le (hj j₀ hj₀F)).le

theorem doldSup_pos (x : X) : 0 < doldSup π x := by
  obtain ⟨j, hj⟩ := exists_eq_doldSup hπ0 hπ1 x
  by_contra h
  simp only [not_lt] at h
  have h0 : ∀ k, π k x = 0 := fun k =>
    le_antisymm ((le_doldSup hπ0 hπ1 k x).trans h) (hπ0 k x)
  have : (fun k => π k x) = 0 := funext h0
  have := (hπ1 x).unique (by rw [this]; exact hasSum_zero)
  norm_num at this

/-- The supremum `m = sup_j π_j` is continuous. -/
theorem continuous_doldSup : Continuous (doldSup π) := by
  classical
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.continuousAt_iff'.2 fun ε hε => ?_
  obtain ⟨F, hF⟩ := exists_finset_eventually_lt hπ0 hπ1 x₀ (half_pos hε)
  obtain ⟨j₀, hj₀⟩ := exists_eq_doldSup hπ0 hπ1 x₀
  -- the finite maximum over `F ∪ {j₀}` is continuous
  set F' := insert j₀ F with hF'
  have hne : F'.Nonempty := ⟨j₀, Finset.mem_insert_self _ _⟩
  have hmc : Continuous fun x => F'.sup' hne fun k => π k x :=
    Continuous.finset_sup'_apply hne fun k _ => (π k).2
  have : Nonempty J := ⟨j₀⟩
  have hm : ∀ x, (∀ j ∉ F, π j x < ε / 2) →
      F'.sup' hne (fun k => π k x) ≤ doldSup π x ∧
        doldSup π x ≤ max (F'.sup' hne fun k => π k x) (ε / 2) := by
    intro x hx
    refine ⟨Finset.sup'_le _ _ fun k _ => le_doldSup hπ0 hπ1 k x, ciSup_le fun k => ?_⟩
    by_cases hk : k ∈ F'
    · exact le_max_of_le_left (Finset.le_sup' (fun k => π k x) hk)
    · exact le_max_of_le_right (hx k fun h => hk (Finset.mem_insert_of_mem h)).le
  have h0 := hm x₀ hF.self_of_nhds
  have hmax0 : F'.sup' hne (fun k => π k x₀) = doldSup π x₀ :=
    le_antisymm h0.1 (hj₀ ▸ Finset.le_sup' (fun k => π k x₀) (Finset.mem_insert_self _ _))
  filter_upwards [hF, (Metric.continuousAt_iff'.1 hmc.continuousAt) (ε / 2) (half_pos hε)]
    with x hx hxd
  have hx' := hm x hx
  rw [Real.dist_eq] at hxd ⊢
  rw [hmax0] at hxd
  rw [abs_lt] at hxd ⊢
  constructor
  · linarith [hx'.1]
  · rcases le_total (F'.sup' hne fun k => π k x) (ε / 2) with h | h
    · rw [max_eq_right h] at hx'
      linarith [doldSup_pos hπ0 hπ1 x₀]
    · rw [max_eq_left h] at hx'
      linarith [hx'.2]

omit hπ0 hπ1

/-- The functions `σ_j = max(0, π_j − m/2)`. -/
def doldAux (π : J → C(X, ℝ)) (j : J) (x : X) : ℝ :=
  max 0 (π j x - doldSup π x / 2)

include hπ0 hπ1

theorem continuous_doldAux (j : J) : Continuous (doldAux π j) :=
  continuous_const.max ((π j).2.sub ((continuous_doldSup hπ0 hπ1).div_const 2))

theorem locallyFinite_support_doldAux : LocallyFinite fun j => support (doldAux π j) := by
  intro x₀
  have hs := doldSup_pos hπ0 hπ1 x₀
  obtain ⟨F, hF⟩ := exists_finset_eventually_lt hπ0 hπ1 x₀ (show 0 < doldSup π x₀ / 4 by linarith)
  have hV : ∀ᶠ x in 𝓝 x₀, doldSup π x₀ / 2 < doldSup π x :=
    (continuous_doldSup hπ0 hπ1).continuousAt.eventually (lt_mem_nhds (by linarith))
  refine ⟨_, hF.and hV, F.finite_toSet.subset fun j hj => ?_⟩
  obtain ⟨x, hxj, hxF, hxV⟩ := hj
  by_contra hjF
  apply hxj
  have := hxF j hjF
  simp only [doldAux]
  exact max_eq_left (by linarith)

omit hπ0 hπ1 in
theorem doldAux_nonneg (j : J) (x : X) : 0 ≤ doldAux π j x :=
  le_max_left _ _

theorem finsum_doldAux_pos (x : X) : 0 < ∑ᶠ j, doldAux π j x := by
  obtain ⟨j, hj⟩ := exists_eq_doldSup hπ0 hπ1 x
  have hfin : (support fun k => doldAux π k x).Finite :=
    (locallyFinite_support_doldAux hπ0 hπ1).point_finite x
  have hjpos : 0 < doldAux π j x := by
    simp only [doldAux, hj]
    exact lt_max_of_lt_right (by linarith [doldSup_pos hπ0 hπ1 x])
  rw [finsum_eq_sum _ hfin]
  exact Finset.sum_pos' (fun k _ => doldAux_nonneg k x)
    ⟨j, hfin.mem_toFinset.2 hjpos.ne', hjpos⟩

/-- **Dold's lemma** (tom Dieck, *Transformation Groups*, (6.9)): the locally finite partition of
unity `ρ_j = σ_j / Σ_k σ_k` obtained from a partition of unity `(π_j)`. -/
def doldPartition : PartitionOfUnity J X where
  toFun j := ⟨fun x => doldAux π j x / ∑ᶠ k, doldAux π k x,
    (continuous_doldAux hπ0 hπ1 j).div
      (continuous_finsum (fun k => continuous_doldAux hπ0 hπ1 k)
        (locallyFinite_support_doldAux hπ0 hπ1)) fun x => (finsum_doldAux_pos hπ0 hπ1 x).ne'⟩
  locallyFinite' := (locallyFinite_support_doldAux hπ0 hπ1).subset fun j x hx => by
    simp only [mem_support, ContinuousMap.coe_mk] at hx ⊢
    exact fun h => hx (by rw [h, zero_div])
  nonneg' j x := div_nonneg (doldAux_nonneg j x) (finsum_doldAux_pos hπ0 hπ1 x).le
  sum_eq_one' x _ := by
    simp only [ContinuousMap.coe_mk]
    simp only [div_eq_mul_inv]
    rw [← finsum_mul, mul_inv_cancel₀ (finsum_doldAux_pos hπ0 hπ1 x).ne']
  sum_le_one' x := by
    simp only [ContinuousMap.coe_mk]
    simp only [div_eq_mul_inv]
    rw [← finsum_mul, mul_inv_cancel₀ (finsum_doldAux_pos hπ0 hπ1 x).ne']

theorem doldPartition_apply (j : J) (x : X) :
    doldPartition hπ0 hπ1 j x = doldAux π j x / ∑ᶠ k, doldAux π k x :=
  rfl

/-- `ρ_j⁻¹ ]0, 1] ⊆ π_j⁻¹ ]0, 1]`. -/
theorem doldPartition_ne_zero {j : J} {x : X} (h : doldPartition hπ0 hπ1 j x ≠ 0) :
    π j x ≠ 0 := by
  rw [doldPartition_apply] at h
  have hσ : doldAux π j x ≠ 0 := fun h' => h (by rw [h', zero_div])
  have : 0 < π j x - doldSup π x / 2 := by
    by_contra hc
    exact hσ (max_eq_left (not_lt.1 hc))
  linarith [doldSup_pos hπ0 hπ1 x]

omit hπ0 hπ1 in
theorem doldSup_eq {x y : X} (h : ∀ k, π k y = π k x) : doldSup π y = doldSup π x := by
  simp only [doldSup, h]

/-- The values `ρ_j(x)` depend only on the values `π_k(x)`. -/
theorem doldPartition_apply_eq {x y : X} (h : ∀ k, π k y = π k x) (j : J) :
    doldPartition hπ0 hπ1 j y = doldPartition hπ0 hπ1 j x := by
  have hσ : ∀ k, doldAux π k y = doldAux π k x := fun k => by
    simp only [doldAux, h k, doldSup_eq h]
  simp only [doldPartition_apply, hσ]

/-- If the `π_j` are `G`-invariant, so are the `ρ_j`. -/
theorem doldPartition_smul {G : Type*} [SMul G X] (hinv : ∀ (k : J) (g : G) x, π k (g • x) = π k x)
    (j : J) (g : G) (x : X) : doldPartition hπ0 hπ1 j (g • x) = doldPartition hπ0 hπ1 j x :=
  doldPartition_apply_eq hπ0 hπ1 (fun k => hinv k g x) j

end Dold

/-! ### `𝔉`-numerable `G`-spaces -/

section Numerable

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- A `G`-space `X` is **`𝔉`-numerable** for a set `𝔉` of subgroups (tom Dieck, *Transformation
Groups*, I.(6.4), (6.5)) if there are an open cover `(U_j)` of `X` by `G`-subspaces, `G`-maps
`U_j → G/G_j` with `G_j ∈ 𝔉` (6.4), and a locally finite partition of unity `(t_j)` by
`G`-invariant functions with `t_j⁻¹ ]0, 1] ⊆ U_j` (6.5). -/
def IsFamilyNumerable (𝔉 : Set (Subgroup G)) (X : Type u) [TopologicalSpace X] [MulAction G X] :
    Prop :=
  ∃ (J : Type u) (U : J → SubMulAction G X) (H : J → Subgroup G) (f : ∀ j, U j → G ⧸ H j)
    (t : PartitionOfUnity J X),
    (∀ j, IsOpen (U j : Set X)) ∧ (∀ j, H j ∈ 𝔉) ∧ (∀ j, Continuous (f j)) ∧
      (∀ j (g : G) (x : U j), f j (g • x) = g • f j x) ∧
      (∀ j, support (t j) ⊆ U j) ∧ ∀ j (g : G) (x : X), t j (g • x) = t j x

/-- A `G`-space with a `G`-map to an `𝔉`-numerable `G`-space is `𝔉`-numerable (tom Dieck,
*Transformation Groups*, p. 47). -/
theorem IsFamilyNumerable.of_equivariant {𝔉 : Set (Subgroup G)} {X : Type u} {Y : Type u}
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
    (hY : IsFamilyNumerable 𝔉 Y) {φ : X → Y} (hφc : Continuous φ)
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) : IsFamilyNumerable 𝔉 X := by
  obtain ⟨J, U, H, f, t, hUo, hH, hfc, hfe, htU, hti⟩ := hY
  let U' : J → SubMulAction G X := fun j =>
    { carrier := φ ⁻¹' (U j)
      smul_mem' := fun g x hx => by
        change φ (g • x) ∈ U j
        rw [hφ]
        exact (U j).smul_mem g hx }
  let t' : PartitionOfUnity J X :=
    { toFun := fun j => (t j).comp ⟨φ, hφc⟩
      locallyFinite' := t.locallyFinite.preimage_continuous hφc
      nonneg' := fun j x => t.nonneg j (φ x)
      sum_eq_one' := fun x _ => t.sum_eq_one (mem_univ (φ x))
      sum_le_one' := fun x => t.sum_le_one (φ x) }
  refine ⟨J, U', H, fun j x => f j ⟨φ x, x.2⟩, t', fun j => (hUo j).preimage hφc, hH,
    fun j => (hfc j).comp ((hφc.comp continuous_subtype_val).subtype_mk _), fun j g x => ?_,
    fun j x hx => htU j hx, fun j g x => ?_⟩
  · have := hfe j g ⟨φ x, x.2⟩
    convert this using 2
    exact Subtype.ext (hφ g x)
  · change t j (φ (g • x)) = t j (φ x)
    rw [hφ, hti]

end Numerable

end TopComb

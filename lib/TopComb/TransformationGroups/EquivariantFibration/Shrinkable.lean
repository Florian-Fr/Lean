module

public import TopComb.TransformationGroups.EquivariantFibration.Basic
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Equivariantly shrinkable maps

A `G`-map `q : W → Z` is **shrinkable** if it has an equivariant section `s` and `s q` is homotopic
to the identity of `W` through `G`-maps over `Z`
(`TopComb.IsEquivariantlyShrinkable`; A. Dold, *Partitions of unity in the theory of fibrations*,
Ann. of Math. 78 (1963), Section 1.5, without group action).

`TopComb.isEquivariantlyShrinkable_of_partitionOfUnity`: a `G`-map which is shrinkable over the
members of a numerable covering of `Z` by `G`-subsets is shrinkable. The contractions over the
members are cut off, extended by the identity, and composed in the order of a linear order of the
index set; near each point only finitely many of them are different from the identity, and one of
them has reached its end, where it depends on the point of `Z` only.
-/

@[expose] public section

open Set Topology unitInterval Function Filter

namespace TopComb

/-! ### Cut-off functions -/

/-- For a locally finite partition of unity `(ρ_i)` there are continuous functions
`c_i : Z → [0, 1]` such that `c_i` vanishes on a neighbourhood of `{ρ_i = 0}` and near each point
one of the `c_i` is equal to `1`. The value of `c_i` depends on the values of the `ρ_j` only. -/
theorem exists_cutoff_of_partitionOfUnity {ι Z : Type*} [TopologicalSpace Z]
    (ρ : PartitionOfUnity ι Z) :
    ∃ c : ι → C(Z, I), (∀ i, ∃ N : Set Z, IsOpen N ∧ (∀ z, ρ i z = 0 → z ∈ N) ∧
      ∀ z ∈ N, c i z = 0) ∧ (∀ z, ∃ i, ρ i z ≠ 0 ∧ ∀ᶠ y in 𝓝 z, c i y = 1) ∧
        ∀ i y z, (∀ j, ρ j y = ρ j z) → c i y = c i z := by
  classical
  -- `d_i` measures by how much the other functions exceed `ρ_i`
  have hc (i : ι) : Continuous fun z => ∑ᶠ j, max 0 (ρ j z - ρ i z) := by
    refine continuous_finsum (fun j => by fun_prop) (ρ.locallyFinite.subset fun j z hz h => hz ?_)
    change max 0 (ρ j z - ρ i z) = 0
    rw [h, zero_sub]
    exact max_eq_left (neg_nonpos.2 (ρ.nonneg i z))
  let d : ι → C(Z, ℝ) := fun i => ⟨_, hc i⟩
  have hd (i : ι) (z : Z) : d i z = ∑ᶠ j, max 0 (ρ j z - ρ i z) := rfl
  refine ⟨fun i => ⟨fun z => projIcc 0 1 zero_le_one (2 - 4 * d i z),
    continuous_projIcc.comp (by fun_prop)⟩, fun i => ⟨{z | 1 / 2 < d i z},
      isOpen_lt continuous_const (d i).continuous, fun z hz => ?_, fun z hz => ?_⟩, fun z => ?_,
      fun i y z h => ?_⟩
  · have h1 : d i z = 1 := by
      rw [hd, ← ρ.sum_eq_one (mem_univ z)]
      exact finsum_congr fun j => by rw [hz, sub_zero, max_eq_right (ρ.nonneg j z)]
    change 1 / 2 < d i z
    rw [h1]
    norm_num
  · have h1 : 1 / 2 < d i z := hz
    exact projIcc_of_le_left zero_le_one (by linarith)
  · have hne : (ρ.finsupport z).Nonempty := by
      by_contra h
      have h1 := ρ.sum_finsupport (mem_univ z)
      rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun j => ρ j z) hne
    refine ⟨i, by simpa using hi, ?_⟩
    have h1 : d i z = 0 := by
      rw [hd]
      refine finsum_eq_zero_of_forall_eq_zero fun j => max_eq_left (sub_nonpos.2 ?_)
      by_cases hj : j ∈ ρ.finsupport z
      · exact hmax j hj
      · have : ρ j z = 0 := by simpa using hj
        rw [this]
        exact ρ.nonneg i z
    have h2 : ∀ᶠ y in 𝓝 z, d i y < 1 / 4 :=
      (d i).continuous.continuousAt.eventually (gt_mem_nhds (by rw [h1]; norm_num))
    filter_upwards [h2] with y hy
    exact projIcc_of_right_le zero_le_one (by linarith)
  · change projIcc 0 1 zero_le_one (2 - 4 * d i y) = projIcc 0 1 zero_le_one (2 - 4 * d i z)
    simp only [hd, h]

/-! ### Shrinkable maps -/

section Shrinkable

variable {G : Type*} [Group G] {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
  [MulAction G W] [MulAction G Z]

/-- A `G`-map `q : W → Z` is **shrinkable** if it has an equivariant section `s` and there is a
homotopy through `G`-maps over `Z` from the identity of `W` to `s q`. -/
def IsEquivariantlyShrinkable (q : EquivariantMap G W Z) : Prop :=
  ∃ (s : EquivariantMap G Z W) (H : C(I × W, W)), (∀ z, q (s z) = z) ∧
    (∀ (g : G) t w, H (t, g • w) = g • H (t, w)) ∧ (∀ t w, q (H (t, w)) = q w) ∧
      (∀ w, H (0, w) = w) ∧ ∀ w, H (1, w) = s (q w)

/-- The `G`-map `q : W → Z` is **shrinkable over** the `G`-subset `V` of `Z`: there are an
equivariant section over `V` and a homotopy over `V` from the inclusion of `q⁻¹(V)` to the
composite of `q` with the section. -/
def ShrinksOver (q : EquivariantMap G W Z) (V : SubMulAction G Z) : Prop :=
  ∃ (s : EquivariantMap G V W) (H : C(I × equivariantPreimage q V, W)), (∀ z, q (s z) = z) ∧
    (∀ (g : G) t w, H (t, g • w) = g • H (t, w)) ∧ (∀ t w, q (H (t, w)) = q w) ∧
      (∀ w, H (0, w) = w) ∧ ∀ w, H (1, w) = s ⟨q w, w.2⟩

/-- One cut-off contraction, extended by the identity. -/
private theorem ShrinksOver.exists_step {q : EquivariantMap G W Z} {V : SubMulAction G Z}
    (h : ShrinksOver q V) {r : C(Z, ℝ)} (hr : support r ⊆ V) {c : C(Z, I)}
    (hc : ∀ (g : G) z, c (g • z) = c z) {N : Set Z} (hN : IsOpen N) (hrN : ∀ z, r z = 0 → z ∈ N)
    (hcN : ∀ z ∈ N, c z = 0) :
    ∃ (s : EquivariantMap G V W) (D : C(I × W, W)), (∀ z, q (s z) = z) ∧
      (∀ (g : G) t w, D (t, g • w) = g • D (t, w)) ∧ (∀ t w, q (D (t, w)) = q w) ∧
        (∀ w, D (0, w) = w) ∧ (∀ t w, r (q w) = 0 → D (t, w) = w) ∧
          ∀ w (hw : q w ∈ V), c (q w) = 1 → D (1, w) = s ⟨q w, hw⟩ := by
  classical
  obtain ⟨s, H, hs, hHe, hHq, hH0, hH1⟩ := h
  let D : I × W → W := fun z =>
    if hz : q z.2 ∈ V then H (z.1 * c (q z.2), ⟨z.2, hz⟩) else z.2
  have hD (t : I) (w : W) (hw : q w ∈ V) : D (t, w) = H (t * c (q w), ⟨w, hw⟩) := dite_eq_left hw
  have hDN (t : I) (w : W) (hw : c (q w) = 0) : D (t, w) = w := by
    by_cases hV : q w ∈ V
    · rw [hD t w hV, hw, mul_zero, hH0]
    · exact dite_eq_right hV
  have hDc : Continuous D := by
    refine continuous_iff_continuousAt.2 fun ⟨t, w⟩ => ?_
    by_cases hw : r (q w) = 0
    · refine (continuous_snd.continuousAt (x := (t, w))).congr ?_
      have ho : IsOpen {z : I × W | q z.2 ∈ N} := hN.preimage (by fun_prop)
      filter_upwards [ho.mem_nhds (hrN _ hw)] with z hz
      exact (hDN z.1 z.2 (hcN _ hz)).symm
    · let O : Set (I × W) := {z | r (q z.2) ≠ 0}
      have hO : IsOpen O := isOpen_ne.preimage (f := fun z : I × W => r (q z.2)) (by fun_prop)
      have h1 : Continuous fun z : O => D z := by
        have h2 : Continuous fun z : O => H (z.1.1 * c (q z.1.2), ⟨z.1.2, hr z.2⟩) := by fun_prop
        exact h2.congr fun z => (hD z.1.1 z.1.2 (hr z.2)).symm
      exact (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨(t, w), hw⟩)).1
        h1.continuousAt
  refine ⟨s, ⟨D, hDc⟩, hs, fun g t w => ?_, fun t w => ?_, fun w => ?_, fun t w hw => ?_,
    fun w hw h1 => ?_⟩
  · change D (t, g • w) = g • D (t, w)
    by_cases hw : q w ∈ V
    · have hgw : q (g • w) ∈ V := by rw [q.map_smul]; exact V.smul_mem g hw
      rw [hD t w hw, hD t _ hgw, ← hHe, q.map_smul, hc]
      rfl
    · have hgw : q (g • w) ∉ V := fun h => hw (by
        rw [q.map_smul] at h
        simpa using V.smul_mem g⁻¹ h)
      have h2 : D (t, w) = w := dite_eq_right hw
      rw [h2]
      exact dite_eq_right hgw
  · change q (D (t, w)) = q w
    by_cases hw : q w ∈ V
    · rw [hD t w hw, hHq]
    · exact congrArg q (dite_eq_right hw)
  · change D (0, w) = w
    by_cases hw : q w ∈ V
    · rw [hD 0 w hw, zero_mul, hH0]
    · exact dite_eq_right hw
  · exact hDN t w (hcN _ (hrN _ hw))
  · change D (1, w) = _
    rw [hD 1 w hw, h1, one_mul, hH1]

/-- **Shrinkable maps are recognized locally** (Dold, *Partitions of unity in the theory of
fibrations*, for `G`-maps). Let `(ρ_j)` be a locally finite partition of unity on `Z` by
`G`-invariant functions and `(V_j)` a family of `G`-subsets of `Z` with `{ρ_j ≠ 0} ⊆ V_j`. A
`G`-map `q : W → Z` which is shrinkable over each `V_j` is shrinkable. -/
theorem isEquivariantlyShrinkable_of_partitionOfUnity {ι : Type*} {q : EquivariantMap G W Z}
    (V : ι → SubMulAction G Z) (ρ : PartitionOfUnity ι Z)
    (hρ : ∀ i (g : G) z, ρ i (g • z) = ρ i z) (hρV : ∀ i, support (ρ i) ⊆ V i)
    (h : ∀ i, ShrinksOver q (V i)) : IsEquivariantlyShrinkable q := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨c, hcN, hc1, hci⟩ := exists_cutoff_of_partitionOfUnity ρ
  choose N hNo hN hcN using hcN
  choose s D hs hDe hDq hD0 hDr hD1 using fun i =>
    (h i).exists_step (hρV i) (fun g z => hci i _ _ fun j => hρ j g z) (hNo i) (hN i) (hcN i)
  -- the composite of the contractions in a list
  let R (L : List ι) (t : I) (w : W) : W := L.foldl (fun v j => D j (t, v)) w
  have hRc (L : List ι) : Continuous fun z : I × W => R L z.1 z.2 := by
    have key : ∀ (L : List ι) (u : C(I × W, W)), Continuous fun z : I × W => R L z.1 (u z) := by
      intro L
      induction L with
      | nil => exact fun u => u.continuous
      | cons j L ih => exact fun u => ih ⟨fun z => D j (z.1, u z), by fun_prop⟩
    exact key L ⟨Prod.snd, continuous_snd⟩
  have hRq (L : List ι) (t : I) (w : W) : q (R L t w) = q w := by
    induction L generalizing w with
    | nil => rfl
    | cons j L ih => exact (ih _).trans (hDq j t w)
  have hRe (L : List ι) (g : G) (t : I) (w : W) : R L t (g • w) = g • R L t w := by
    induction L generalizing w with
    | nil => rfl
    | cons j L ih => exact (congrArg (R L t) (hDe j g t w)).trans (ih _)
  have hR0 (L : List ι) (w : W) : R L 0 w = w := by
    induction L generalizing w with
    | nil => rfl
    | cons j L ih => exact (ih _).trans (hD0 j w)
  have hRf (P : ι → Prop) (L : List ι) (t : I) (w : W) (hP : ∀ j, ¬P j → ρ j (q w) = 0) :
      R (L.filter P) t w = R L t w := by
    induction L generalizing w with
    | nil => rfl
    | cons j L ih =>
      by_cases hj : P j
      · rw [List.filter_cons_of_pos (by simpa using hj)]
        exact ih _ fun k hk => by rw [hDq]; exact hP k hk
      · rw [List.filter_cons_of_neg (by simpa using hj)]
        exact (ih w hP).trans (congrArg (R L t) (hDr j t w (hP j hj)).symm)
  -- the composite of all contractions
  let A : Z → Finset ι := fun z => ρ.finsupport z
  have hA (z : Z) (j : ι) : j ∈ A z ↔ ρ j z ≠ 0 := by simp [A]
  let T : I × W → W := fun z => R ((A (q z.2)).sort (· ≤ ·)) z.1 z.2
  have hT (S : Finset ι) (t : I) (w : W) (hS : ∀ j, ρ j (q w) ≠ 0 → j ∈ S) :
      T (t, w) = R (S.sort (· ≤ ·)) t w := by
    rw [← hRf (· ∈ A (q w)) (S.sort (· ≤ ·)) t w fun j hj => not_not.1 fun h => hj ((hA _ j).2 h)]
    refine congrArg (fun L => R L t w) ?_
    refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort _ _).filter _) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).filter _)).2 fun j => ?_
    simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hj => ⟨hS j ((hA _ j).1 hj), hj⟩, fun hj => hj.2⟩
  have hloc (z : Z) : ∃ S : Finset ι, ∀ᶠ y in 𝓝 z, ∀ j, ρ j y ≠ 0 → j ∈ S := by
    obtain ⟨S, hS⟩ := ρ.locallyFinite.exists_finset_support z
    exact ⟨S, hS.mono fun y hy j hj => hy hj⟩
  have hTc : Continuous T := by
    refine continuous_iff_continuousAt.2 fun ⟨t, w⟩ => ?_
    obtain ⟨S, hS⟩ := hloc (q w)
    refine ((hRc (S.sort (· ≤ ·))).continuousAt (x := (t, w))).congr ?_
    have hq : ContinuousAt (fun z : I × W => q z.2) (t, w) :=
      (q.continuous.comp continuous_snd).continuousAt
    filter_upwards [hq.eventually hS] with z hz
    exact (hT S z.1 z.2 hz).symm
  have hTe (g : G) (t : I) (w : W) : T (t, g • w) = g • T (t, w) := by
    rw [hT (A (q w)) t (g • w) fun j hj => (hA _ j).2 (by rwa [q.map_smul, hρ] at hj)]
    exact hRe _ g t w
  -- the end of the composite depends on the point of `Z` only
  have hend (z : Z) : ∃ κ : Z → W, ContinuousAt κ z ∧
      ∀ᶠ y in 𝓝 z, q (κ y) = y ∧ ∀ w, q w = y → T (1, w) = κ y := by
    obtain ⟨S, hS⟩ := hloc z
    obtain ⟨i, hi, hi1⟩ := hc1 z
    have hiS : i ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).2 (hS.self_of_nhds i hi)
    obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hiS
    let O : Set Z := support (ρ i)
    have hO : IsOpen O := (ρ i).continuous.isOpen_support
    let κ : Z → W := fun y => if hy : y ∈ O then R L₂ 1 (s i ⟨y, hρV i hy⟩) else
      (D i (1, s i ⟨z, hρV i hi⟩))
    have hκ (y : Z) (hy : y ∈ O) : κ y = R L₂ 1 (s i ⟨y, hρV i hy⟩) := dite_eq_left hy
    refine ⟨κ, ?_, ?_⟩
    · have h1 : Continuous fun y : O => κ y := by
        have h2 : Continuous fun y : O => R L₂ 1 (s i ⟨y, hρV i y.2⟩) :=
          (hRc L₂).comp (g := fun z : I × W => R L₂ z.1 z.2)
            (f := fun y : O => ((1 : I), s i ⟨y, hρV i y.2⟩)) (by fun_prop)
        exact h2.congr fun y => (hκ y y.2).symm
      exact (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, hi⟩)).1 h1.continuousAt
    · filter_upwards [hS, hi1, hO.mem_nhds hi] with y hyS hy1 hyO
      refine ⟨by rw [hκ y hyO, hRq, hs], fun w hw => ?_⟩
      subst hw
      rw [hκ _ hyO, hT S 1 w hyS, hL]
      change (L₁ ++ i :: L₂).foldl (fun v j => D j (1, v)) w = _
      rw [List.foldl_append, List.foldl_cons]
      refine congrArg (R L₂ 1) ?_
      have hq := hRq L₁ 1 w
      have hV : q (R L₁ 1 w) ∈ V i := by rw [hq]; exact hρV i hyO
      refine (hD1 i (R L₁ 1 w) hV (by rw [hq]; exact hy1)).trans ?_
      exact congrArg (s i) (Subtype.ext hq)
  have hsec (z : Z) : ∃ v : W, q v = z ∧ ∀ w, q w = z → T (1, w) = v := by
    obtain ⟨κ, -, hκ⟩ := hend z
    exact ⟨κ z, hκ.self_of_nhds⟩
  choose S hSq hST using hsec
  have hSc : Continuous S := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨κ, hκc, hκ⟩ := hend z
    refine hκc.congr ?_
    filter_upwards [hκ] with y hy
    rw [← hy.2 (S y) (hSq y), hST y (S y) (hSq y)]
  refine ⟨⟨⟨S, hSc⟩, fun g z => ?_⟩, ⟨T, hTc⟩, hSq, hTe, fun t w => hRq _ t w, fun w => hR0 _ w,
    fun w => hST _ w rfl⟩
  change S (g • z) = g • S z
  rw [← hST (g • z) (g • S z) (by rw [q.map_smul, hSq]), hTe, hST z (S z) (hSq z)]

end Shrinkable

end TopComb

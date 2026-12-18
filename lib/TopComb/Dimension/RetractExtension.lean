module

public import TopComb.Dimension.NerveMap
public import TopComb.Homotopy.RelativeExtension
public import TopComb.Homotopy.EuclideanRetractExtension
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity

/-!
# Extending maps into connected compact Euclidean neighborhood retracts

`TopComb.exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`: let `X` be
paracompact Hausdorff with `dim X ≤ n` (PaperLib's `HasCoveringDimLE`) and let `Y` be a compact,
`(n - 1)`-connected Euclidean neighborhood retract (`TopComb.IsEuclideanNeighborhoodRetract`).
Every map from a closed subset `A ⊆ X` to `Y` extends to `X`.

This is Lemma II.9.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (p. 104),
for compact Euclidean neighborhood retracts in place of compact polyhedra (compact polyhedra are
such retracts, `TopComb.IsEuclideanNeighborhoodRetract.realization`). The proof follows the book,
which uses of the polyhedron only that it is an absolute neighborhood retract.

* **Nerve approximation**
  (`TopComb.exists_partitionOfUnity_homotopic_comp_partitionNerveMapOn`). Embed `Y` in `ℝ^N` by
  `e` with a retraction `r` defined on the `ε`-thickening of `e(Y)`. Finitely many sets
  `e⁻¹(B(e(y), ε/2))` cover `Y`; a partition of unity `ρ` on `X` of order at most `n + 1`,
  subordinate to `X \ A` and to open sets meeting `A` in the inverse images of these sets, has a
  nerve of dimension at most `n`. The map `ψ(x) = r(∑ xᵢ e(yᵢ))` on the realization of the nerve
  of `ρ` on `A` is defined since the points `e(yᵢ)` of a face lie in one ball of radius `ε/2`
  about a point of `e(Y)`, and `φ` is homotopic to `ψ` composed with the barycentric map, by the
  straight-line homotopy in `ℝ^N` followed by `r`.
* **Extension over the nerve**: `ψ` extends over the nerve of `ρ` on `X`, which has dimension at
  most `n` (`TopComb.HomotopyExtension.exists_extension_realizationMap_of_isConnBelow`).
* **Borsuk's theorem**
  (`TopComb.HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract`):
  `φ` is homotopic to a map that extends, so it extends.
-/

@[expose] public section

noncomputable section

open Set Metric AbstractSimplicialComplex unitInterval

namespace TopComb

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Convex combinations given by the barycentric coordinates of a point of a realization lie in a
ball containing the points of the support. -/
private theorem sum_smul_mem_ball {κ : Type*} [Fintype κ] {K : AbstractSimplicialComplex κ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : κ → E) (x : K.Realization) {c : E}
    {δ : ℝ} (hv : ∀ o ∈ x.1.support, v o ∈ ball c δ) : ∑ o, x.1 o • v o ∈ ball c δ := by
  rw [← Finset.sum_subset (Finset.subset_univ x.1.support) fun o _ ho => by
    rw [Finsupp.notMem_support_iff.1 ho, zero_smul]]
  refine (convex_ball c δ).sum_mem (fun o _ => Realization.nonneg K x o) ?_ hv
  have := Realization.sum_eq_one K x
  rwa [Finsupp.sum] at this

/-- **Maps into a compact Euclidean neighborhood retract factor through a nerve up to homotopy.**
Let `X` be paracompact Hausdorff with `dim X ≤ n`, let `Y` be a compact Euclidean neighborhood
retract and let `φ : A → Y` be a map on a closed subset `A ⊆ X`. There are a finite set `s ⊆ Y`, a
partition of unity `ρ` on `X` indexed by `Option s`, whose nerve on every subset has dimension at
most `n`, and a map `ψ` from the realization of the nerve of `ρ` on `A` to `Y`, such that `φ` is
homotopic to `ψ` composed with the barycentric map `A → |N_A(ρ)|`. -/
theorem exists_partitionOfUnity_homotopic_comp_partitionNerveMapOn [ParacompactSpace X]
    [T2Space X] (hdim : HasCoveringDimLE X n) {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (hY : IsEuclideanNeighborhoodRetract Y) {A : Set X} (hA : IsClosed A) (φ : C(A, Y)) :
    ∃ (s : Finset Y) (ρ : PartitionOfUnity (Option s) X)
      (ψ : C((Nerve.partitionNerveOn ρ A).Realization, Y)),
      (∀ B : Set X, (Nerve.partitionNerveOn ρ B).dimension ≤ n) ∧
      φ.Homotopic (ψ.comp (Nerve.partitionNerveMapOn ρ A)) := by
  classical
  obtain ⟨y₀⟩ := hY.nonempty
  obtain ⟨N, e, r, ε, he, hε, hr, hre⟩ := hY.exists_thickening
  -- a finite cover of `Y` by inverse images of balls of radius `ε / 2`
  let V : Y → Set Y := fun y => e ⁻¹' ball (e y) (ε / 2)
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_ball.preimage he.continuous
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover V fun y =>
    (hVo y).mem_nhds (mem_ball_self (half_pos hε))
  -- open sets of `X` meeting `A` in the inverse images of the sets of the cover
  have hst : ∀ y : s, ∃ t : Set X, IsOpen t ∧ Subtype.val ⁻¹' t = φ ⁻¹' V y :=
    fun y => isOpen_induced_iff.1 ((hVo y).preimage φ.continuous)
  choose t hto hteq using hst
  let U : Option s → Set X := fun o => o.elim Aᶜ t
  have hUo : ∀ o, IsOpen (U o) := fun o => by
    cases o with
    | none => exact hA.isOpen_compl
    | some y => exact hto y
  have hUc : ⋃ o, U o = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · have hmem : φ ⟨x, hx⟩ ∈ ⋃ y ∈ s, V y := hs ▸ mem_univ _
      obtain ⟨y, hy, hyV⟩ := mem_iUnion₂.1 hmem
      refine mem_iUnion.2 ⟨some ⟨y, hy⟩, ?_⟩
      have : (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' t ⟨y, hy⟩ := by
        rw [hteq]
        exact hyV
      exact this
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim U hUo hUc
  -- the vertices `e(y)` in `ℝ^N`
  let v : Option s → EuclideanSpace ℝ (Fin N) := fun o => o.elim (e y₀) fun y => e y
  have hv : ∀ o (a : A), ρ o a ≠ 0 → v o ∈ ball (e (φ a)) (ε / 2) := by
    intro o a h
    cases o with
    | none => exact absurd (Nerve.mem_of_isSubordinate ρ hρ h) (not_not.2 a.2)
    | some y =>
      have ha : a ∈ Subtype.val ⁻¹' t y := Nerve.mem_of_isSubordinate ρ hρ h
      rw [hteq] at ha
      rw [mem_ball_comm]
      exact ha
  have hthick : ∀ (c : Y) (z : EuclideanSpace ℝ (Fin N)), z ∈ ball (e c) (ε / 2) →
      z ∈ thickening ε (range e) := fun c z hz =>
    mem_thickening_iff.2 ⟨e c, mem_range_self c, (mem_ball.1 hz).trans (half_lt_self hε)⟩
  -- the map `ψ` on the realization of the nerve on `A`
  have hψ : ∀ x : (Nerve.partitionNerveOn ρ A).Realization,
      ∑ o, x.1 o • v o ∈ thickening ε (range e) := by
    intro x
    rcases (support_mem _ x).2 with ⟨a, ha, hsub⟩ | ⟨i, hi⟩
    · refine hthick (φ ⟨a, ha⟩) _ (sum_smul_mem_ball v x fun o ho => ?_)
      exact hv o ⟨a, ha⟩ ((ρ.mem_finsupport a).1 (hsub ho))
    · have hc : v i ∈ range e := by
        cases i with
        | none => exact mem_range_self y₀
        | some y => exact mem_range_self (y : Y)
      obtain ⟨c, hc⟩ := hc
      refine hthick c _ (sum_smul_mem_ball v x fun o ho => ?_)
      rw [hi, Finset.mem_singleton] at ho
      rw [ho, hc]
      exact mem_ball_self (half_pos hε)
  have hsumc : Continuous fun x : (Nerve.partitionNerveOn ρ A).Realization =>
      ∑ o, x.1 o • v o :=
    continuous_finsetSum _ fun o _ =>
      ((continuous_apply o).comp (continuous_realization_coe _)).smul continuous_const
  let ψ : C((Nerve.partitionNerveOn ρ A).Realization, Y) :=
    ⟨fun x => r (∑ o, x.1 o • v o), hr.comp_continuous hsumc hψ⟩
  -- the straight-line homotopy in `ℝ^N`, followed by `r`
  let w : A → EuclideanSpace ℝ (Fin N) := fun a => ∑ o, ρ o a • v o
  have hwc : Continuous w := continuous_finsetSum _ fun o _ =>
    ((ρ o).continuous.comp continuous_subtype_val).smul continuous_const
  have hw : ∀ a : A, w a ∈ ball (e (φ a)) (ε / 2) := fun a =>
    sum_smul_mem_ball v (Nerve.partitionNerveMapOn ρ A a) fun o ho =>
      hv o a ((ρ.mem_finsupport a).1 (by rwa [Nerve.support_partitionNerveMapOn] at ho))
  let h : I × A → EuclideanSpace ℝ (Fin N) := fun p =>
    (1 - (p.1 : ℝ)) • e (φ p.2) + (p.1 : ℝ) • w p.2
  have hhc : Continuous h := by fun_prop
  have hh : ∀ p, h p ∈ thickening ε (range e) := fun p =>
    hthick (φ p.2) _ (convex_ball _ _ (mem_ball_self (half_pos hε)) (hw p.2)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _))
  let F : C(I × A, Y) := ⟨fun p => r (h p), hr.comp_continuous hhc hh⟩
  refine ⟨s, ρ, ψ, fun B => Nerve.dimension_partitionNerveOn_le ρ fun a _ => hcard a,
    ⟨{ toContinuousMap := F, map_zero_left := fun a => ?_, map_one_left := fun a => ?_ }⟩⟩
  · simp only [F, h, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hre]
  · simp only [F, h, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
    rfl

/-- **Lemma II.9.1 for compact Euclidean neighborhood retracts.** Let `X` be paracompact
Hausdorff with `dim X ≤ n`, `A ⊆ X` closed, and `Y` a compact, `(n - 1)`-connected Euclidean
neighborhood retract. Every map `A → Y` extends to a map `X → Y`. -/
theorem exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract
    [ParacompactSpace X] [T2Space X] (hdim : HasCoveringDimLE X n) {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] (hYr : IsEuclideanNeighborhoodRetract Y)
    (hY : TopologicalSpace.IsConnBelow n Y) {A : Set X} (hA : IsClosed A) (φ : C(A, Y)) :
    ∃ F : C(X, Y), ∀ a : A, F a = φ a := by
  obtain ⟨s, ρ, ψ, hdimρ, hφ⟩ :=
    exists_partitionOfUnity_homotopic_comp_partitionNerveMapOn hdim hYr hA φ
  obtain ⟨F, hF⟩ := HomotopyExtension.exists_extension_realizationMap_of_isConnBelow
    (Nerve.partitionNerve ρ) (Nerve.partitionNerveOn_mono ρ (subset_univ A)) (hdimρ univ) hY ψ
  refine HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract hYr hA
    hφ ⟨F.comp (Nerve.partitionNerveMap ρ), fun a => ?_⟩
  rw [ContinuousMap.comp_apply, ← Nerve.realizationMap_partitionNerveMapOn_univ, ← hF]
  rfl

end TopComb

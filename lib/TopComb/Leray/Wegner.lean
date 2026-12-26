module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Leray.Collapsible

/-!
# Wegner's theorem: nerves of convex sets are `d`-collapsible

The nerve of finitely many convex sets in a real vector space of dimension `d` is `d`-collapsible
(`TopComb.Leray.isCollapsible_nerveFaces_of_convex`), hence `d`-Leray over every commutative ring.

* `TopComb.Leray.nerveFaces U`: the finite sets of indices `s` with `⋂ i ∈ s, U i ≠ ∅`, as a family
  of finite sets;
* `TopComb.Leray.exists_isCompact_nerveFaces_eq`: finitely many convex sets have the same nerve as
  suitable compact convex sets in the Euclidean space;
* `TopComb.Leray.isCollapsible_nerveFaces_of_isCompact`: the theorem for compact convex sets.

For compact convex sets the proof considers the points of smallest norm in the nonempty
intersections. Let `x` be one of these points with the largest norm and let `L` be a minimal set of
indices whose intersection has `x` as its point of smallest norm. By Helly's theorem `L` has at most
`d` elements, and every face that contains `L` consists of indices of sets that contain `x`. The
sets with indices outside `L` are replaced by small closed neighborhoods, so that the
faces that contain `L` are exactly those whose intersection contains no point of norm smaller than
`‖x‖`. A ball with center `0` cuts off these intersections, and the intersections of the sets with
the ball have as nerve the complex after an elementary `d`-collapse. This way no assumption on the
general position of the sets is needed.

## References

* G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch. Math. 26 (1975), 317–321.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.Leray

/-- The nerve of a family of sets, as a family of finite sets of indices: `s` belongs to it if the
intersection of the sets `U i` with `i ∈ s` is nonempty. -/
def nerveFaces {X ι : Type*} (U : ι → Set X) : Set (Finset ι) := {s | (⋂ i ∈ s, U i).Nonempty}

section Sets

variable {X ι κ : Type*} {U : ι → Set X}

theorem mem_nerveFaces {s : Finset ι} : s ∈ nerveFaces U ↔ (⋂ i ∈ s, U i).Nonempty := Iff.rfl

theorem isLowerSet_nerveFaces (U : ι → Set X) : IsLowerSet (nerveFaces U) := fun _ _ hba ha =>
  ha.mono (Set.biInter_mono hba fun _ _ => subset_rfl)

theorem preimage_nerveFaces [DecidableEq ι] (U : ι → Set X) (f : κ → ι) :
    {s : Finset κ | s.image f ∈ nerveFaces U} = nerveFaces fun k => U (f k) := by
  ext s
  simp only [Set.mem_ofPred_eq, mem_nerveFaces, Finset.mem_image, Set.iInter_exists,
    Set.biInter_and', Set.iInter_iInter_eq_right]

/-- Families of open sets whose members and intersections correspond under a bijection have the same
nerve. -/
theorem nerveFaces_preimage {Y : Type*} (e : Y ≃ X) (U : ι → Set X) :
    nerveFaces (fun i => e ⁻¹' U i) = nerveFaces U := by
  ext s
  simp only [mem_nerveFaces, ← Set.preimage_iInter]
  exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩

end Sets

/-! ### Compact convex sets -/

/-- Finitely many compact sets without a common point have open neighborhoods of a common radius
without a common point. -/
theorem exists_iInter_thickening_eq_empty {X ι : Type*} [MetricSpace X] [Nonempty ι]
    {C : ι → Set X} (hC : ∀ i, IsCompact (C i)) (h : ⋂ i, C i = ∅) :
    ∃ ε > 0, ⋂ i, Metric.thickening ε (C i) = ∅ := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ x, ∀ i, ∃ y ∈ C i, dist x y < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨x, hx⟩ := hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact ⟨x, fun i => Metric.mem_thickening_iff.1 (Set.mem_iInter.1 hx i)⟩
  choose x y hy hxy using h1
  let i₀ := Classical.arbitrary ι
  obtain ⟨z, -, φ, hφ, hz⟩ := (hC i₀).tendsto_subseq fun n => hy n i₀
  have h0 : Filter.Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hx : Filter.Tendsto (fun n => x (φ n)) Filter.atTop (nhds z) :=
    tendsto_of_tendsto_of_dist hz (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (hxy (φ n) i₀).le) h0)
  have h2 : z ∈ ⋂ i, C i := Set.mem_iInter.2 fun i =>
    (hC i).isClosed.mem_of_tendsto
      (tendsto_of_tendsto_of_dist hx (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hxy (φ n) i).le) h0))
      (Filter.Eventually.of_forall fun n => hy (φ n) i)
  rw [h] at h2
  exact h2

/-- A nonempty closed convex set in a finite-dimensional inner product space has a point of smallest
norm, and every point with the same norm is equal to it. -/
theorem exists_unique_norm_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {A : Set F} (hA : IsClosed A) (hc : Convex ℝ A) (hne : A.Nonempty) :
    ∃ p ∈ A, ∀ y ∈ A, ‖y‖ ≤ ‖p‖ → y = p := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨p, hp, hpA⟩ := hA.exists_infDist_eq_dist hne 0
  have hmin : ∀ y ∈ A, ‖p‖ ≤ ‖y‖ := fun y hy => by
    have := Metric.infDist_le_dist_of_mem (x := 0) hy
    rwa [hpA, dist_zero_left, dist_zero_left] at this
  refine ⟨p, hp, fun y hy hyp => ?_⟩
  by_contra hyne
  have h1 : ‖(1 / 2 : ℝ) • (y + p)‖ < ‖y‖ :=
    (norm_midpoint_lt_iff (hyp.antisymm (hmin y hy))).2 hyne
  have h2 : (1 / 2 : ℝ) • (y + p) ∈ A := by
    rw [smul_add]
    exact hc hy hp (by norm_num) (by norm_num) (by norm_num)
  exact absurd (hmin _ h2) (not_le.2 (h1.trans_le hyp))

/-- Finitely many compact sets have the same nerve as sets that lie between them and their
neighborhoods of a small radius. -/
theorem exists_forall_nerveFaces_eq {X ι : Type*} [MetricSpace X] [Nonempty X] [Finite ι]
    {C : ι → Set X} (hC : ∀ i, IsCompact (C i)) :
    ∃ ε > 0, ∀ D : ι → Set X, (∀ i, C i ⊆ D i) → (∀ i, D i ⊆ Metric.thickening ε (C i)) →
      nerveFaces D = nerveFaces C := by
  classical
  have hex : ∀ s : Finset ι, ∃ ε > 0, s ∉ nerveFaces C →
      ⋂ i ∈ s, Metric.thickening ε (C i) = ∅ := by
    intro s
    by_cases hs : s ∈ nerveFaces C
    · exact ⟨1, one_pos, fun h => absurd hs h⟩
    have hne : Nonempty s := by
      rw [Finset.nonempty_coe_sort, Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hs ⟨Classical.arbitrary X, by simp⟩
    obtain ⟨ε, hε, h⟩ := exists_iInter_thickening_eq_empty (C := fun i : s => C i)
      (fun i => hC i) (by
        rw [← Set.not_nonempty_iff_eq_empty]
        rintro ⟨x, hx⟩
        exact hs ⟨x, Set.mem_iInter₂.2 fun i hi => Set.mem_iInter.1 hx ⟨i, hi⟩⟩)
    refine ⟨ε, hε, fun _ => ?_⟩
    rw [← h]
    exact (Set.iInter_subtype (· ∈ s) fun i => Metric.thickening ε (C i)).symm
  choose ε hε hεC using hex
  obtain ⟨s₀, hs₀⟩ := Finite.exists_min ε
  refine ⟨ε s₀, hε s₀, fun D hCD hD => ?_⟩
  ext s
  constructor
  · rintro ⟨x, hx⟩
    by_contra hs
    have h1 : x ∈ ⋂ i ∈ s, Metric.thickening (ε s) (C i) := Set.mem_iInter₂.2 fun i hi =>
      Metric.thickening_mono (hs₀ s) _ (hD i (Set.mem_iInter₂.1 hx i hi))
    rw [hεC s hs] at h1
    exact h1
  · exact fun hs => hs.mono (Set.iInter₂_mono fun i _ => hCD i)

section Compact

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*}

/-- **Leaving out a set keeps the point of smallest norm.** Let `p` be a point of smallest norm in
the intersection of more than `d` convex sets in a Euclidean space of dimension `d`. Then one of the
sets can be left out such that no point of the intersection of the remaining sets has a smaller norm
than `p`. This is a consequence of Helly's theorem for the sets and an open ball. -/
theorem exists_forall_mem_erase_norm_le [DecidableEq ι] {C : ι → Set F} (hc : ∀ i, Convex ℝ (C i))
    {s : Finset ι} (hs : finrank ℝ F < #s) {p : F} (hp : p ∈ ⋂ i ∈ s, C i)
    (hmin : ∀ y ∈ ⋂ i ∈ s, C i, ‖p‖ ≤ ‖y‖) :
    ∃ i ∈ s, ∀ y ∈ ⋂ j ∈ s.erase i, C j, ‖p‖ ≤ ‖y‖ := by
  classical
  let G : Option ι → Set F := fun o => o.elim (Metric.ball 0 ‖p‖) C
  obtain ⟨I, hIs, hIc, hI⟩ : ∃ I ⊆ insertNone s, #I ≤ finrank ℝ F + 1 ∧
      ¬ (⋂ o ∈ I, G o).Nonempty := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := G) (s := insertNone s) (fun o _ => by
      cases o with
      | none => exact convex_ball _ _
      | some i => exact hc i) fun I hI hI' => hcon I hI hI'
    have h1 : x ∈ Metric.ball 0 ‖p‖ := Set.mem_iInter₂.1 hx none none_mem_insertNone
    have h2 : x ∈ ⋂ i ∈ s, C i := Set.mem_iInter₂.2 fun i hi =>
      Set.mem_iInter₂.1 hx (some i) (some_mem_insertNone.2 hi)
    rw [mem_ball_zero_iff] at h1
    exact absurd h1 (not_lt.2 (hmin x h2))
  obtain ⟨i, his, hiI⟩ : ∃ i ∈ s, some i ∉ I := by
    by_contra hcon
    push Not at hcon
    have h1 : insertNone s = I := by
      by_cases hn : none ∈ I
      · refine Subset.antisymm (fun o ho => ?_) hIs
        cases o with
        | none => exact hn
        | some i => exact hcon i (some_mem_insertNone.1 ho)
      · refine absurd ⟨p, Set.mem_iInter₂.2 fun o ho => ?_⟩ hI
        cases o with
        | none => exact absurd ho hn
        | some i => exact Set.mem_iInter₂.1 hp i (some_mem_insertNone.1 (hIs ho))
    rw [← h1, card_insertNone] at hIc
    omega
  refine ⟨i, his, fun y hy => ?_⟩
  by_contra hlt
  refine hI ⟨y, Set.mem_iInter₂.2 fun o ho => ?_⟩
  cases o with
  | none => exact mem_ball_zero_iff.2 (not_le.1 hlt)
  | some j =>
    exact Set.mem_iInter₂.1 hy j (mem_erase.2 ⟨fun h => hiI (h ▸ ho),
      some_mem_insertNone.1 (hIs ho)⟩)

/-- **Wegner's theorem** for compact sets: the nerve of finitely many compact convex sets in a
Euclidean space of dimension `d` is `d`-collapsible. -/
theorem isCollapsible_nerveFaces_of_isCompact [Finite ι] {C : ι → Set F}
    (hC : ∀ i, IsCompact (C i)) (hc : ∀ i, Convex ℝ (C i)) :
    IsCollapsible (finrank ℝ F) (nerveFaces C) := by
  classical
  have := Fintype.ofFinite ι
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  induction hn : (nerveFaces C).ncard using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  subst hn
  have hlow := isLowerSet_nerveFaces C
  have h0 : ∅ ∈ nerveFaces C := ⟨0, by simp⟩
  -- the points of smallest norm
  have hex : ∀ s : Finset ι, ∃ p, s ∈ nerveFaces C → p ∈ ⋂ i ∈ s, C i ∧
      ∀ y ∈ ⋂ i ∈ s, C i, ‖y‖ ≤ ‖p‖ → y = p := by
    intro s
    by_cases hs : s ∈ nerveFaces C
    · obtain ⟨p, hp, hp'⟩ := exists_unique_norm_le
        (isClosed_biInter fun i (_ : i ∈ s) => (hC i).isClosed)
        (convex_iInter₂ fun i (_ : i ∈ s) => hc i) hs
      exact ⟨p, fun _ => ⟨hp, hp'⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose q hq using hex
  have hqmin : ∀ s ∈ nerveFaces C, ∀ y ∈ ⋂ i ∈ s, C i, ‖q s‖ ≤ ‖y‖ := fun s hs y hy => by
    by_contra hlt
    have h1 := (hq s hs).2 y hy (not_le.1 hlt).le
    exact hlt (h1 ▸ le_rfl)
  -- a point with the largest norm, and a minimal face that defines it
  obtain ⟨s₀, hs₀, hmax⟩ := Set.exists_max_image (nerveFaces C) (fun s => ‖q s‖) (Set.toFinite _)
    ⟨∅, h0⟩
  set x := q s₀ with hx
  obtain ⟨L, hLmin⟩ := (Set.toFinite {s | s ∈ nerveFaces C ∧ q s = x}).exists_minimal
    ⟨s₀, hs₀, rfl⟩
  obtain ⟨hLN, hLx⟩ := hLmin.prop
  have hxL : ∀ i ∈ L, x ∈ C i := fun i hi => hLx ▸ Set.mem_iInter₂.1 (hq L hLN).1 i hi
  have hlt : ∀ t, t ⊂ L → ‖q t‖ < ‖x‖ := by
    intro t ht
    have htN : t ∈ nerveFaces C := hlow ht.subset hLN
    have hxt : x ∈ ⋂ i ∈ t, C i := Set.mem_iInter₂.2 fun i hi => hxL i (ht.subset hi)
    by_contra hge
    exact ht.not_subset (hLmin.le_of_le ⟨htN, ((hq t htN).2 x hxt (not_lt.1 hge)).symm⟩ ht.subset)
  have hLc : #L ≤ finrank ℝ F := by
    by_contra hcard
    obtain ⟨i, hi, h1⟩ := exists_forall_mem_erase_norm_le hc (not_le.1 hcard) (hq L hLN).1
      (hqmin L hLN)
    have h2 := h1 _ (hq _ (hlow (erase_subset i L) hLN)).1
    rw [hLx] at h2
    exact absurd (hlt _ (erase_ssubset hi)) (not_lt.2 h2)
  -- all faces that contain `L` consist of indices of sets that contain `x`
  have hM : ∀ s ∈ nerveFaces C, L ⊆ s → s ⊆ univ.filter fun i => x ∈ C i := by
    intro s hs hLs i hi
    have h1 : q s ∈ ⋂ i ∈ L, C i :=
      Set.mem_iInter₂.2 fun i hi => Set.mem_iInter₂.1 (hq s hs).1 i (hLs hi)
    have h2 : q s = x := by
      rw [← hLx]
      exact (hq L hLN).2 _ h1 (by rw [hLx]; exact hmax s hs)
    exact mem_filter.2 ⟨mem_univ i, h2 ▸ Set.mem_iInter₂.1 (hq s hs).1 i hi⟩
  have hstep : IsElementaryCollapse (finrank ℝ F) (nerveFaces C)
      {ρ | ρ ∈ nerveFaces C ∧ ¬ L ⊆ ρ} :=
    ⟨L, univ.filter fun i => x ∈ C i, fun i hi => mem_filter.2 ⟨mem_univ i, hxL i hi⟩,
      ⟨x, Set.mem_iInter₂.2 fun i hi => (mem_filter.1 hi).2⟩, hLc, hM, rfl⟩
  refine Relation.ReflTransGen.head hstep ?_
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · have h1 : {ρ | ρ ∈ nerveFaces C ∧ ¬ ∅ ⊆ ρ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ρ hρ => hρ.2 (empty_subset ρ)
    rw [h1]
  -- small closed neighborhoods of the sets with indices outside `L`
  obtain ⟨ε, hε, hnerve⟩ := exists_forall_nerveFaces_eq hC
  let D : ι → Set F := fun i => if i ∈ L then C i else Metric.cthickening (ε / 2) (C i)
  have hCD : ∀ i, C i ⊆ D i := fun i => by
    by_cases hi : i ∈ L
    · simp only [D, hi, ite_true, subset_rfl]
    · simp only [D, hi, ite_false]
      exact Metric.self_subset_cthickening _
  have hDN : nerveFaces D = nerveFaces C := by
    refine hnerve D hCD fun i => ?_
    by_cases hi : i ∈ L
    · simp only [D, hi, ite_true]
      exact Metric.self_subset_thickening hε _
    · simp only [D, hi, ite_false]
      exact Metric.cthickening_subset_thickening' hε (half_lt_self hε) _
  have hDC : ∀ i, IsCompact (D i) := fun i => by
    by_cases hi : i ∈ L
    · simp only [D, hi, ite_true, hC i]
    · simp only [D, hi, ite_false]
      exact (hC i).cthickening
  have hDc : ∀ i, Convex ℝ (D i) := fun i => by
    by_cases hi : i ∈ L
    · simp only [D, hi, ite_true, hc i]
    · simp only [D, hi, ite_false]
      exact (hc i).cthickening _
  -- the faces that do not contain `L` have points of smaller norm
  have hpt : ∀ s, ∃ p, s ∈ nerveFaces C → ¬ L ⊆ s → p ∈ ⋂ i ∈ s, D i ∧ ‖p‖ < ‖x‖ := by
    intro s
    by_cases hs : s ∈ nerveFaces C ∧ ¬ L ⊆ s
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    obtain ⟨hs, hLs⟩ := hs
    have hssub : s ∩ L ⊂ L := ⟨inter_subset_right, fun h => hLs fun i hi => (mem_inter.1 (h hi)).1⟩
    have hyN : s ∩ L ∈ nerveFaces C := hlow inter_subset_left hs
    set y := q (s ∩ L) with hy
    obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖y - q s‖ ≤ ε / 2 := by
      refine ⟨min 1 (ε / 2 / (‖y - q s‖ + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
      calc min 1 (ε / 2 / (‖y - q s‖ + 1)) * ‖y - q s‖
          ≤ ε / 2 / (‖y - q s‖ + 1) * (‖y - q s‖ + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    refine ⟨(1 - t) • q s + t • y, fun _ _ => ⟨Set.mem_iInter₂.2 fun i hi => ?_, ?_⟩⟩
    · have h1 := Set.mem_iInter₂.1 (hq s hs).1 i hi
      by_cases hiL : i ∈ L
      · simp only [D, hiL, ite_true]
        exact hc i h1 (Set.mem_iInter₂.1 (hq _ hyN).1 i (mem_inter.2 ⟨hi, hiL⟩)) (by linarith)
          ht0.le (by ring)
      · simp only [D, hiL, ite_false]
        refine Metric.mem_cthickening_of_dist_le _ (q s) _ _ h1 ?_
        have h2 : (1 - t) • q s + t • y - q s = t • (y - q s) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rwa [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg ht0.le]
    · have h1 : ‖q s‖ ≤ ‖x‖ := hmax s hs
      have h2 : ‖y‖ < ‖x‖ := hlt _ hssub
      calc ‖(1 - t) • q s + t • y‖ ≤ (1 - t) * ‖q s‖ + t * ‖y‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
              Real.norm_of_nonneg (by linarith)]
        _ < ‖x‖ := by nlinarith
  choose p hp using hpt
  -- a ball cuts off the faces that contain `L`
  have hLe : ¬ L ⊆ ∅ := fun h => hLne.ne_empty (subset_empty.1 h)
  obtain ⟨s₁, hs₁, hρ⟩ := Set.exists_max_image {ρ | ρ ∈ nerveFaces C ∧ ¬ L ⊆ ρ} (fun s => ‖p s‖)
    (Set.toFinite _) ⟨∅, h0, hLe⟩
  have hN' : nerveFaces (fun i => D i ∩ Metric.closedBall 0 ‖p s₁‖) =
      {ρ | ρ ∈ nerveFaces C ∧ ¬ L ⊆ ρ} := by
    ext s
    constructor
    · rintro ⟨w, hw⟩
      have hw' : w ∈ ⋂ i ∈ s, D i := Set.mem_iInter₂.2 fun i hi => (Set.mem_iInter₂.1 hw i hi).1
      refine ⟨hDN ▸ ⟨w, hw'⟩, fun hLs => ?_⟩
      have h1 : w ∈ ⋂ i ∈ L, C i := Set.mem_iInter₂.2 fun i hi => by
        have := Set.mem_iInter₂.1 hw' i (hLs hi)
        simpa only [D, hi, ite_true] using this
      have h2 := hqmin L hLN w h1
      rw [hLx] at h2
      obtain ⟨i, hi⟩ := hLne
      have h3 := mem_closedBall_zero_iff.1 (Set.mem_iInter₂.1 hw i (hLs hi)).2
      exact absurd ((hp s₁ hs₁.1 hs₁.2).2) (not_lt.2 (h2.trans h3))
    · rintro ⟨hs, hLs⟩
      exact ⟨p s, Set.mem_iInter₂.2 fun i hi => ⟨Set.mem_iInter₂.1 (hp s hs hLs).1 i hi,
        mem_closedBall_zero_iff.2 (hρ s ⟨hs, hLs⟩)⟩⟩
  rw [← hN']
  refine ih _ ?_ (fun i => (hDC i).inter_right Metric.isClosed_closedBall)
    (fun i => (hDc i).inter (convex_closedBall _ _)) rfl
  rw [hN']
  exact Set.ncard_lt_ncard ⟨fun s hs => hs.1, fun h => (h hLN).2 (Subset.refl L)⟩ (Set.toFinite _)

end Compact

/-! ### Convex sets -/

/-- Finitely many convex sets in a real vector space of dimension `d` have the same nerve as
suitable compact convex sets in the Euclidean space of dimension `d`: the convex hulls of chosen
points of the nonempty intersections. -/
theorem exists_isCompact_nerveFaces_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i)) :
    ∃ C : ι → Set (EuclideanSpace ℝ (Fin (finrank ℝ E))), (∀ i, IsCompact (C i)) ∧
      (∀ i, Convex ℝ (C i)) ∧ nerveFaces C = nerveFaces U := by
  classical
  let g : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  choose p hp using fun s : nerveFaces U => s.2
  let C : ι → Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) := fun i =>
    convexHull ℝ ((fun s => g (p s)) '' {s | i ∈ s.1})
  have hCU : ∀ i, C i ⊆ g '' U i := fun i => by
    refine convexHull_min ?_ ((hU i).linear_image g.toLinearMap)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨p s, Set.mem_iInter₂.1 (hp s) i hs, rfl⟩
  refine ⟨C, fun i => ((Set.toFinite _).image _).isCompact_convexHull (𝕜 := ℝ),
    fun i => convex_convexHull ℝ _, ?_⟩
  ext s
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨g.symm x, Set.mem_iInter₂.2 fun i hi => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hCU i (Set.mem_iInter₂.1 hx i hi)
    rwa [g.symm_apply_apply]
  · exact fun hs => ⟨g (p ⟨s, hs⟩), Set.mem_iInter₂.2 fun i hi =>
      subset_convexHull ℝ _ ⟨⟨s, hs⟩, hi, rfl⟩⟩

/-- **Wegner's theorem** (G. Wegner, *d-collapsing and nerves of families of convex sets* (1975)):
the nerve of finitely many convex sets in a real vector space of dimension `d` is `d`-collapsible.
-/
theorem isCollapsible_nerveFaces_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i)) :
    IsCollapsible (finrank ℝ E) (nerveFaces U) := by
  obtain ⟨C, hC, hc, hCU⟩ := exists_isCompact_nerveFaces_eq hU
  have h := isCollapsible_nerveFaces_of_isCompact hC hc
  rwa [hCU, finrank_euclideanSpace_fin] at h

/-- The nerve of finitely many convex sets in a real vector space of dimension `d` is `d`-Leray,
over every commutative ring. -/
theorem isLeray_nerveFaces_of_convex (R : Type*) [CommRing R] {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] [LinearOrder ι] {U : ι → Set E}
    (hU : ∀ i, Convex ℝ (U i)) : IsLeray R (finrank ℝ E) (nerveFaces U) :=
  (isCollapsible_nerveFaces_of_convex hU).isLeray (isLowerSet_nerveFaces U)

end TopComb.Leray

module

public import TopComb.ConvexPosition.HortonSpaceHoles
public import TopComb.Convex.GeneralPositionBisection
import Mathlib.Topology.Baire.CompleteMetrizable
import TopComb.ConvexPosition.CentralProjections
import TopComb.ConvexPosition.InteriorPoints

/-!
# Existence of Horton sets in higher dimensions

For every `d` and every `n` there is a Horton set with `n` points in `ℝ^d`. It is constructed by
induction on the dimension: the points of a Horton set in `ℝ^(d-1)`, numbered from left to right,
are provided with heights, and this is done by induction on the number of points. Let `p` be the
prime number that belongs to the dimension. The residue classes modulo `p` are Horton sets with
fewer points, and they have suitable heights. The class of the residue `r` is then moved upwards by
`M^r`, where the number `M` is large. In this way each class lies high above the union of the
preceding classes. The conditions on the heights are strict inequalities, so that they remain true
after small changes of the heights, and for almost all heights the points are in general position.

It follows that for every `n` there are `n` points in general position in `ℝ^d` without holes with
more than `2^(d-1) (P(d-1) + 1)` points, where `P(m)` is the product of the first `m` prime numbers.

## Main results

* `TopComb.ConvexPosition.exists_isHortonSequence`, `TopComb.ConvexPosition.exists_isHortonOfDim`:
  **existence of Horton sets** with `n` points.
* `TopComb.ConvexPosition.exists_inGeneralPosition_forall_not_isHole`: **the theorem of Valtr**,
  large sets in general position without large holes.

## References

* P. Valtr, *Sets in `ℝ^d` with no large empty convex subsets*, Discrete Math. 108 (1992), 115–124.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

public section

noncomputable section

open Finset Filter Module
open scoped RealInnerProductSpace Topology

namespace TopComb.ConvexPosition

open TopComb.BorsukUlam TopComb.Transversal

variable {d : ℕ} {x : ℕ → Pt (d + 1)} {n : ℕ}

/-! ### Points with heights -/

/-- The point of `ℝ^(d+2)` with the projection `z` and the last coordinate `t`. -/
private def withHeight (z : Pt (d + 1)) (t : ℝ) : Pt (d + 2) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) z t)

private theorem withHeight_last (z : Pt (d + 1)) (t : ℝ) : withHeight z t (Fin.last _) = t := by
  simp [withHeight]

private theorem withHeight_castSucc (z : Pt (d + 1)) (t : ℝ) (i : Fin (d + 1)) :
    withHeight z t i.castSucc = z i := by
  simp [withHeight]

private theorem dropLast_withHeight (z : Pt (d + 1)) (t : ℝ) :
    dropLast (d + 1) (withHeight z t) = z := by
  ext i
  exact withHeight_castSucc z t i

private theorem withHeight_injOn (hx : Set.InjOn x (range n)) (h : ℕ → ℝ) :
    Set.InjOn (fun i => withHeight (x i) (h i)) (range n) := fun i hi j hj hij => by
  refine hx hi hj ?_
  have h1 := congrArg (dropLast (d + 1)) hij
  simpa only [dropLast_withHeight] using h1

/-- The points of a Horton sequence are in general position and have distinct coordinates. -/
private theorem IsHortonSequence.injOn_coord (h : IsHortonSequence d x n) (i : Fin (d + 1)) :
    Set.InjOn (fun k => x k i) (range n) := by
  classical
  intro k hk l hl hkl
  refine h.increasesUpTo.injOn hk hl ?_
  rcases d with _ | d
  · ext j
    rw [Fin.fin_one_eq_zero j, ← Fin.fin_one_eq_zero i]
    exact hkl
  · exact h.2.1.2 i (mem_coe.2 (mem_image_of_mem x hk)) (mem_coe.2 (mem_image_of_mem x hl)) hkl

/-- Affine dependences of at most `d + 2` points of a Horton sequence in `ℝ^(d+1)` are trivial. -/
private theorem eq_zero_of_dependence (hx : IsHortonSequence d x n) {T : Finset ℕ}
    (hT : T ⊆ range n) (hTd : #T ≤ d + 2) {w : ℕ → ℝ} (h0 : ∑ t ∈ T, w t = 0)
    (h1 : ∑ t ∈ T, w t • x t = 0) : ∀ t ∈ T, w t = 0 := by
  classical
  have hinj : Set.InjOn x T := hx.increasesUpTo.injOn.mono (coe_subset.2 hT)
  have h2 := affineIndependent_coe_iff.1 (hx.inGeneralPosition (T.image x) (image_subset_image hT)
    (card_image_le.trans hTd)) (fun z => w (Function.invFunOn x T z))
  have h3 : ∀ t ∈ T, Function.invFunOn x T (x t) = t := fun t ht => hinj.leftInvOn_invFunOn ht
  rw [sum_image hinj, sum_image hinj, sum_congr rfl fun t ht => congrArg w (h3 t ht), h0,
    sum_congr rfl fun t ht => congrArg (fun s => w s • x t) (h3 t ht), h1] at h2
  intro t ht
  have h4 := h2 rfl rfl (x t) (mem_image_of_mem x ht)
  rwa [h3 t ht] at h4

/-- The coefficients of the points as affine combinations of `d + 2` points. -/
private def IsCoefficient (x : ℕ → Pt (d + 1)) (n : ℕ) (c : Finset ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ T ⊆ range n, #T = d + 2 → ∀ i, ∑ t ∈ T, c T i t = 1 ∧ ∑ t ∈ T, c T i t • x t = x i

private theorem exists_isCoefficient (hx : IsHortonSequence d x n) :
    ∃ c, IsCoefficient x n c := by
  classical
  have h : ∀ (T : Finset ℕ) (i : ℕ), ∃ w : ℕ → ℝ, T ⊆ range n → #T = d + 2 →
      ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • x t = x i := fun T i => by
    by_cases hT : T ⊆ range n ∧ #T = d + 2
    · let F : (T → ℝ) →ₗ[ℝ] ℝ × Pt (d + 1) :=
        { toFun := fun w => (∑ s, w s, ∑ s, w s • x s)
          map_add' := fun v w => by simp [add_smul, sum_add_distrib]
          map_smul' := fun r w => by simp [mul_smul, mul_sum, smul_sum] }
      have hext : ∀ v : T → ℝ, ∃ w : ℕ → ℝ, (∀ s : T, w s = v s) ∧ ∑ t ∈ T, w t = ∑ s, v s ∧
          ∑ t ∈ T, w t • x t = ∑ s, v s • x s := fun v => by
        let w : ℕ → ℝ := fun s => if h : s ∈ T then v ⟨s, h⟩ else 0
        have hwv : ∀ s : T, w s = v s := fun s => by simp [w]
        refine ⟨w, hwv, ?_, ?_⟩
        · rw [← sum_coe_sort T]
          simp only [hwv]
        · rw [← sum_coe_sort T fun s => w s • x s]
          simp only [hwv]
      have hF : Function.Injective F := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        obtain ⟨w, hw, hw0, hw1⟩ := hext v
        have h1 := eq_zero_of_dependence hx hT.1 hT.2.le (hw0.trans (congrArg Prod.fst hv))
          (hw1.trans (congrArg Prod.snd hv))
        exact funext fun s => (hw s).symm.trans (h1 s s.2)
      have hrank : finrank ℝ (T → ℝ) = finrank ℝ (ℝ × Pt (d + 1)) := by
        simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_self,
          finrank_fintype_fun_eq_card, Fintype.card_coe]
        omega
      obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hF
        ((1 : ℝ), x i)
      obtain ⟨w, -, hw0, hw1⟩ := hext v
      exact ⟨w, fun _ _ => ⟨hw0.trans (congrArg Prod.fst hv), hw1.trans (congrArg Prod.snd hv)⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hT⟩
  choose c hc using h
  exact ⟨c, fun T hT hTd i => hc T i hT hTd⟩

/-- The position of a point relative to the hyperplane through `d + 2` points. -/
private theorem inner_sub_eq {c : Finset ℕ → ℕ → ℕ → ℝ} (hc : IsCoefficient x n c) (h : ℕ → ℝ)
    {T : Finset ℕ} (hT : T ⊆ range n) (hTd : #T = d + 2) {u : Pt (d + 2)} {e : ℝ}
    (hu : ∀ t ∈ T, ⟪u, withHeight (x t) (h t)⟫ = e) (i : ℕ) :
    ⟪u, withHeight (x i) (h i)⟫ - e = u (Fin.last _) * (h i - ∑ t ∈ T, c T i t * h t) := by
  obtain ⟨h0, h1⟩ := hc T hT hTd i
  have h2 : ∑ t ∈ T, c T i t * ⟪u, withHeight (x t) (h t)⟫ = e := by
    rw [sum_congr rfl fun t ht => by rw [hu t ht], ← sum_mul, h0, one_mul]
  have h3 : ∀ z t, ⟪u, withHeight z t⟫ = ⟪dropLast (d + 1) u, z⟫ + u (Fin.last _) * t :=
    fun z t => by rw [inner_eq_inner_dropLast_add, dropLast_withHeight, withHeight_last]
  simp only [h3, mul_add, sum_add_distrib] at h2
  have h4 : ∑ t ∈ T, c T i t * ⟪dropLast (d + 1) u, x t⟫ = ⟪dropLast (d + 1) u, x i⟫ := by
    rw [← h1, inner_sum]
    simp only [real_inner_smul_right]
  have h5 : ∑ t ∈ T, c T i t * (u (Fin.last _) * h t) =
      u (Fin.last _) * ∑ t ∈ T, c T i t * h t := by
    rw [mul_sum]
    exact sum_congr rfl fun t _ => mul_left_comm _ _ _
  rw [h4, h5] at h2
  rw [h3]
  linear_combination h2

/-- The hyperplane through `d + 2` points. -/
private theorem exists_hyperplane (hx : IsHortonSequence d x n) (h : ℕ → ℝ) {T : Finset ℕ}
    (hT : T ⊆ range n) (hTd : #T = d + 2) : ∃ (u : Pt (d + 2)) (e : ℝ), u (Fin.last _) = 1 ∧
      ∀ t ∈ T, ⟪u, withHeight (x t) (h t)⟫ = e := by
  classical
  have hinj : Set.InjOn x T := hx.increasesUpTo.injOn.mono (coe_subset.2 hT)
  obtain ⟨w, e, hwe⟩ := exists_inner_add_eq (hx.inGeneralPosition (T.image x)
    (image_subset_image hT) (card_image_le.trans hTd.le)) fun z => h (Function.invFunOn x T z)
  refine ⟨withHeight (-w) 1, e, withHeight_last _ _, fun t ht => ?_⟩
  have h1 := hwe _ (mem_image_of_mem x ht)
  rw [hinj.leftInvOn_invFunOn (mem_coe.2 ht)] at h1
  rw [inner_eq_inner_dropLast_add, dropLast_withHeight, dropLast_withHeight, withHeight_last,
    withHeight_last, inner_neg_left]
  linarith

open scoped Classical in
/-- The relation "high above" in terms of the heights. -/
private theorem liesHighAbove_iff (hx : IsHortonSequence d x n) {c : Finset ℕ → ℕ → ℕ → ℝ}
    (hc : IsCoefficient x n c) (h : ℕ → ℝ) {A B : Finset ℕ} (hA : A ⊆ range n) (hB : B ⊆ range n) :
    LiesHighAbove (A.image fun i => withHeight (x i) (h i))
      (B.image fun i => withHeight (x i) (h i)) ↔
      (∀ T ⊆ A, #T = d + 2 → ∀ i ∈ B, h i < ∑ t ∈ T, c T i t * h t) ∧
        ∀ T ⊆ B, #T = d + 2 → ∀ i ∈ A, ∑ t ∈ T, c T i t * h t < h i := by
  have hinj := withHeight_injOn hx.increasesUpTo.injOn h
  have key : ∀ {L : Finset ℕ}, L ⊆ range n → ∀ T ⊆ L.image fun i => withHeight (x i) (h i),
      #T = d + 1 + 1 → ∃ S ⊆ L, #S = d + 2 ∧ S.image (fun i => withHeight (x i) (h i)) = T :=
    fun {L} hL T hT hTd => by
      obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 hT
      exact ⟨S, hS, by rwa [card_image_of_injOn (hinj.mono (hS.trans (coe_subset.2 hL)))] at hTd,
        rfl⟩
  constructor
  · intro hAB
    refine ⟨fun T hT hTd i hi => ?_, fun T hT hTd i hi => ?_⟩
    · obtain ⟨u, e, hu, hue⟩ := exists_hyperplane hx h (hT.trans hA) hTd
      have h1 := hAB.above (T.image _) (image_subset_image hT)
        ((card_image_of_injOn (hinj.mono (coe_subset.2 (hT.trans hA)))).trans hTd) u e
        (by rw [hu]; exact one_pos) (forall_mem_image.2 hue) _ (mem_image_of_mem _ hi)
      have h2 := inner_sub_eq hc h (hT.trans hA) hTd hue i
      rw [hu, one_mul] at h2
      linarith
    · obtain ⟨u, e, hu, hue⟩ := exists_hyperplane hx h (hT.trans hB) hTd
      have h1 := hAB.below (T.image _) (image_subset_image hT)
        ((card_image_of_injOn (hinj.mono (coe_subset.2 (hT.trans hB)))).trans hTd) u e
        (by rw [hu]; exact one_pos) (forall_mem_image.2 hue) _ (mem_image_of_mem _ hi)
      have h2 := inner_sub_eq hc h (hT.trans hB) hTd hue i
      rw [hu, one_mul] at h2
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun T hT hTd u e hu hue => forall_mem_image.2 fun i hi => ?_,
      fun T hT hTd u e hu hue => forall_mem_image.2 fun i hi => ?_⟩
    · obtain ⟨S, hS, hSd, rfl⟩ := key hA T hT hTd
      have h3 := inner_sub_eq hc h (hS.trans hA) hSd (forall_mem_image.1 hue) i
      have h4 := mul_pos hu (sub_pos.2 (h1 S hS hSd i hi))
      linarith
    · obtain ⟨S, hS, hSd, rfl⟩ := key hB T hT hTd
      have h3 := inner_sub_eq hc h (hS.trans hB) hSd (forall_mem_image.1 hue) i
      have h4 := mul_pos hu (sub_pos.2 (h2 S hS hSd i hi))
      linarith

/-! ### Heights for the condition on residue classes -/

/-- The relation "high above" is invariant under translations. -/
private theorem LiesHighAbove.image_add [DecidableEq (Pt (d + 1))] {A B : Finset (Pt (d + 1))}
    (h : LiesHighAbove A B) (v : Pt (d + 1)) :
    LiesHighAbove (A.image (· + v)) (B.image (· + v)) := by
  have hinj : Function.Injective (· + v) := add_left_injective v
  refine ⟨fun T hT hTd u c hu huc => forall_mem_image.2 fun b hb => ?_,
    fun T hT hTd u c hu huc => forall_mem_image.2 fun a ha => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 hT
    have h1 := h.above S (coe_subset.1 hS) (by rwa [card_image_of_injective _ hinj] at hTd) u
      (c - ⟪u, v⟫) hu (fun t ht => by
        have h2 := huc _ (mem_image_of_mem _ ht)
        rw [inner_add_right] at h2
        linarith) b hb
    rw [inner_add_right]
    linarith
  · obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 hT
    have h1 := h.below S (coe_subset.1 hS) (by rwa [card_image_of_injective _ hinj] at hTd) u
      (c - ⟪u, v⟫) hu (fun t ht => by
        have h2 := huc _ (mem_image_of_mem _ ht)
        rw [inner_add_right] at h2
        linarith) a ha
    rw [inner_add_right]
    linarith

private theorem HasHortonPartitions.add_const {p : ℕ} {y : ℕ → Pt (d + 1)}
    (h : HasHortonPartitions p y n) (v : Pt (d + 1)) :
    HasHortonPartitions p (fun i => y i + v) n := by
  classical
  intro m I hI hI'
  obtain ⟨J, K, hJK, hJ, hK, hsep, hab⟩ := h m I hI hI'
  refine ⟨J, K, hJK, hJ, hK, hsep, ?_⟩
  have h1 := hab.image_add v
  rwa [image_image, image_image] at h1

/-- **Heights with the condition on residue classes.** -/
private theorem exists_heights {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ x : ℕ → Pt (d + 1), IsHortonSequence d x n →
      ∃ h : ℕ → ℝ, HasHortonPartitions p (fun i => withHeight (x i) (h i)) n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    rcases le_or_gt n 1 with hn | hn
    · exact ⟨0, hasHortonPartitions_of_le_one p _ hn⟩
    -- heights for the residue classes
    have hlt : ∀ r < p, progressionLength n p r < n := fun r hr => by
      by_contra! h1
      have h2 := (lt_progressionLength_iff (n := n) (k := n - 1) hr).1 (by omega)
      have h3 := Nat.mul_le_mul_right (n - 1) hp.two_le
      omega
    have hcl : ∀ r, ∃ h : ℕ → ℝ, r < p → HasHortonPartitions p
        (fun k => withHeight (x (r + p * k)) (h k)) (progressionLength n p r) := fun r => by
      by_cases hr : r < p
      · obtain ⟨h, hh⟩ := ih _ (hlt r hr) _ (hx.progression hp hr)
        exact ⟨h, fun _ => hh⟩
      · exact ⟨0, fun h => absurd h hr⟩
    choose g hg using hcl
    obtain ⟨c, hc⟩ := exists_isCoefficient hx
    -- bounds for the heights and the coefficients
    obtain ⟨H, hH0, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ ∀ i < n, |g (i % p) (i / p)| ≤ H :=
      ⟨∑ i ∈ range n, |g (i % p) (i / p)|, sum_nonneg fun _ _ => abs_nonneg _, fun i hi =>
        single_le_sum (f := fun i => |g (i % p) (i / p)|) (fun _ _ => abs_nonneg _)
          (mem_range.2 hi)⟩
    obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ ∀ T ⊆ range n, ∀ i < n, ∑ t ∈ T, |c T i t| ≤ L := by
      have hnn : ∀ (T : Finset ℕ) (i : ℕ), 0 ≤ ∑ t ∈ T, |c T i t| := fun T i =>
        sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨1 + ∑ T ∈ (range n).powerset, ∑ i ∈ range n, ∑ t ∈ T, |c T i t|,
        le_add_of_nonneg_right (sum_nonneg fun T _ => sum_nonneg fun i _ => hnn T i),
        fun T hT i hi => ?_⟩
      have h1 := single_le_sum (f := fun i => ∑ t ∈ T, |c T i t|) (fun i _ => hnn T i)
        (mem_range.2 hi)
      have h2 := single_le_sum (f := fun T => ∑ i ∈ range n, ∑ t ∈ T, |c T i t|)
        (fun T _ => sum_nonneg fun i _ => hnn T i) (mem_powerset.2 hT)
      linarith
    set M : ℝ := L + H + L * H + 1 with hM
    have hM1 : 1 ≤ M := by nlinarith
    let h : ℕ → ℝ := fun i => g (i % p) (i / p) + M ^ (i % p)
    have hcomb : ∀ T ⊆ range n, ∀ i < n, ∀ (f : ℕ → ℝ) (R : ℝ), 0 ≤ R → (∀ t ∈ T, |f t| ≤ R) →
        |∑ t ∈ T, c T i t * f t| ≤ L * R := fun T hT i hi f R hR hf =>
      calc |∑ t ∈ T, c T i t * f t| ≤ ∑ t ∈ T, |c T i t| * R :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hf t ht) (abs_nonneg _))
        _ ≤ L * R := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (hL T hT i hi) hR
    refine ⟨h, hasHortonPartitions_of_progressions hp.pos (fun I ⟨i₀, hi₀, j₀, hj₀, hne⟩ => ?_)
      fun r hr => ?_⟩
    · -- the largest residue
      obtain ⟨a, ha, hmax⟩ := exists_max_image I (· % p) ⟨i₀, hi₀⟩
      set r := a % p with hr
      have hK : {i ∈ I | ¬ i % p = r}.Nonempty := by
        by_contra! h1
        have h2 : ∀ i ∈ I, i % p = r := fun i hi => by
          by_contra h3
          exact (notMem_empty i) (h1 ▸ mem_filter.2 ⟨hi, h3⟩)
        exact hne ((h2 i₀ hi₀).trans (h2 j₀ hj₀).symm)
      refine ⟨{i ∈ I | i % p = r}, {i ∈ I | ¬ i % p = r}, filter_union_filter_not_eq _ _,
        ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩, hK, fun i hi j hj hij => (mem_filter.1 hj).2
          (hij.symm.trans (mem_filter.1 hi).2), ?_⟩
      have hsub : ∀ J : Finset ℕ, congruentTo p n J ⊆ range n := fun J => filter_subset _ _
      rw [liesHighAbove_iff hx hc h (hsub _) (hsub _)]
      have hA : ∀ i ∈ congruentTo p n {i ∈ I | i % p = r}, i < n ∧ i % p = r := fun i hi => by
        obtain ⟨hin, j, hj, hij⟩ := mem_congruentTo.1 hi
        exact ⟨hin, hij.trans (mem_filter.1 hj).2⟩
      have hB : ∀ i ∈ congruentTo p n {i ∈ I | ¬ i % p = r}, i < n ∧ i % p < r := fun i hi => by
        obtain ⟨hin, j, hj, hij⟩ := mem_congruentTo.1 hi
        obtain ⟨hjI, hjr⟩ := mem_filter.1 hj
        exact ⟨hin, (show i % p = j % p from hij) ▸ lt_of_le_of_ne (hmax j hjI) hjr⟩
      obtain ⟨b, hb⟩ := hK
      have hr0 : 0 < r := by
        obtain ⟨hbI, hbr⟩ := mem_filter.1 hb
        exact (Nat.zero_le _).trans_lt (lt_of_le_of_ne (hmax b hbI) hbr)
      set q := M ^ (r - 1) with hq
      have hq1 : 1 ≤ q := one_le_pow₀ hM1
      have hqr : M ^ r = M * q := by rw [hq, ← pow_succ', Nat.sub_add_cancel hr0]
      have hBq : ∀ i ∈ congruentTo p n {i ∈ I | ¬ i % p = r}, |h i| ≤ H + q := fun i hi => by
        obtain ⟨hin, hir⟩ := hB i hi
        have h1 : M ^ (i % p) ≤ q := pow_le_pow_right₀ hM1 (by omega)
        have h2 : 0 ≤ M ^ (i % p) := by positivity
        calc |h i| ≤ |g (i % p) (i / p)| + |M ^ (i % p)| := abs_add_le _ _
          _ ≤ H + q := by rw [abs_of_nonneg h2]; exact add_le_add (hH i hin) h1
      have hslack : L * (H + q) + H < M * q := by
        rw [hM]
        nlinarith [mul_nonneg (zero_le_one.trans hL1) hH0, mul_nonneg hH0 (sub_nonneg.2 hq1)]
      have hslack' : H + q + L * H < M * q := by
        nlinarith
      refine ⟨fun T hT hTd i hi => ?_, fun T hT hTd i hi => ?_⟩
      · have hTn : T ⊆ range n := hT.trans (filter_subset _ _)
        have hin := (hB i hi).1
        have h1 : ∑ t ∈ T, c T i t * h t = M ^ r + ∑ t ∈ T, c T i t * g (t % p) (t / p) := by
          have h2 : ∀ t ∈ T, c T i t * h t = c T i t * M ^ r + c T i t * g (t % p) (t / p) :=
            fun t ht => by
              simp only [h]
              rw [(hA t (hT ht)).2]
              ring
          rw [sum_congr rfl h2, sum_add_distrib, ← sum_mul, (hc T hTn hTd i).1, one_mul]
        have h2 := (abs_le.1 (hcomb T hTn i hin (fun t => g (t % p) (t / p)) H hH0
          fun t ht => hH t (hA t (hT ht)).1)).1
        have h3 := (abs_le.1 (hBq i hi)).2
        rw [h1, hqr]
        linarith
      · have hTn : T ⊆ range n := hT.trans (filter_subset _ _)
        obtain ⟨hin, hir⟩ := hA i hi
        have h2 := (abs_le.1 (hcomb T hTn i hin h (H + q)
          (by linarith) fun t ht => hBq t (hT ht))).2
        have h3 := (abs_le.1 (hH i hin)).1
        have h4 : h i = g (i % p) (i / p) + M * q := by
          simp only [h]
          rw [hir, hqr]
        rw [h4]
        linarith
    · -- a residue class
      have h1 : (fun k => withHeight (x (r + p * k)) (h (r + p * k))) = fun k =>
          withHeight (x (r + p * k)) (g r k) + withHeight 0 (M ^ r) := by
        funext k
        have h2 : h (r + p * k) = g r k + M ^ r := by
          simp only [h]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hp.pos,
            Nat.div_eq_of_lt hr, zero_add]
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [PiLp.add_apply, withHeight_last, withHeight_last, withHeight_last, h2]
        · rw [PiLp.add_apply, withHeight_castSucc, withHeight_castSucc, withHeight_castSucc]
          simp
      rw [h1]
      exact (hg r hr).add_const _

/-! ### Small changes of the heights -/

/-- The condition on residue classes remains true after small changes of the heights. -/
private theorem eventually_hasHortonPartitions (hx : IsHortonSequence d x n) {p : ℕ} {h₀ : ℕ → ℝ}
    (h : HasHortonPartitions p (fun i => withHeight (x i) (h₀ i)) n) :
    ∀ᶠ h in 𝓝 h₀, HasHortonPartitions p (fun i => withHeight (x i) (h i)) n := by
  classical
  obtain ⟨c, hc⟩ := exists_isCoefficient hx
  have h1 : ∀ᶠ h in 𝓝 h₀, ∀ A ∈ (range n).powerset, ∀ B ∈ (range n).powerset,
      LiesHighAbove (A.image fun i => withHeight (x i) (h₀ i))
        (B.image fun i => withHeight (x i) (h₀ i)) →
      LiesHighAbove (A.image fun i => withHeight (x i) (h i))
        (B.image fun i => withHeight (x i) (h i)) := by
    refine (eventually_all_finset _).2 fun A hA => (eventually_all_finset _).2 fun B hB => ?_
    rw [mem_powerset] at hA hB
    by_cases hAB : LiesHighAbove (A.image fun i => withHeight (x i) (h₀ i))
      (B.image fun i => withHeight (x i) (h₀ i))
    · rw [liesHighAbove_iff hx hc h₀ hA hB] at hAB
      have hcont : ∀ (T : Finset ℕ) (i : ℕ), ContinuousAt
          (fun h : ℕ → ℝ => ∑ t ∈ T, c T i t * h t) h₀ := fun T i =>
        (continuous_finsetSum T fun t _ => continuous_const.mul (continuous_apply t)).continuousAt
      have hcont' : ∀ i : ℕ, ContinuousAt (fun h : ℕ → ℝ => h i) h₀ := fun i =>
        (continuous_apply i).continuousAt
      have h2 : ∀ᶠ h in 𝓝 h₀, ∀ T ∈ A.powerset, ∀ i ∈ B, #T = d + 2 →
          h i < ∑ t ∈ T, c T i t * h t := by
        refine (eventually_all_finset _).2 fun T hT => (eventually_all_finset _).2 fun i hi => ?_
        by_cases hTd : #T = d + 2
        · filter_upwards [(hcont' i).eventually_lt (hcont T i)
            (hAB.1 T (mem_powerset.1 hT) hTd i hi)] with h hh _ using hh
        · exact Eventually.of_forall fun _ h => absurd h hTd
      have h3 : ∀ᶠ h in 𝓝 h₀, ∀ T ∈ B.powerset, ∀ i ∈ A, #T = d + 2 →
          ∑ t ∈ T, c T i t * h t < h i := by
        refine (eventually_all_finset _).2 fun T hT => (eventually_all_finset _).2 fun i hi => ?_
        by_cases hTd : #T = d + 2
        · filter_upwards [(hcont T i).eventually_lt (hcont' i)
            (hAB.2 T (mem_powerset.1 hT) hTd i hi)] with h hh _ using hh
        · exact Eventually.of_forall fun _ h => absurd h hTd
      filter_upwards [h2, h3] with h h2 h3 _
      rw [liesHighAbove_iff hx hc h hA hB]
      exact ⟨fun T hT hTd i hi => h2 T (mem_powerset.2 hT) i hi hTd,
        fun T hT hTd i hi => h3 T (mem_powerset.2 hT) i hi hTd⟩
    · exact Eventually.of_forall fun _ h => absurd h hAB
  filter_upwards [h1] with h' h1 m I hI hI'
  obtain ⟨J, K, hJK, hJ, hK, hsep, hab⟩ := h m I hI hI'
  exact ⟨J, K, hJK, hJ, hK, hsep, h1 _ (mem_powerset.2 (filter_subset _ _)) _
    (mem_powerset.2 (filter_subset _ _)) hab⟩

/-- For almost all heights no height is a given linear combination of the other heights. -/
private theorem dense_heights (c : Finset ℕ → ℕ → ℕ → ℝ) :
    Dense {h : ℕ → ℝ | ∀ (T : Finset ℕ) (i : ℕ), i ∉ T → h i ≠ ∑ t ∈ T, c T i t * h t} := by
  classical
  have h1 : Dense (⋂ a : Finset ℕ × ℕ, {h : ℕ → ℝ | a.2 ∉ a.1 →
      h a.2 ≠ ∑ t ∈ a.1, c a.1 a.2 t * h t}) := by
    refine dense_iInter_of_isOpen (fun a => ?_) fun ⟨T, i⟩ => ?_
    · by_cases ha : a.2 ∈ a.1
      · simp [ha]
      · simp only [ha, not_false_eq_true, forall_const]
        exact isOpen_ne_fun (by fun_prop) (by fun_prop)
    · by_cases hi : i ∈ T
      · simp [hi]
      · let F : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
          LinearMap.proj i - ∑ t ∈ T, c T i t • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) t
        have hF : ∀ h, F h = h i - ∑ t ∈ T, c T i t * h t := fun h => by simp [F]
        have h2 : {h : ℕ → ℝ | i ∉ T → h i ≠ ∑ t ∈ T, c T i t * h t} =
            ((LinearMap.ker F : Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ))ᶜ := by
          ext h
          simp only [hi, not_false_eq_true, forall_const, Set.mem_ofPred_eq, Set.mem_compl_iff,
            SetLike.mem_coe, LinearMap.mem_ker, hF, sub_eq_zero, ne_eq]
        rw [h2, ← interior_eq_empty_iff_dense_compl]
        by_contra h3
        have h4 := Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.2 h3)
        have h5 : F (Pi.single i 1) = 0 := LinearMap.mem_ker.1 (h4 ▸ Submodule.mem_top)
        rw [hF, Pi.single_eq_same, sum_eq_zero fun t ht => by
          rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem ht hi), mul_zero], sub_zero] at h5
        exact one_ne_zero h5
  refine h1.mono fun h hh T i => ?_
  exact Set.mem_iInter.1 hh (T, i)

/-- **Heights with all conditions.** -/
private theorem exists_heights_succ (hx : IsHortonSequence d x n) :
    ∃ h : ℕ → ℝ, IsHortonSequence (d + 1) (fun i => withHeight (x i) (h i)) n := by
  classical
  obtain ⟨h₀, hh₀⟩ := exists_heights (Nat.prime_nth_prime d) n x hx
  obtain ⟨c, hc⟩ := exists_isCoefficient hx
  -- the coefficients; for one-point sets the condition says that the heights are distinct
  let c' : Finset ℕ → ℕ → ℕ → ℝ := fun T i t => if #T = 1 then 1 else c T i t
  obtain ⟨h, hgen, hh⟩ := (dense_heights c').inter_nhds_nonempty
    (eventually_hasHortonPartitions hx hh₀)
  have hh' : HasHortonPartitions (Nat.nth Nat.Prime d) (fun i => withHeight (x i) (h i)) n := hh
  have hne : ∀ T : Finset ℕ, #T = d + 2 → ∀ i ∉ T, h i ≠ ∑ t ∈ T, c T i t * h t :=
    fun T hT i hi => by
      have h1 := hgen T i hi
      have h2 : #T ≠ 1 := by omega
      simpa only [c', h2, ite_false] using h1
  have hinj := withHeight_injOn hx.increasesUpTo.injOn h
  refine ⟨h, by simpa only [dropLast_withHeight] using hx, ⟨fun S hS hSd => ?_, fun i => ?_⟩, hh'⟩
  · obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 hS
    have hTn : T ⊆ range n := coe_subset.1 hT
    have hinjT := hinj.mono hT
    rw [card_image_of_injOn hinjT] at hSd
    refine affineIndependent_coe_iff.2 fun w h0 h1 => ?_
    rw [sum_image hinjT] at h0 h1
    rw [forall_mem_image]
    set W : ℕ → ℝ := fun t => w (withHeight (x t) (h t)) with hW
    have h2 : ∑ t ∈ T, W t • x t = 0 := by
      have := congrArg (dropLast (d + 1)) h1
      simpa only [map_sum, map_smul, dropLast_withHeight, map_zero] using this
    have h3 : ∑ t ∈ T, W t * h t = 0 := by
      have := congrArg (fun z : Pt (d + 2) => z (Fin.last _)) h1
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, withHeight_last, smul_eq_mul,
        PiLp.zero_apply] using this
    rcases Nat.lt_or_ge (d + 2) #T with hTd | hTd
    · by_contra! hW0
      obtain ⟨i, hi, hWi⟩ := hW0
      have hT₀n : T.erase i ⊆ range n := (erase_subset _ _).trans hTn
      have hT₀ : #(T.erase i) = d + 2 := by
        rw [card_erase_of_mem hi]
        omega
      obtain ⟨hc0, hc1⟩ := hc _ hT₀n hT₀ i
      rw [← add_sum_erase _ _ hi] at h0 h2 h3
      have h4 := eq_zero_of_dependence hx hT₀n hT₀.le (w := fun t => W t + W i * c (T.erase i) i t)
        (by
          rw [sum_add_distrib, ← mul_sum, hc0]
          linear_combination h0)
        (by
          simp only [add_smul, mul_smul]
          rw [sum_add_distrib, ← smul_sum, hc1]
          exact (add_comm _ _).trans h2)
      have h5 : ∑ t ∈ T.erase i, W t * h t =
          -(W i * ∑ t ∈ T.erase i, c (T.erase i) i t * h t) := by
        rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun t ht => by linear_combination h t * h4 t ht
      rw [h5] at h3
      refine hne _ hT₀ i (notMem_erase _ _) (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hWi))
      linear_combination h3
    · exact eq_zero_of_dependence hx hTn hTd h0 h2
  · intro y hy z hz hyz
    obtain ⟨k, hk, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨l, hl, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    suffices k = l by rw [this]
    revert hyz
    refine Fin.lastCases (fun hyz => ?_) (fun i hyz => ?_) i
    · by_contra hkl
      simp only [withHeight_last] at hyz
      have h1 := hgen {l} k (by simpa using hkl)
      simp only [c', card_singleton, ite_true, sum_singleton, one_mul] at h1
      exact h1 hyz
    · simp only [withHeight_castSucc] at hyz
      exact hx.injOn_coord i hk hl hyz

/-! ### Horton sets -/

/-- **Existence of Horton sets**: for every `d` and `n` there are `n` points in `ℝ^(d+1)`, numbered
from left to right, that satisfy the conditions of Horton sets. -/
theorem exists_isHortonSequence (d n : ℕ) : ∃ y : ℕ → Pt (d + 1), IsHortonSequence d y n := by
  induction d with
  | zero =>
    refine ⟨fun i => EuclideanSpace.single 0 (i : ℝ), fun i j hij _ => ?_⟩
    simpa using hij
  | succ d ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨h, hh⟩ := exists_heights_succ hx
    exact ⟨_, hh⟩

/-- **Existence of Horton sets in higher dimensions** (P. Valtr): for every `n` there is a Horton
set with `n` points in `ℝ^(d+1)`. J. Matoušek, *Lectures on Discrete Geometry*, Section 3.2. -/
theorem exists_isHortonOfDim (d n : ℕ) : ∃ H : Finset (Pt (d + 1)), #H = n ∧
    InGeneralPosition H ∧ IsHortonOfDim d H := by
  classical
  obtain ⟨y, hy⟩ := exists_isHortonSequence d n
  refine ⟨(range n).image y, ?_, hy.inGeneralPosition,
    (isHortonOfDim_iff_isHortonSequence hy.increasesUpTo).2 hy⟩
  rw [card_image_of_injOn hy.increasesUpTo.injOn, card_range]

/-- **The theorem of Valtr on large holes** (P. Valtr, *Sets in `ℝ^d` with no large empty convex
subsets*, 1992). Let `P(d)` be the product of the first `d` prime numbers. For every `n` there are
`n` points in general position in `ℝ^(d+1)` without holes with more than `2^d (P(d) + 1)` points.
J. Matoušek, *Lectures on Discrete Geometry*, Section 3.2. -/
theorem exists_inGeneralPosition_forall_not_isHole (d n : ℕ) : ∃ X : Finset (Pt (d + 1)),
    #X = n ∧ InGeneralPosition X ∧ ∀ Y : Finset (Pt (d + 1)),
      2 ^ d * (primeProduct d + 1) < #Y → ¬ IsHole (X : Set (Pt (d + 1))) Y := by
  obtain ⟨H, hn, hgp, hH⟩ := exists_isHortonOfDim d n
  exact ⟨H, hn, hgp, fun _ hY => hH.not_isHole hY⟩

end TopComb.ConvexPosition

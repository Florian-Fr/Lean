module

public import TopComb.Convex.LexMinimum
public import TopComb.Piercing.PQ

/-!
# The theorem of Hadwiger and Debrunner on the (p, q)-problem

A family of sets has the `(p, q)`-property if among any `p` members some `q` members have a common
point.

* `TopComb.Piercing.exists_piercing_card_le_of_mul_lt`: **the theorem of Hadwiger and Debrunner**:
  let `p ≥ q ≥ d + 1` and `p (d - 1) < (q - 1) d`. If a finite family of at least `p` nonempty
  convex sets in a real vector space of dimension `d` has the `(p, q)`-property, then some set of at
  most `p - q + 1` points meets all its members.
* `TopComb.Piercing.exists_hasPQProperty_not_piercing`: for all `n ≥ p ≥ q ≥ 1` there are `n`
  convex sets in every real vector space of positive dimension with the `(p, q)`-property that do
  not meet a common set of `p - q` points. So the number `p - q + 1` is best possible.

A family with fewer than `p` members has the `(p, q)`-property for trivial reasons, and `p - 1`
pairwise disjoint sets need `p - 1` points; hence the condition on the number of members.

For the proof the sets may be assumed to be compact. Among the intersections of `d` members that are
not empty choose the one whose lexicographic minimum `x` is the largest. Since the lexicographic
minimum of an intersection is determined by `d` of the sets, a member that does not contain `x` has
no common point with these `d` members. It follows that the members that do not contain `x` have the
`(p - d, q - d + 1)`-property, and the assertion follows by induction. The case `p = q` is Helly's
theorem.

## References

* H. Hadwiger, H. Debrunner, *Über eine Variante zum Hellyschen Satz*, Arch. Math. 8 (1957),
  309–313.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 10.5.
-/

public section

open Finset Module

namespace TopComb.Piercing

/-! ### Compact sets -/

section Compact

variable {ι : Type*} {d : ℕ} {F : ι → Set (Fin d → ℝ)}

/-- Among the intersections of `d` members there is one whose lexicographic minimum `x` has the
following property: every member that meets this intersection contains `x`. -/
private theorem exists_lexMin_forall (hd : 1 ≤ d) (hF : ∀ i, Convex ℝ (F i))
    (hc : ∀ i, IsCompact (F i)) {S : Finset ι}
    (hS : ∃ s ⊆ S, #s = d ∧ (⋂ i ∈ s, F i).Nonempty) :
    ∃ s ⊆ S, #s = d ∧ ∃ x, (∀ i ∈ s, x ∈ F i) ∧
      ∀ i ∈ S, (∃ y, y ∈ F i ∧ ∀ j ∈ s, y ∈ F j) → x ∈ F i := by
  classical
  have hcomp : ∀ s : Finset ι, s.Nonempty → IsCompact (⋂ i ∈ s, F i) := fun s ⟨i, hi⟩ =>
    (hc i).of_isClosed_subset (isClosed_biInter fun j _ => (hc j).isClosed)
      (Set.biInter_subset_of_mem hi)
  have hex : ∀ s : Finset ι, ∃ v, s.Nonempty → (⋂ i ∈ s, F i).Nonempty →
      IsLexMin (⋂ i ∈ s, F i) v := fun s => by
    by_cases h : s.Nonempty ∧ (⋂ i ∈ s, F i).Nonempty
    · obtain ⟨v, hv⟩ := exists_isLexMin (hcomp s h.1) h.2
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose v hv using hex
  obtain ⟨s₁, hs₁S, hs₁d, hs₁⟩ := hS
  obtain ⟨s, hs, hmax⟩ := ({s ∈ S.powersetCard d | (⋂ i ∈ s, F i).Nonempty} :
    Finset (Finset ι)).exists_max_image (fun s => toLex (v s))
      ⟨s₁, mem_filter.2 ⟨mem_powersetCard.2 ⟨hs₁S, hs₁d⟩, hs₁⟩⟩
  obtain ⟨hs, hsne⟩ := mem_filter.1 hs
  obtain ⟨hsS, hsd⟩ := mem_powersetCard.1 hs
  have hmin := hv s (card_pos.1 (by omega)) hsne
  have hxs : ∀ i ∈ s, v s ∈ F i := Set.mem_iInter₂.1 hmin.1
  refine ⟨s, hsS, hsd, v s, hxs, fun i hi ⟨y, hyi, hys⟩ => ?_⟩
  by_cases his : i ∈ s
  · exact hxs i his
  -- the lexicographic minimum of the intersection with the additional member
  have hne : (⋂ j ∈ insert i s, F j).Nonempty := ⟨y, Set.mem_iInter₂.2 fun j hj => by
    rcases mem_insert.1 hj with rfl | hj
    · exact hyi
    · exact hys j hj⟩
  have hw := hv _ (insert_nonempty i s) hne
  obtain ⟨J, hJ, hJd, hJw⟩ := hw.exists_subset_card_le fun j _ => hF j
  obtain ⟨J', hJJ', hJ', hJ'd⟩ := exists_subsuperset_card_eq hJ hJd
    (by rw [card_insert_of_notMem his]; omega)
  have hwJ' : v (insert i s) ∈ ⋂ j ∈ J', F j :=
    Set.biInter_subset_biInter_left (fun j hj => hJ' hj) hw.1
  have h1 : IsLexMin (⋂ j ∈ J', F j) (v (insert i s)) :=
    hJw.anti (Set.biInter_subset_biInter_left fun j hj => hJJ' hj) hwJ'
  have h2 : v J' = v (insert i s) := (hv J' (card_pos.1 (by omega)) ⟨_, hwJ'⟩).unique h1
  have h3 := hmax J' (mem_filter.2 ⟨mem_powersetCard.2
    ⟨hJ'.trans (insert_subset hi hsS), hJ'd⟩, _, hwJ'⟩)
  rw [h2] at h3
  have hwI := Set.mem_iInter₂.1 hw.1
  have h4 := hmin.2 _ (Set.mem_iInter₂.2 fun j hj => hwI j (mem_insert_of_mem hj))
  rw [toLex.injective (le_antisymm h4 h3)]
  exact hwI i (mem_insert_self i s)

private theorem exists_piercing_of_isCompact (hF : ∀ i, Convex ℝ (F i))
    (hc : ∀ i, IsCompact (F i)) (hne : ∀ i, (F i).Nonempty) {p q : ℕ} (hdq : d + 1 ≤ q)
    (hqp : q ≤ p) (hpq : p * (d - 1) < (q - 1) * d) {S : Finset ι} (hS : p ≤ #S)
    (h : ∀ s ⊆ S, #s = p → ∃ t ⊆ s, #t = q ∧ (⋂ i ∈ t, F i).Nonempty) :
    ∃ N : Finset (Fin d → ℝ), #N ≤ p - q + 1 ∧ ∀ i ∈ S, ∃ x ∈ N, x ∈ F i := by
  classical
  induction p using Nat.strong_induction_on generalizing q S with
  | _ p ih =>
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h => by simp [h] at hpq
  rcases hqp.eq_or_lt with rfl | hlt
  · -- Helly's theorem
    obtain ⟨x, hx⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := S) (fun i _ => hF i)
      fun I hI hIc => by
        rw [finrank_fin_fun] at hIc
        obtain ⟨s, hIs, hsS, hs⟩ := exists_subsuperset_card_eq hI (hIc.trans hdq) hS
        obtain ⟨t, hts, ht, hne⟩ := h s hsS hs
        rw [eq_of_subset_of_card_le hts (hs.trans ht.symm).le] at hne
        exact hne.mono (Set.biInter_subset_biInter_left fun i hi => hIs hi)
    exact ⟨{x}, by simp, fun i hi => ⟨x, mem_singleton_self x, Set.mem_iInter₂.1 hx i hi⟩⟩
  -- the point that belongs to all members that meet `d` suitable members
  obtain ⟨s₀, hs₀S, hs₀d, x, hxs, hx⟩ := exists_lexMin_forall hd hF hc (S := S) (by
    obtain ⟨s, hsS, hs⟩ := exists_subset_card_eq hS
    obtain ⟨t, hts, ht, hne⟩ := h s hsS hs
    obtain ⟨u, hut, hu⟩ := exists_subset_card_eq (show d ≤ #t by omega)
    exact ⟨u, hut.trans (hts.trans hsS), hu,
      hne.mono (Set.biInter_subset_biInter_left fun i hi => hut hi)⟩)
  let G : Finset ι := {i ∈ S | x ∉ F i}
  have hGS : G ⊆ S := filter_subset _ _
  have hGs₀ : Disjoint G s₀ := Finset.disjoint_left.2 fun i hi hi' =>
    (mem_filter.1 hi).2 (hxs i hi')
  -- intersecting members do not contain `s₀` together with an element of `G`
  have hG : ∀ t : Finset ι, (⋂ i ∈ t, F i).Nonempty → (∃ i ∈ t, i ∈ G) → #(t ∩ s₀) + 1 ≤ d := by
    rintro t ⟨y, hy⟩ ⟨i, hit, hiG⟩
    rw [Set.mem_iInter₂] at hy
    by_contra! hcon
    have h1 : t ∩ s₀ = s₀ := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact (mem_filter.1 hiG).2 (hx i (hGS hiG)
      ⟨y, hy i hit, fun j hj => hy j (inter_subset_left (h1.symm ▸ hj))⟩)
  have hxN : ∀ N : Finset (Fin d → ℝ), (∀ i ∈ G, ∃ x ∈ N, x ∈ F i) →
      ∀ i ∈ S, ∃ y ∈ insert x N, y ∈ F i := fun N hN i hi => by
    by_cases hxi : x ∈ F i
    · exact ⟨x, mem_insert_self x N, hxi⟩
    · obtain ⟨y, hy, hyi⟩ := hN i (mem_filter.2 ⟨hi, hxi⟩)
      exact ⟨y, mem_insert_of_mem hy, hyi⟩
  rcases le_or_gt (p - d) #G with hcard | hcard
  · -- induction
    have hqd : 2 * d ≤ q := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
      simp only [Nat.add_sub_cancel] at hpq
      have h1 : (q' + 1 + 1) * e ≤ p * e := Nat.mul_le_mul_right e (by omega)
      have h2 : (q' + 1 + 1) * e = q' * e + 2 * e := by ring
      have h3 : q' * (e + 1) = q' * e + q' := by ring
      omega
    have hpq' : (p - d) * (d - 1) < (q - d + 1 - 1) * d := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
      obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' (show e + 1 ≤ p by omega)
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (show e + 1 ≤ q by omega)
      simp only [Nat.add_sub_cancel] at hpq ⊢
      have h1 : (p' + (e + 1)) * e = p' * e + (e + 1) * e := by ring
      have h2 : (q' + (e + 1) - 1) * (e + 1) = q' * (e + 1) + (e + 1) * e := by
        rw [show q' + (e + 1) - 1 = q' + e by omega]
        ring
      omega
    obtain ⟨N, hN, hNG⟩ := ih (p - d) (by omega) (q := q - d + 1) (S := G) (by omega) (by omega)
      hpq' hcard fun s hsG hs => by
        have hdisj : Disjoint s s₀ := hGs₀.mono_left hsG
        obtain ⟨t, hts, ht, hne⟩ := h (s ∪ s₀) (union_subset (hsG.trans hGS) hs₀S)
          (by rw [card_union_of_disjoint hdisj, hs, hs₀d]; omega)
        have h1 : #(t ∩ s) + #(t ∩ s₀) = q := by
          rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, inter_eq_left.2 hts, ht]
        have h2 : #(t ∩ s₀) ≤ d := hs₀d ▸ card_le_card inter_subset_right
        obtain ⟨i, hi⟩ : (t ∩ s).Nonempty := card_pos.1 (by omega)
        have h3 := hG t hne ⟨i, inter_subset_left hi, hsG (inter_subset_right hi)⟩
        obtain ⟨u, hu, huc⟩ := exists_subset_card_eq (show q - d + 1 ≤ #(t ∩ s) by omega)
        exact ⟨u, hu.trans inter_subset_right, huc, hne.mono
          (Set.biInter_subset_biInter_left fun i hi => inter_subset_left (hu hi))⟩
    exact ⟨insert x N, (card_insert_le x N).trans (by omega), hxN N hNG⟩
  · -- few members do not contain `x`
    obtain ⟨R, hR, hRS, hRp⟩ := exists_subsuperset_card_eq (union_subset hGS hs₀S)
      (by rw [card_union_of_disjoint hGs₀, hs₀d]; omega) hS
    obtain ⟨t, htR, ht, z, hz⟩ := h R hRS hRp
    rw [Set.mem_iInter₂] at hz
    choose y hy using hne
    by_cases hGt : ∃ i ∈ t, i ∈ G
    · have h1 := hG t ⟨z, Set.mem_iInter₂.2 hz⟩ hGt
      have h2 : #(G \ t) + #(s₀ \ t) ≤ #(R \ t) := by
        rw [← card_union_of_disjoint (hGs₀.mono sdiff_subset sdiff_subset), ← union_sdiff_distrib]
        exact card_le_card (sdiff_subset_sdiff hR subset_rfl)
      have h3 : #(s₀ \ t) + #(t ∩ s₀) = d := by
        rw [inter_comm, card_sdiff_add_card_inter, hs₀d]
      rw [card_sdiff_of_subset htR, hRp, ht] at h2
      refine ⟨insert x (insert z ((G \ t).image y)), ?_, hxN _ fun i hi => ?_⟩
      · refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
          (Nat.add_le_add_right card_image_le 1)) 1 |>.trans (by omega))
      · by_cases hit : i ∈ t
        · exact ⟨z, mem_insert_self _ _, hz i hit⟩
        · exact ⟨y i, mem_insert_of_mem (mem_image_of_mem y (mem_sdiff.2 ⟨hi, hit⟩)), hy i⟩
    · push Not at hGt
      have h1 : #G ≤ #(R \ t) := card_le_card fun i hi =>
        mem_sdiff.2 ⟨hR (mem_union_left _ hi), fun hit => hGt i hit hi⟩
      rw [card_sdiff_of_subset htR, hRp, ht] at h1
      exact ⟨insert x (G.image y), (card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans h1) 1),
        hxN _ fun i hi => ⟨y i, mem_image_of_mem y hi, hy i⟩⟩

end Compact

/-! ### The theorem -/

/-- **The theorem of Hadwiger and Debrunner on the (p, q)-problem.** Let `p ≥ q ≥ d + 1` and
`p (d - 1) < (q - 1) d`, and let `U i` be a finite family of at least `p` nonempty convex sets in a
real vector space of dimension `d` such that among any `p` members some `q` members have a common
point. Then there is a set of at most `p - q + 1` points that meets all `U i`. -/
theorem exists_piercing_card_le_of_mul_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    (hne : ∀ i, (U i).Nonempty) {p q : ℕ} (hq : finrank ℝ E + 1 ≤ q) (hqp : q ≤ p)
    (hpq : p * (finrank ℝ E - 1) < (q - 1) * finrank ℝ E) (hp : p ≤ Fintype.card ι)
    (h : HasPQProperty p q U) :
    ∃ N : Finset E, #N ≤ p - q + 1 ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  classical
  let e : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    LinearEquiv.ofFinrankEq E _ (by rw [finrank_fin_fun])
  -- polytopes with the same intersecting subfamilies
  have hex : ∀ s : Finset ι, ∃ x, (⋂ i ∈ s, U i).Nonempty → ∀ i ∈ s, x ∈ U i := fun s => by
    by_cases hs : (⋂ i ∈ s, U i).Nonempty
    · obtain ⟨x, hx⟩ := hs
      exact ⟨x, fun _ => Set.mem_iInter₂.1 hx⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose x hx using hex
  let V : ι → Finset (Fin (finrank ℝ E) → ℝ) := fun i =>
    ({s | i ∈ s ∧ (⋂ j ∈ s, U j).Nonempty} : Finset (Finset ι)).image fun s => e (x s)
  have hV : ∀ s : Finset ι, (⋂ i ∈ s, U i).Nonempty → ∀ i ∈ s,
      e (x s) ∈ convexHull ℝ (V i : Set (Fin (finrank ℝ E) → ℝ)) := fun s hs i hi =>
    subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _
      (mem_filter.2 ⟨mem_univ s, hi, hs⟩)))
  have hVU : ∀ i, convexHull ℝ (V i : Set (Fin (finrank ℝ E) → ℝ)) ⊆ e '' U i := fun i => by
    refine convexHull_min ?_ ((hU i).linear_image e.toLinearMap)
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨-, hi, hs⟩ := mem_filter.1 hs
    exact ⟨x s, hx s hs i hi, rfl⟩
  obtain ⟨N, hN, hNU⟩ := exists_piercing_of_isCompact
    (F := fun i => convexHull ℝ (V i : Set (Fin (finrank ℝ E) → ℝ))) (S := univ)
    (fun i => convex_convexHull ℝ _) (fun i => (finite_toSet _).isCompact_convexHull ℝ)
    (fun i => ⟨_, hV {i} (by simpa using hne i) i (mem_singleton_self i)⟩) hq hqp hpq
    (by rwa [card_univ]) fun s _ hs => by
      obtain ⟨t, hts, ht, hne⟩ := h s hs
      exact ⟨t, hts, ht, e (x t), Set.mem_iInter₂.2 (hV t hne)⟩
  refine ⟨N.image e.symm, card_image_le.trans hN, fun i => ?_⟩
  obtain ⟨y, hy, hyi⟩ := hNU i (mem_univ i)
  obtain ⟨z, hz, rfl⟩ := hVU i hyi
  exact ⟨z, mem_image.2 ⟨e z, hy, e.symm_apply_apply z⟩, hz⟩

/-- **The number `p - q + 1` is best possible.** For all `n ≥ p ≥ q ≥ 1` there are `n` different
nonempty convex sets in every real vector space that contains a vector `v ≠ 0` such that among any
`p` of them some `q` have a common point, but no set of `p - q` points meets all of them: the
`p - q` points `v, 2 v, …, (p - q) v` and `n - p + q` segments that contain the origin. -/
theorem exists_hasPQProperty_not_piercing {E : Type*} [AddCommGroup E] [Module ℝ E] {v : E}
    (hv : v ≠ 0) {n p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hpn : p ≤ n) :
    ∃ U : Fin n → Set E, Function.Injective U ∧ (∀ i, Convex ℝ (U i)) ∧ (∀ i, (U i).Nonempty) ∧
      HasPQProperty p q U ∧ ∀ N : Finset E, (∀ i, ∃ x ∈ N, x ∈ U i) → p - q + 1 ≤ #N := by
  classical
  have hinj : Function.Injective fun t : ℝ => t • v := smul_left_injective ℝ hv
  let I : ℕ → Set ℝ := fun i => if i < p - q then {(i : ℝ) + 1} else Set.Icc (-i) 0
  have hI1 : ∀ i < p - q, I i = {(i : ℝ) + 1} := fun i hi => ite_eq_left hi
  have hI2 : ∀ i, ¬ i < p - q → I i = Set.Icc (-(i : ℝ)) 0 := fun i hi => ite_eq_right hi
  have hdisj : ∀ i j, i ≠ j → i < p - q → Disjoint (I i) (I j) := fun i j hij hi => by
    rw [hI1 i hi, Set.disjoint_singleton_left]
    by_cases hj : j < p - q
    · rw [hI1 j hj, Set.mem_singleton_iff, add_left_inj, Nat.cast_inj]
      exact hij
    · rw [hI2 j hj, Set.mem_Icc]
      intro h
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith [h.2]
  have hneI : ∀ i, (I i).Nonempty := fun i => by
    by_cases hi : i < p - q
    · rw [hI1 i hi]
      exact Set.singleton_nonempty _
    · rw [hI2 i hi]
      exact ⟨0, by simp⟩
  have hinjI : Function.Injective I := fun i j hij => by
    by_contra hne
    by_cases hi : i < p - q
    · have h1 := hdisj i j hne hi
      rw [← hij, disjoint_self] at h1
      exact (hneI i).ne_empty h1
    by_cases hj : j < p - q
    · have h1 := hdisj j i (Ne.symm hne) hj
      rw [hij, disjoint_self] at h1
      exact (hneI j).ne_empty h1
    · rw [hI2 i hi, hI2 j hj, Set.Icc_eq_Icc_iff (by simp)] at hij
      exact hne (Nat.cast_injective (neg_injective hij.1))
  refine ⟨fun i => (fun t : ℝ => t • v) '' I i, fun i j hij =>
    Fin.ext (hinjI (hinj.image_injective hij)), fun i => ?_, fun i => (hneI i).image _,
    fun s hs => ?_, fun N hN => ?_⟩
  · refine Convex.is_linear_image ?_ (LinearMap.toSpanSingleton ℝ E v).isLinear
    by_cases hi : (i : ℕ) < p - q
    · rw [hI1 i hi]
      exact convex_singleton _
    · rw [hI2 i hi]
      exact convex_Icc _ _
  · -- the segments among the `p` members
    have h1 : #{i ∈ s | i.val < p - q} ≤ p - q := by
      refine (card_le_card (filter_subset_filter _ (subset_univ s))).trans ?_
      rw [Fin.card_filter_val_lt]
      exact min_le_right _ _
    have h2 := card_filter_add_card_filter_not (s := s) fun i => i.val < p - q
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq
      (show q ≤ #{i ∈ s | ¬ i.val < p - q} by omega)
    refine ⟨t, hts.trans (filter_subset _ _), ht, 0, Set.mem_iInter₂.2 fun i hi => ⟨0, ?_, ?_⟩⟩
    · rw [hI2 i (mem_filter.1 (hts hi)).2]
      simp
    · exact zero_smul ℝ v
  · -- different points for `p - q + 1` disjoint members
    choose x hxN hx using hN
    let f : Fin (p - q + 1) → E := fun i => x ⟨i, by omega⟩
    have hf : Function.Injective f := fun i j hij => by
      by_contra hne
      obtain ⟨s, hs, hsx⟩ := hx ⟨i, by omega⟩
      obtain ⟨t, ht, htx⟩ := hx ⟨j, by omega⟩
      have hst : s = t := hinj (hsx.trans (hij.trans htx.symm))
      subst hst
      have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
      rcases (by omega : (i : ℕ) < p - q ∨ (j : ℕ) < p - q) with h | h
      · exact Set.disjoint_left.1 (hdisj i j hne' h) hs ht
      · exact Set.disjoint_left.1 (hdisj j i hne'.symm h) ht hs
    calc p - q + 1 = #(univ.image f) := by
          rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
      _ ≤ #N := card_le_card fun y hy => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hy
          exact hxN _

end TopComb.Piercing

module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# The colorful Carathéodory theorem with tolerance

* `exists_universal_center`: let `X i`, `i ∈ S`, be finite sets of vectors in a real vector space of
  dimension at most `p`, each with `0` in its convex hull, and let `S` have at least `p` elements.
  Then there are `p` indices `J ⊆ S` and vectors `x j ∈ X j`, `j ∈ J`, such that every other `X i`,
  `i ∈ S`, contains a vector `y` with `0 ∈ conv ({y} ∪ {x j | j ∈ J})`. For `S` of size `p + 1` this
  is the colorful Carathéodory theorem of I. Bárány.
* `exists_tolerant_transversal`: Lemma 1 of P. Soberón and R. Strausz, *A generalisation of
  Tverberg's theorem* (2012), restated in Section 3 of P. Soberón, *Equal coefficients and tolerance
  in coloured Tverberg partitions* (2015), arXiv:1204.1202, for a group of linear maps: if a finite
  group `G` with at most `p` elements acts linearly on a space of dimension at most `p`, all orbits
  have sum `0`, and `(t + 1) p + 1` vectors are given, then one can choose one element in the orbit
  of each vector so that `0` lies in the convex hull of the chosen elements even after any `t` of
  them are removed.

The proof takes a universal center `J` and applies induction on `t` to the other vectors. One of the
at most `p` elements of `G` moves more than `t` of the other vectors to vectors that capture `0`
together with `J`.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace TopComb

variable {ι V : Type*}

section Center

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The point of smallest norm of the convex hull of a finite nonempty set. -/
theorem exists_forall_norm_sq_le_inner {s : Set V} (hs : s.Finite)
    (hne : s.Nonempty) : ∃ z ∈ convexHull ℝ s, ∀ w ∈ convexHull ℝ s, ‖z‖ ^ 2 ≤ ⟪z, w⟫ := by
  have hc := hs.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨z, hz, h⟩ := exists_norm_eq_iInf_of_complete_convex hne.convexHull hc.isComplete
    (convex_convexHull ℝ s) (0 : V)
  refine ⟨z, hz, fun w hw => ?_⟩
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ s) hz).1 h w hw
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
  linarith

/-- If the point `z ≠ 0` of smallest norm of `conv (x '' I)` is given, at most `dim V` of the points
suffice to represent it. -/
theorem exists_card_le_finrank_mem_convexHull [FiniteDimensional ℝ V] [DecidableEq ι] {x : ι → V}
    {I : Finset ι} {z : V} (hz : z ∈ convexHull ℝ (x '' ↑I)) (hz0 : z ≠ 0)
    (hmin : ∀ w ∈ convexHull ℝ (x '' ↑I), ‖z‖ ^ 2 ≤ ⟪z, w⟫) :
    ∃ I₀ ⊆ I, #I₀ ≤ finrank ℝ V ∧ z ∈ convexHull ℝ (x '' ↑I₀) := by
  obtain ⟨κ, _, y, w, hy, hyi, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have hy' : ∀ a, ∃ i ∈ I, x i = y a := fun a => hy ⟨a, rfl⟩
  choose f hf hfy using hy'
  have hle : ∀ a, ‖z‖ ^ 2 ≤ ⟪z, y a⟫ := fun a => hmin _ (subset_convexHull ℝ _ (hy ⟨a, rfl⟩))
  have hsum : ∑ a, w a * (⟪z, y a⟫ - ‖z‖ ^ 2) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul, ← inner_smul_right, ← inner_sum,
      hwz, real_inner_self_eq_norm_sq, sub_self]
  have heq : ∀ a, ⟪z, y a⟫ = ‖z‖ ^ 2 := fun a => by
    have := (sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (hw a).le (sub_nonneg.2 (hle a))).1 hsum a (mem_univ a)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hw a).ne'
    · linarith
  have hli : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ a, c a = 0 := by
      have h1 : ⟪z, ∑ a, c a • y a⟫ = 0 := by rw [hc, inner_zero_right]
      simp only [inner_sum, inner_smul_right, heq, ← sum_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right (by positivity)
    exact fun a => (affineIndependent_iff.1 hyi) univ c h0 hc a (mem_univ a)
  refine ⟨univ.image f, fun i hi => ?_, card_image_le.trans ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hi
    exact hf a
  · rw [card_univ]
    exact hli.fintype_card_le_finrank
  · rw [← hwz]
    refine (convex_convexHull ℝ _).sum_mem (fun a _ => (hw a).le) hw1 fun a _ =>
      subset_convexHull ℝ _ ⟨f a, ?_, hfy a⟩
    simp

/-- The universal center in a Euclidean space. -/
theorem exists_universal_center_inner [FiniteDimensional ℝ V] [DecidableEq ι] {p : ℕ}
    (hp : finrank ℝ V ≤ p) (S : Finset ι) (hS : p ≤ #S) (X : ι → Finset V)
    (hX : ∀ i, (0 : V) ∈ convexHull ℝ (X i : Set V)) :
    ∃ J ⊆ S, #J = p ∧ ∃ x : ι → V, (∀ i, x i ∈ X i) ∧
      ∀ i ∈ S, i ∉ J → ∃ y ∈ X i, (0 : V) ∈ convexHull ℝ (insert y (x '' ↑J)) := by
  classical
  have hXne : ∀ i, (X i).Nonempty := fun i => by
    have := convexHull_nonempty_iff.1 ⟨_, hX i⟩
    exact_mod_cast this
  choose x₀ hx₀ using hXne
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have : Subsingleton V := finrank_zero_iff.1 (Nat.le_zero.1 hp)
    refine ⟨∅, empty_subset _, rfl, x₀, hx₀, fun i _ _ => ⟨x₀ i, hx₀ i, ?_⟩⟩
    exact subset_convexHull ℝ _ (Or.inl (Subsingleton.elim _ _))
  -- the point of smallest norm for a choice of `J` and `x`
  have hnear : ∀ q : Finset ι × (ι → V), ∃ z : V, q.1.Nonempty →
      z ∈ convexHull ℝ (q.2 '' ↑q.1) ∧ ∀ w ∈ convexHull ℝ (q.2 '' ↑q.1), ‖z‖ ^ 2 ≤ ⟪z, w⟫ := by
    intro q
    by_cases hq : q.1.Nonempty
    · obtain ⟨z, hz⟩ := exists_forall_norm_sq_le_inner (q.1.finite_toSet.image q.2)
        ((coe_nonempty.2 hq).image q.2)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose z hz using hnear
  -- only the values on `S` matter
  obtain ⟨J₀, hJ₀S, hJ₀⟩ := exists_subset_card_eq hS
  let ext : (∀ i ∈ S, V) → ι → V := fun u i => if h : i ∈ S then u i h else x₀ i
  let Q : Finset (Finset ι × (∀ i ∈ S, V)) := (powersetCard p S) ×ˢ (S.pi X)
  obtain ⟨⟨J, u⟩, hQ, hmin⟩ := exists_min_image Q (fun q => ‖z (q.1, ext q.2)‖)
    ⟨(J₀, fun i _ => x₀ i), mem_product.2 ⟨mem_powersetCard.2 ⟨hJ₀S, hJ₀⟩,
      mem_pi.2 fun i _ => hx₀ i⟩⟩
  obtain ⟨hJ, hu⟩ := mem_product.1 hQ
  obtain ⟨hJS, hJc⟩ := mem_powersetCard.1 hJ
  set x : ι → V := ext u with hx
  have hxX : ∀ i, x i ∈ X i := fun i => by
    by_cases h : i ∈ S
    · simp only [hx, ext, h, dite_true]
      exact mem_pi.1 hu i h
    · simp only [hx, ext, h, dite_false]
      exact hx₀ i
  refine ⟨J, hJS, hJc, x, hxX, fun i hiS hiJ => ?_⟩
  obtain ⟨hzJ, hzmin⟩ := hz (J, x) (card_pos.1 (hJc ▸ hp0))
  set z₀ := z (J, x) with hz₀
  -- a vector of `X i` that is not on the side of `z₀`
  obtain ⟨y, hy, hyz⟩ : ∃ y ∈ X i, ⟪z₀, y⟫ ≤ 0 := by
    by_contra h
    push Not at h
    have hsub : convexHull ℝ (X i : Set V) ⊆ {w | 0 < ⟪z₀, w⟫} := by
      refine convexHull_min (fun w hw => h w hw) ?_
      exact (convex_Ioi (0 : ℝ)).is_linear_preimage (f := fun w => ⟪z₀, w⟫)
        ⟨fun a b => inner_add_right _ _ _, fun c a => real_inner_smul_right _ _ _⟩
    have := hsub (hX i)
    simp at this
  refine ⟨y, hy, ?_⟩
  by_contra h0
  set x' : ι → V := Function.update x i y with hx'
  have himg : x' '' ↑(insert i J) = insert y (x '' ↑J) := by
    rw [coe_insert, Set.image_insert_eq, hx', Function.update_self]
    congr 1
    refine Set.image_congr fun j hj => Function.update_of_ne ?_ _ _
    rintro rfl
    exact hiJ (mem_coe.1 hj)
  rw [← himg] at h0
  obtain ⟨z₁, hz₁, hz₁min⟩ := exists_forall_norm_sq_le_inner
    ((insert i J).finite_toSet.image x') (by simp)
  have hz₁0 : z₁ ≠ 0 := by
    rintro rfl
    exact h0 hz₁
  have hz₀' : z₀ ∈ convexHull ℝ (x' '' ↑(insert i J)) := by
    rw [himg]
    exact convexHull_mono (Set.subset_insert _ _) hzJ
  have hy' : y ∈ convexHull ℝ (x' '' ↑(insert i J)) := by
    rw [himg]
    exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hlt : ‖z₁‖ < ‖z₀‖ := by
    have h1 := hz₁min z₀ hz₀'
    have h2 := real_inner_le_norm z₁ z₀
    have h3 : 0 < ‖z₁‖ := norm_pos_iff.2 hz₁0
    refine lt_of_le_of_ne (by nlinarith) fun h => ?_
    have h4 : ‖z₁ - z₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, ← h]
      linarith
    have h5 : z₁ = z₀ := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
    have h6 := hz₁min y hy'
    rw [h5] at h6
    rw [h5] at h3
    nlinarith
  obtain ⟨I₀, hI₀, hI₀c, hI₀z⟩ := exists_card_le_finrank_mem_convexHull hz₁ hz₁0 hz₁min
  obtain ⟨J', hI₀J', hJ', hJ'c⟩ := exists_subsuperset_card_eq hI₀ (hI₀c.trans hp)
    (by rw [card_insert_of_notMem hiJ, hJc]; omega : p ≤ #(insert i J))
  have hJ'S : J' ⊆ S := hJ'.trans (insert_subset hiS hJS)
  have hx'X : ∀ j, x' j ∈ X j := fun j => by
    by_cases h : j = i
    · subst h
      rw [hx', Function.update_self]
      exact hy
    · rw [hx', Function.update_of_ne h]
      exact hxX j
  have hext : ext (fun j _ => x' j) '' ↑J' = x' '' ↑J' :=
    Set.image_congr fun j hj => by simp only [ext, hJ'S (mem_coe.1 hj), dite_true]
  have hm := hmin (J', fun j _ => x' j) (mem_product.2 ⟨mem_powersetCard.2 ⟨hJ'S, hJ'c⟩,
    mem_pi.2 fun j _ => hx'X j⟩)
  obtain ⟨-, h2⟩ := hz (J', ext fun j _ => x' j) (card_pos.1 (hJ'c ▸ hp0))
  simp only [hext] at h2
  have h3 := h2 z₁ (convexHull_mono (Set.image_mono (coe_subset.2 hI₀J')) hI₀z)
  have h4 := real_inner_le_norm (z (J', ext fun j _ => x' j)) z₁
  simp only at hm
  have h5 : ‖z (J', ext fun j _ => x' j)‖ ≤ ‖z₁‖ := by
    by_contra h
    push Not at h
    have : 0 < ‖z (J', ext fun j _ => x' j)‖ := (norm_nonneg _).trans_lt h
    nlinarith
  exact absurd (hm.trans h5) (not_le.2 hlt)

end Center

variable [AddCommGroup V] [Module ℝ V]

/-- **A universal center** (a form of Bárány's colorful Carathéodory theorem). Let `V` be a real
vector space of dimension at most `p`, let `X i` be finite subsets of `V` with `0 ∈ conv (X i)`, and
let `S` be a set of at least `p` indices. There are a subset `J ⊆ S` with `p` elements and vectors
`x j ∈ X j` such that for every other index `i ∈ S` some `y ∈ X i` has `0` in the convex hull of `y`
and the `x j`, `j ∈ J`. -/
theorem exists_universal_center [FiniteDimensional ℝ V] [DecidableEq ι] {p : ℕ}
    (hp : finrank ℝ V ≤ p) (S : Finset ι) (hS : p ≤ #S) (X : ι → Finset V)
    (hX : ∀ i, (0 : V) ∈ convexHull ℝ (X i : Set V)) :
    ∃ J ⊆ S, #J = p ∧ ∃ x : ι → V, (∀ i, x i ∈ X i) ∧
      ∀ i ∈ S, i ∉ J → ∃ y ∈ X i, (0 : V) ∈ convexHull ℝ (insert y (x '' ↑J)) := by
  let e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  have he : ∀ s : Set V, (0 : V) ∈ convexHull ℝ s ↔ (0 : EuclideanSpace ℝ (Fin (finrank ℝ V))) ∈
      convexHull ℝ (e '' s) := fun s => by
    have h := e.toLinearMap.image_convexHull s
    rw [LinearEquiv.coe_coe] at h
    rw [← h]
    constructor
    · exact fun h0 => ⟨0, h0, map_zero e⟩
    · rintro ⟨v, hv, h0⟩
      rwa [← (map_eq_zero_iff e e.injective).1 h0]
  obtain ⟨J, hJS, hJ, x, hx, h⟩ := exists_universal_center_inner (ι := ι)
    (V := EuclideanSpace ℝ (Fin (finrank ℝ V))) (by simpa using hp) S hS
    (fun i => (X i).map e.toEquiv.toEmbedding) (fun i => by simpa using (he _).1 (hX i))
  have hx' : ∀ i, e.symm (x i) ∈ X i := fun i => by
    obtain ⟨v, hv, h⟩ := mem_map.1 (hx i)
    rw [← h]
    simpa using hv
  refine ⟨J, hJS, hJ, fun i => e.symm (x i), hx', fun i hi hiJ => ?_⟩
  obtain ⟨y, hy, h0⟩ := h i hi hiJ
  obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
  refine ⟨v, hv, (he _).2 ?_⟩
  rw [Set.image_insert_eq, ← Set.image_comp]
  simpa [Function.comp_def] using h0

/-- **The colorful Carathéodory theorem with tolerance** for the orbits of a finite group of linear
maps (Lemma 1 of P. Soberón and R. Strausz, *A generalisation of Tverberg's theorem*, 2012; Section
3 of P. Soberón, arXiv:1204.1202). Let `G` be a finite group acting linearly on a space `V` of
dimension at most `p` such that the elements of every orbit have sum `0`, and suppose that `G` has
at most `p` elements if `t ≠ 0`. Given at least `(t + 1) p + 1` vectors `v i`, there are `c i ∈ G`
such that after removing any `t` indices the convex hull of the remaining vectors `c i • v i`
contains `0`. -/
theorem exists_tolerant_transversal [FiniteDimensional ℝ V] [Fintype ι] {G : Type*} [Group G]
    [Fintype G] (ρ : Representation ℝ G V) (h0 : ∀ v, ∑ g, ρ g v = 0) {p t : ℕ}
    (hp : finrank ℝ V ≤ p) (hG : t ≠ 0 → Fintype.card G ≤ p)
    (hn : (t + 1) * p + 1 ≤ Fintype.card ι) (v : ι → V) :
    ∃ c : ι → G, ∀ T : Finset ι, #T ≤ t →
      (0 : V) ∈ convexHull ℝ ((fun i => ρ (c i) (v i)) '' {i | i ∉ T}) := by
  classical
  have horb : ∀ w : V, (0 : V) ∈ convexHull ℝ ((univ.image fun g => ρ g w : Finset V) : Set V) := by
    intro w
    have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (0 : V) = ∑ g : G, (Fintype.card G : ℝ)⁻¹ • ρ g w := by
      rw [← smul_sum, h0, smul_zero]
    rw [this]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ fun g _ =>
      subset_convexHull ℝ _ (by simp)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  suffices H : ∀ s ≤ t + 1, ∀ S : Finset ι, s * p + 1 ≤ #S → ∃ c : ι → G, ∀ T : Finset ι, #T < s →
      (0 : V) ∈ convexHull ℝ ((fun i => ρ (c i) (v i)) '' ↑(S \ T)) by
    obtain ⟨c, hc⟩ := H (t + 1) le_rfl univ (by rwa [card_univ])
    refine ⟨c, fun T hT => ?_⟩
    convert hc T (Nat.lt_succ_of_le hT) using 3
    ext i
    simp
  intro s
  induction s with
  | zero => exact fun _ _ _ => ⟨fun _ => 1, fun T hT => absurd hT (Nat.not_lt_zero _)⟩
  | succ s ih =>
    intro hs S hS
    have e1 : (s + 1) * p = s * p + p := by ring
    obtain ⟨J, hJS, hJ, x, hx, hcen⟩ := exists_universal_center hp S (by omega)
      (fun i => univ.image fun g => ρ g (v i)) fun i => horb (v i)
    have hx' : ∀ i, ∃ g, ρ g (v i) = x i := fun i => by simpa using hx i
    choose cJ hcJ using hx'
    obtain ⟨c', hc'⟩ := ih (by omega) (S \ J) (by rw [card_sdiff_of_subset hJS, hJ]; omega)
    -- the group elements that complete the center
    have hgood : ∀ i ∈ S \ J, ∃ h : G,
        (0 : V) ∈ convexHull ℝ (insert (ρ (h * c' i) (v i)) (x '' ↑J)) := by
      intro i hi
      obtain ⟨y, hy, h⟩ := hcen i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2
      obtain ⟨g, -, rfl⟩ := mem_image.1 hy
      exact ⟨g * (c' i)⁻¹, by simpa using h⟩
    choose! h hh using hgood
    obtain ⟨g, -, hg⟩ : ∃ g ∈ (univ : Finset G), s < #{i ∈ S \ J | h i = g} := by
      refine exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun _ _ => mem_univ _) ?_
      rw [card_univ, card_sdiff_of_subset hJS, hJ]
      have : Fintype.card G * s ≤ s * p := by
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · simp
        · rw [mul_comm]
          exact Nat.mul_le_mul_left _ (hG (by omega))
      omega
    refine ⟨fun i => if i ∈ J then cJ i else g * c' i, fun T hT => ?_⟩
    by_cases hTJ : (T ∩ J).Nonempty
    · -- the deletion meets the center: use the induction hypothesis
      have hT' : #(T \ J) < s := by
        have := card_sdiff_add_card_inter T J
        have := card_pos.2 hTJ
        omega
      have h1 := hc' (T \ J) hT'
      have h2 : (0 : V) ∈ ρ g '' convexHull ℝ ((fun i => ρ (c' i) (v i)) '' ↑((S \ J) \ (T \ J))) :=
        ⟨0, h1, map_zero _⟩
      rw [(ρ g).image_convexHull, ← Set.image_comp] at h2
      refine convexHull_mono ?_ h2
      rintro _ ⟨i, hi, rfl⟩
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hi
      refine ⟨i, by simp only [coe_sdiff, Set.mem_sdiff, mem_coe]; tauto, ?_⟩
      simp [hi.1.2]
    · -- the center is untouched: some completing index survives
      obtain ⟨i, hi, hiT⟩ : ∃ i ∈ ({i ∈ S \ J | h i = g} : Finset ι), i ∉ T :=
        exists_mem_notMem_of_card_lt_card (by omega)
      obtain ⟨hiSJ, hig⟩ := mem_filter.1 hi
      obtain ⟨hiS, hiJ⟩ := mem_sdiff.1 hiSJ
      refine convexHull_mono ?_ (hh i hiSJ)
      rintro _ (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, by simp [hiS, hiT], by simp [hiJ, hig]⟩
      · have hjJ : j ∈ J := mem_coe.1 hj
        have hjT : j ∉ T := fun hjT => hTJ ⟨j, mem_inter.2 ⟨hjT, hjJ⟩⟩
        exact ⟨j, by simp [hJS hjJ, hjT], by simp [hjJ, hcJ]⟩

end TopComb

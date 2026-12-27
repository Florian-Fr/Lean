module

public import TopComb.LineTransversals.HyperplaneTransversals
public import TopComb.Piercing.FractionalHellyProperty
import Mathlib.Data.Nat.Choose.Cast
import TopComb.Leray.FractionalHelly

/-!
# The fractional Helly theorem for line transversals in the plane

Let `n ≥ 3` convex sets in the plane be given, and let at least `α C(n, 3)` of the triples of these
sets have a line transversal, that is, a line that meets all three sets. Then some line meets at
least `α n / 12` of the sets.

* `TopComb.LineTransversals.exists_mul_card_le_ncard_transversals`: **the fractional Helly theorem
  for line transversals** of N. Alon and G. Kalai, for convex sets in a real vector space of
  dimension two.
* `TopComb.LineTransversals.hasFractionalHelly_hyperplaneTransversals`: the same statement as a
  fractional Helly property of the sets of the lines that meet a convex set.

The proof is a variant of the one in the literature. If at least `(α / 6) C(n, 2)` of the pairs of
sets are met by a common vertical line, then the fractional Helly theorem for the projections of the
sets to the first coordinate gives a vertical line. Otherwise at least half of the triples with a
line transversal consist of three sets with pairwise disjoint projections. The sets are replaced by
the convex hulls of finitely many points on the given transversals. For two compact convex sets with
disjoint projections the slopes of the lines that meet both of them form a compact interval, and
exactly one line of the largest slope meets both sets, the critical line of the pair. This is a
common tangent. If a line meets three sets with pairwise disjoint projections, then the critical
line of two of them, the pair with the smallest maximal slope, meets the third set. Hence some
critical line meets many sets.

## References

* N. Alon, G. Kalai, *Bounding the piercing number*, Discrete Comput. Geom. 13 (1995), 245–256.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 10.6.2.
-/

public section

open Finset Module

namespace TopComb.LineTransversals

/-! ### Critical lines -/

/-- The line `y = a x + b` meets the set `S`. -/
private def Meets (a b : ℝ) (S : Set (ℝ × ℝ)) : Prop := ∃ p ∈ S, p.2 = a * p.1 + b

/-- The line `y = a x + b` is the only line of slope `a` that meets `S` and `T`, and the slopes of
the lines that meet both sets form an interval with the largest element `a`. -/
private structure IsCritical (S T : Set (ℝ × ℝ)) (a b : ℝ) : Prop where
  left : Meets a b S
  right : Meets a b T
  unique : ∀ b', Meets a b' S → Meets a b' T → b' = b
  exists_of_le : ∀ a' b', Meets a' b' S → Meets a' b' T →
    a' ≤ a ∧ ∀ c, a' ≤ c → c ≤ a → ∃ d, Meets c d S ∧ Meets c d T

private theorem IsCritical.symm {S T : Set (ℝ × ℝ)} {a b : ℝ} (h : IsCritical S T a b) :
    IsCritical T S a b :=
  ⟨h.2, h.1, fun b' h1 h2 => h.3 b' h2 h1, fun a' b' h1 h2 =>
    ⟨(h.4 a' b' h2 h1).1, fun c hc hc' => ((h.4 a' b' h2 h1).2 c hc hc').imp fun _ h => h.symm⟩⟩

variable {S T U : Set (ℝ × ℝ)}

/-- The intercepts of the lines of a given slope that meet a convex set form an interval. -/
private theorem ordConnected_meets (hS : Convex ℝ S) (a : ℝ) :
    Set.OrdConnected {b | Meets a b S} := by
  have h1 : {b | Meets a b S} =
      (LinearMap.snd ℝ ℝ ℝ - a • LinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ) '' S := by
    ext b
    refine exists_congr fun p => and_congr_right fun _ => ?_
    simp only [LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [h1]
  exact (hS.linear_image _).ordConnected

/-- Three intervals that intersect pairwise have a common point. -/
private theorem mem_of_pairwise {I J K : Set ℝ} (hK : K.OrdConnected) (hI : I.OrdConnected)
    (hJ : J.OrdConnected) {b u v : ℝ} (hbI : b ∈ I) (hbJ : b ∈ J)
    (hb : ∀ c, c ∈ I → c ∈ J → c = b) (huI : u ∈ I) (huK : u ∈ K) (hvJ : v ∈ J) (hvK : v ∈ K) :
    b ∈ K := by
  rcases le_total u b with h1 | h1 <;> rcases le_total v b with h2 | h2
  · rcases le_total u v with h3 | h3
    · exact hb v (hI.out huI hbI ⟨h3, h2⟩) hvJ ▸ hvK
    · exact hb u huI (hJ.out hvJ hbJ ⟨h3, h1⟩) ▸ huK
  · exact hK.out huK hvK ⟨h1, h2⟩
  · exact hK.out hvK huK ⟨h2, h1⟩
  · rcases le_total u v with h3 | h3
    · exact hb u huI (hJ.out hbJ hvJ ⟨h1, h3⟩) ▸ huK
    · exact hb v (hI.out hbI huI ⟨h2, h3⟩) hvJ ▸ hvK

/-- Two compact convex sets with disjoint projections have a critical line. -/
private theorem exists_isCritical (hS : Convex ℝ S) (hS' : IsCompact S) (hS0 : S.Nonempty)
    (hT : Convex ℝ T) (hT' : IsCompact T) (hT0 : T.Nonempty)
    (hST : ∀ p ∈ S, ∀ q ∈ T, p.1 ≠ q.1) : ∃ a b, IsCritical S T a b := by
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => (x.2.2 - x.1.2) / (x.2.1 - x.1.1)
  have hne : ∀ x ∈ S ×ˢ T, x.2.1 - x.1.1 ≠ 0 := fun x hx =>
    sub_ne_zero.2 (hST x.1 hx.1 x.2 hx.2).symm
  have hf : ContinuousOn f (S ×ˢ T) := ContinuousOn.div (by fun_prop) (by fun_prop) hne
  have hpre : IsPreconnected (S ×ˢ T) := (hS.prod hT).isPreconnected
  have hslope : ∀ a, a ∈ f '' (S ×ˢ T) ↔ ∃ b, Meets a b S ∧ Meets a b T := by
    intro a
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hne x hx
      refine ⟨x.1.2 - f x * x.1.1, ⟨x.1, hx.1, by ring⟩, x.2, hx.2, ?_⟩
      simp only [f]
      field_simp
      ring
    · rintro ⟨b, ⟨p, hp, hpb⟩, q, hq, hqb⟩
      refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
      have h1 := hne (p, q) ⟨hp, hq⟩
      simp only [f]
      rw [div_eq_iff h1, hpb, hqb]
      ring
  obtain ⟨a, haf, hamax⟩ := (hS'.prod hT').image_of_continuousOn hf |>.exists_isGreatest
    ((hS0.prod hT0).image f)
  obtain ⟨b, hb1, hb2⟩ := (hslope a).1 haf
  have hle : ∀ a' b', Meets a' b' S → Meets a' b' T → a' ≤ a := fun a' b' h1 h2 =>
    hamax ((hslope a').2 ⟨b', h1, h2⟩)
  -- one of the sets is on the left
  have hside : (∀ x ∈ S ×ˢ T, 0 < x.2.1 - x.1.1) ∨ ∀ x ∈ S ×ˢ T, x.2.1 - x.1.1 < 0 := by
    by_contra! h
    obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := h
    obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hx hy
      (f := fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1 - x.1.1) (by fun_prop) ⟨hx0, hy0⟩
    exact hne z hz hz0
  -- two lines of the slope `a` give a line of larger slope
  have key : ∀ b₁ b₂, b₁ < b₂ → Meets a b₁ S → Meets a b₁ T → Meets a b₂ S → Meets a b₂ T →
      False := by
    rintro b₁ b₂ hlt ⟨p, hp, hpb⟩ ⟨q, hq, hqb⟩ ⟨p', hp', hpb'⟩ ⟨q', hq', hqb'⟩
    rcases hside with h | h
    · have h1 := h (p, q') ⟨hp, hq'⟩
      have h2 : f (p, q') ≤ a := hamax ⟨_, ⟨hp, hq'⟩, rfl⟩
      simp only [f] at h1 h2
      rw [div_le_iff₀ h1, hpb, hqb'] at h2
      linarith
    · have h1 := h (p', q) ⟨hp', hq⟩
      have h2 : f (p', q) ≤ a := hamax ⟨_, ⟨hp', hq⟩, rfl⟩
      simp only [f] at h1 h2
      rw [div_le_iff_of_neg h1, hpb', hqb] at h2
      linarith
  refine ⟨a, b, hb1, hb2, fun b' h1 h2 => ?_, fun a' b' h1 h2 => ⟨hle a' b' h1 h2,
    fun c hc hc' => (hslope c).1 ?_⟩⟩
  · rcases lt_trichotomy b' b with h | h | h
    · exact (key _ _ h h1 h2 hb1 hb2).elim
    · exact h
    · exact (key _ _ h hb1 hb2 h1 h2).elim
  · exact (hpre.image f hf).ordConnected.out ((hslope a').2 ⟨b', h1, h2⟩) haf ⟨hc, hc'⟩

private theorem IsCritical.meets (hS : Convex ℝ S) (hT : Convex ℝ T) (hU : Convex ℝ U) {a b : ℝ}
    (h : IsCritical S T a b) (h1 : ∃ d, Meets a d S ∧ Meets a d U)
    (h2 : ∃ d, Meets a d T ∧ Meets a d U) : Meets a b U := by
  obtain ⟨u, hu, hu'⟩ := h1
  obtain ⟨v, hv, hv'⟩ := h2
  exact mem_of_pairwise (ordConnected_meets hU a) (ordConnected_meets hS a)
    (ordConnected_meets hT a) h.left h.right (fun c hc hc' => h.unique c hc hc') hu hu' hv hv'

/-- **Critical lines of triples**: if a line that is not vertical meets three sets, then the
critical line of two of them meets the third set. -/
private theorem meets_or_meets_or_meets (hS : Convex ℝ S) (hT : Convex ℝ T) (hU : Convex ℝ U)
    {a₁ b₁ a₂ b₂ a₃ b₃ a b : ℝ} (h1 : IsCritical S T a₁ b₁) (h2 : IsCritical S U a₂ b₂)
    (h3 : IsCritical T U a₃ b₃) (hSa : Meets a b S) (hTa : Meets a b T) (hUa : Meets a b U) :
    Meets a₁ b₁ U ∨ Meets a₂ b₂ T ∨ Meets a₃ b₃ S := by
  obtain ⟨h1a, h1c⟩ := h1.exists_of_le a b hSa hTa
  obtain ⟨h2a, h2c⟩ := h2.exists_of_le a b hSa hUa
  obtain ⟨h3a, h3c⟩ := h3.exists_of_le a b hTa hUa
  have hsymm : ∀ {c : ℝ} {S T : Set (ℝ × ℝ)}, (∃ d, Meets c d S ∧ Meets c d T) →
      ∃ d, Meets c d T ∧ Meets c d S := fun h => h.imp fun _ h => h.symm
  rcases le_total a₁ a₂ with h12 | h12 <;> rcases le_total a₁ a₃ with h13 | h13
  · exact .inl (h1.meets hS hT hU (h2c _ h1a h12) (h3c _ h1a h13))
  · exact .inr (.inr (h3.meets hT hU hS (hsymm (h1c _ h3a h13))
      (hsymm (h2c _ h3a (h13.trans h12)))))
  · exact .inr (.inl (h2.meets hS hU hT (h1c _ h2a h12) (hsymm (h3c _ h2a (h12.trans h13)))))
  · rcases le_total a₂ a₃ with h23 | h23
    · exact .inr (.inl (h2.meets hS hU hT (h1c _ h2a h12) (hsymm (h3c _ h2a h23))))
    · exact .inr (.inr (h3.meets hT hU hS (hsymm (h1c _ h3a h13)) (hsymm (h2c _ h3a h23))))

/-! ### Counting -/

variable {ι : Type*} [Fintype ι]

private theorem vertical_case {W : ι → Set (ℝ × ℝ)} (hW : ∀ i, Convex ℝ (W i))
    (hn : 2 ≤ Fintype.card ι) {γ : ℝ} (hγ : 0 < γ)
    (h : γ * (Fintype.card ι).choose 2 ≤
      {e : Finset ι | #e = 2 ∧ ∃ c, ∀ i ∈ e, ∃ p ∈ W i, p.1 = c}.ncard) :
    ∃ ℓ, γ / 2 * Fintype.card ι ≤ {i | ℓ ∈ hyperplaneTransversals (W i)}.ncard := by
  obtain ⟨c, hc⟩ := Leray.exists_div_mul_le_ncard_of_convex (E := ℝ)
    (U := fun i => LinearMap.fst ℝ ℝ ℝ '' W i) (fun i => (hW i).linear_image _)
    (by simpa using hn) hγ (by
      rw [finrank_self]
      refine h.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
      rintro e ⟨he, c, hc⟩
      exact ⟨he, c, Set.mem_iInter₂.2 hc⟩)
  refine ⟨verticalLine c, ?_⟩
  rw [finrank_self, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at hc
  refine hc.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
  rintro i ⟨p, hp, hpc⟩
  exact verticalLine_mem_hyperplaneTransversals.2 ⟨p, hp, hpc⟩

private theorem exists_line_prod {W : ι → Set (ℝ × ℝ)} (hW : ∀ i, Convex ℝ (W i))
    (hn : 3 ≤ Fintype.card ι) {α : ℝ} (hα : 0 < α)
    (h : α * (Fintype.card ι).choose 3 ≤
      {s : Finset ι | #s = 3 ∧ (⋂ i ∈ s, hyperplaneTransversals (W i)).Nonempty}.ncard) :
    ∃ ℓ, α / 12 * Fintype.card ι ≤ {i | ℓ ∈ hyperplaneTransversals (W i)}.ncard := by
  classical
  set n := Fintype.card ι with hndef
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hT : (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 6 := by
    have h1 : (n.choose 3 * 3 : ℝ) = n.choose 2 * (n - 2) := by
      have h2 := Nat.choose_succ_right_eq n 2
      have h3 : ((n - 2 : ℕ) : ℝ) = n - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]
        norm_num
      rw [← h3]
      exact_mod_cast h2
    rw [hP] at h1
    linarith
  -- the triples with a transversal
  set 𝒯 : Finset (Finset ι) :=
    {s | #s = 3 ∧ (⋂ i ∈ s, hyperplaneTransversals (W i)).Nonempty} with h𝒯
  have h𝒯card : α * n.choose 3 ≤ #𝒯 := by
    rw [← Set.ncard_coe_finset]
    simpa [h𝒯] using h
  have hα1 : α ≤ 1 := by
    have h1 : #𝒯 ≤ n.choose 3 := by
      rw [hndef, ← card_univ, ← card_powersetCard]
      exact card_le_card fun s hs => mem_powersetCard_univ.2 (mem_filter.1 hs).2.1
    have h2 : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
    exact le_of_mul_le_mul_right ((h𝒯card.trans (Nat.cast_le.2 h1)).trans_eq (one_mul _).symm) h2
  -- the pairs with a common vertical line
  set G : Finset (Finset ι) := {e | #e = 2 ∧ ∃ c, ∀ i ∈ e, ∃ p ∈ W i, p.1 = c} with hG
  rcases le_or_gt (α / 6 * n.choose 2) #G with hGcard | hGcard
  · obtain ⟨ℓ, hℓ⟩ := vertical_case hW (by omega) (by positivity : 0 < α / 6) (by
      rw [← Set.ncard_coe_finset] at hGcard
      simpa [hG] using hGcard)
    exact ⟨ℓ, by convert hℓ using 2; ring⟩
  by_contra! hcon
  -- finitely many points on the transversals
  have h1 : ∀ s : Finset ι, ∃ (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (x : ι → ℝ × ℝ), s ∈ 𝒯 →
      finrank ℝ ℓ.direction = 1 ∧ ∀ i ∈ s, x i ∈ ℓ ∧ x i ∈ W i := by
    intro s
    by_cases hs : s ∈ 𝒯
    · obtain ⟨-, -, ℓ, hℓ⟩ := mem_filter.1 hs
      have hℓ' := fun i (hi : i ∈ s) => (mem_hyperplaneTransversals_plane (by simp)).1
        (Set.mem_iInter₂.1 hℓ i hi)
      have hx : ∀ i, ∃ x, i ∈ s → x ∈ ℓ ∧ x ∈ W i := fun i => by
        by_cases hi : i ∈ s
        · obtain ⟨x, hx⟩ := (hℓ' i hi).2
          exact ⟨x, fun _ => hx⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose x hx using hx
      obtain ⟨i, hi⟩ : s.Nonempty := by
        rw [← card_pos, (mem_filter.1 hs).2.1]
        norm_num
      exact ⟨ℓ, x, fun _ => ⟨(hℓ' i hi).1, hx⟩⟩
    · exact ⟨⊤, 0, fun h => absurd h hs⟩
  choose ℓ x hx using h1
  let S : ι → Set (ℝ × ℝ) := fun i =>
    convexHull ℝ (((𝒯.filter (i ∈ ·)).image fun s => x s i : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
  have hSconv : ∀ i, Convex ℝ (S i) := fun i => convex_convexHull ℝ _
  have hScomp : ∀ i, IsCompact (S i) := fun i => (finite_toSet _).isCompact_convexHull (𝕜 := ℝ)
  have hSW : ∀ i, S i ⊆ W i := fun i => convexHull_min (fun y hy => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨hs, his⟩ := mem_filter.1 hs
    exact ((hx s hs).2 i his).2) (hW i)
  have hxS : ∀ s ∈ 𝒯, ∀ i ∈ s, x s i ∈ S i := fun s hs i hi =>
    subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨hs, hi⟩)))
  -- the critical lines
  let D : ι → ι → Prop := fun i j => i ≠ j ∧ (S i).Nonempty ∧ (S j).Nonempty ∧
    ∀ p ∈ S i, ∀ q ∈ S j, p.1 ≠ q.1
  have h2 : ∀ i j, ∃ a b, D i j → IsCritical (S i) (S j) a b := fun i j => by
    by_cases hij : D i j
    · obtain ⟨a, b, hab⟩ := exists_isCritical (hSconv i) (hScomp i) hij.2.1 (hSconv j) (hScomp j)
        hij.2.2.1 hij.2.2.2
      exact ⟨a, b, fun _ => hab⟩
    · exact ⟨0, 0, fun h => absurd h hij⟩
  choose A B hAB using h2
  let K : ι × ι → Finset ι := fun e => {k | k ≠ e.1 ∧ k ≠ e.2 ∧ Meets (A e.1 e.2) (B e.1 e.2) (S k)}
  let Q : Finset (ι × ι) := {e | D e.1 e.2}
  have hK : ∀ e ∈ Q, (#(K e) : ℝ) ≤ α / 12 * (n - 2) := by
    rintro ⟨i, j⟩ he
    have hD : D i j := (mem_filter.1 he).2
    have h3 := hcon (graphLine (A i j) (B i j))
    have h4 : #(K (i, j)) + 2 ≤
        {i' | graphLine (A i j) (B i j) ∈ hyperplaneTransversals (W i')}.ncard := by
      have h5 : #(insert i (insert j (K (i, j)))) = #(K (i, j)) + 2 := by
        rw [card_insert_of_notMem, card_insert_of_notMem]
        · simp [K]
        · simp [K, hD.1]
      rw [← h5, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun k hk => ?_) (Set.toFinite _)
      refine hyperplaneTransversals_mono (hSW k) (graphLine_mem_hyperplaneTransversals.2 ?_)
      rcases mem_insert.1 (mem_coe.1 hk) with rfl | hk
      · exact (hAB _ _ hD).left
      rcases mem_insert.1 hk with rfl | hk
      · exact (hAB _ _ hD).right
      · exact (mem_filter.1 hk).2.2.2
    have h5 : (#(K (i, j)) + 2 : ℝ) ≤
        {i' | graphLine (A i j) (B i j) ∈ hyperplaneTransversals (W i')}.ncard := by
      exact_mod_cast h4
    nlinarith
  -- the triples that contain a pair with a common vertical line
  have hbad : ∀ e ∈ G, #{s ∈ 𝒯 | e ⊆ s} ≤ n - 2 := by
    intro e he
    have he2 : #e = 2 := (mem_filter.1 he).2.1
    calc #{s ∈ 𝒯 | e ⊆ s} ≤ #((univ \ e).image fun k => insert k e) := by
          refine card_le_card fun s hs => ?_
          obtain ⟨hs, hes⟩ := mem_filter.1 hs
          have h3 : #(s \ e) = 1 := by
            rw [card_sdiff_of_subset hes, (mem_filter.1 hs).2.1, he2]
          obtain ⟨k, hk⟩ := card_eq_one.1 h3
          have hk' : k ∈ s \ e := hk ▸ mem_singleton_self k
          refine mem_image.2 ⟨k, by simp [(mem_sdiff.1 hk').2], ?_⟩
          rw [insert_eq, ← hk, sdiff_union_of_subset hes]
      _ ≤ #(univ \ e) := card_image_le
      _ = n - 2 := by rw [card_sdiff_of_subset (subset_univ e), he2, card_univ]
  -- every triple is of one of the two kinds
  have hcover : 𝒯 ⊆ (G.biUnion fun e => {s ∈ 𝒯 | e ⊆ s}) ∪
      Q.biUnion fun e => (K e).image fun k => {e.1, e.2, k} := by
    intro s hs
    by_cases hsG : ∃ e ∈ G, e ⊆ s
    · obtain ⟨e, he, hes⟩ := hsG
      exact mem_union_left _ (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨hs, hes⟩⟩)
    refine mem_union_right _ ?_
    push Not at hsG
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.1 (mem_filter.1 hs).2.1
    have hDs : ∀ i' j', i' ∈ ({i, j, k} : Finset ι) → j' ∈ ({i, j, k} : Finset ι) → i' ≠ j' →
        D i' j' := by
      intro i' j' hi' hj' hne
      refine ⟨hne, ⟨_, hxS _ hs i' hi'⟩, ⟨_, hxS _ hs j' hj'⟩, fun p hp q hq hpq => ?_⟩
      refine hsG {i', j'} (mem_filter.2 ⟨mem_univ _, card_pair hne, p.1, fun l hl => ?_⟩)
        (insert_subset_iff.2 ⟨hi', singleton_subset_iff.2 hj'⟩)
      rcases mem_insert.1 hl with rfl | hl
      · exact ⟨p, hSW _ hp, rfl⟩
      · rw [mem_singleton.1 hl]
        exact ⟨q, hSW _ hq, hpq.symm⟩
    have hi : i ∈ ({i, j, k} : Finset ι) := by simp
    have hj : j ∈ ({i, j, k} : Finset ι) := by simp
    have hk : k ∈ ({i, j, k} : Finset ι) := by simp
    have hDij := hDs i j hi hj hij
    have hDik := hDs i k hi hk hik
    have hDjk := hDs j k hj hk hjk
    obtain ⟨hℓ1, hℓ⟩ := hx _ hs
    -- the transversal is not vertical
    obtain ⟨a, b, hab⟩ : ∃ a b, ℓ {i, j, k} = graphLine a b := by
      refine (exists_eq_graphLine_or_verticalLine hℓ1).resolve_right ?_
      rintro ⟨c, hc⟩
      have h3 := (hℓ i hi).1
      have h4 := (hℓ j hj).1
      rw [hc, mem_verticalLine] at h3 h4
      exact hDij.2.2.2 _ (hxS _ hs i hi) _ (hxS _ hs j hj) (h3.trans h4.symm)
    have hmeets : ∀ l ∈ ({i, j, k} : Finset ι), Meets a b (S l) := fun l hl =>
      ⟨_, hxS _ hs l hl, mem_graphLine.1 (hab ▸ (hℓ l hl).1)⟩
    rcases meets_or_meets_or_meets (hSconv i) (hSconv j) (hSconv k) (hAB i j hDij) (hAB i k hDik)
      (hAB j k hDjk) (hmeets i hi) (hmeets j hj) (hmeets k hk) with h3 | h3 | h3
    · exact mem_biUnion.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, hDij⟩,
        mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, hik.symm, hjk.symm, h3⟩, rfl⟩⟩
    · exact mem_biUnion.2 ⟨(i, k), mem_filter.2 ⟨mem_univ _, hDik⟩,
        mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hij.symm, hjk, h3⟩, by
          ext l
          simp only [mem_insert, mem_singleton]
          tauto⟩⟩
    · exact mem_biUnion.2 ⟨(j, k), mem_filter.2 ⟨mem_univ _, hDjk⟩,
        mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hij, hik, h3⟩, by
          ext l
          simp only [mem_insert, mem_singleton]
          tauto⟩⟩
  -- the count
  have hQ : (#Q : ℝ) ≤ n * (n - 1) := by
    have h3 : #Q ≤ n * n - n := by
      rw [hndef, ← card_univ, ← offDiag_card]
      exact card_le_card fun e he => mem_offDiag.2
        ⟨mem_univ _, mem_univ _, (mem_filter.1 he).2.1⟩
    calc (#Q : ℝ) ≤ ((n * n - n : ℕ) : ℝ) := Nat.cast_le.2 h3
      _ = _ := by
        rw [Nat.cast_sub (Nat.le_mul_self n)]
        push_cast
        ring
  have hsum : (#𝒯 : ℝ) ≤ #G * (n - 2) + n * (n - 1) * (α / 12 * (n - 2)) := by
    have h3 : #𝒯 ≤ #G * (n - 2) + ∑ e ∈ Q, #(K e) := by
      refine (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
      · exact card_biUnion_le_card_mul _ _ _ hbad
      · exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    have h4 : (∑ e ∈ Q, #(K e) : ℝ) ≤ #Q * (α / 12 * (n - 2)) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hK
    have h5 : (0 : ℝ) ≤ α / 12 * (n - 2) := mul_nonneg (by positivity) (by linarith)
    calc (#𝒯 : ℝ) ≤ ((#G * (n - 2) + ∑ e ∈ Q, #(K e) : ℕ) : ℝ) := Nat.cast_le.2 h3
      _ = #G * (n - 2) + ∑ e ∈ Q, (#(K e) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sum]
        norm_num
      _ ≤ _ := add_le_add le_rfl (h4.trans (mul_le_mul_of_nonneg_right hQ h5))
  have h3 : (#G * (n - 2) : ℝ) < α / 6 * n.choose 2 * (n - 2) :=
    mul_lt_mul_of_pos_right hGcard (by linarith)
  rw [hP] at h3
  rw [hT] at h𝒯card
  nlinarith

/-- **The fractional Helly theorem for line transversals** (N. Alon, G. Kalai). Let `n ≥ 3` convex
sets in a real vector space of dimension two be given. If at least `α C(n, 3)` of the triples of
these sets are met by a line, `α > 0`, then some line meets at least `α n / 12` of the sets. -/
theorem exists_mul_card_le_ncard_transversals {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : finrank ℝ E = 2) {W : ι → Set E} (hW : ∀ i, Convex ℝ (W i)) (hn : 3 ≤ Fintype.card ι)
    {α : ℝ} (hα : 0 < α) (h : α * (Fintype.card ι).choose 3 ≤
      {s : Finset ι | #s = 3 ∧ (⋂ i ∈ s, hyperplaneTransversals (W i)).Nonempty}.ncard) :
    ∃ ℓ, α / 12 * Fintype.card ι ≤ {i | ℓ ∈ hyperplaneTransversals (W i)}.ncard := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let e : E ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [hE])
  obtain ⟨ℓ, hℓ⟩ := exists_line_prod (W := fun i => e '' W i)
    (fun i => (hW i).linear_image e.toLinearMap) hn hα (h.trans (Nat.cast_le.2 (by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro s ⟨hs, ℓ, hℓ⟩
      exact ⟨hs, _, Set.mem_iInter₂.2 fun i hi =>
        (map_mem_hyperplaneTransversals_iff e).2 (Set.mem_iInter₂.1 hℓ i hi)⟩)))
  obtain ⟨ℓ', rfl⟩ := exists_map_eq e ℓ
  exact ⟨ℓ', by simpa only [map_mem_hyperplaneTransversals_iff] using hℓ⟩

/-- **The fractional Helly property of line transversals**: the sets of the lines that meet a convex
set in the plane have the fractional Helly property `FH(3, α, α / 12)` for every `α > 0`. -/
theorem hasFractionalHelly_hyperplaneTransversals {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : finrank ℝ E = 2) {α : ℝ} (hα : 0 < α) :
    Piercing.HasFractionalHelly (hyperplaneTransversals '' {S : Set E | Convex ℝ S}) 3 α
      (α / 12) := by
  intro n U hU hn h
  choose W hW hWU using hU
  obtain rfl : (fun i => hyperplaneTransversals (W i)) = U := funext hWU
  simpa using exists_mul_card_le_ncard_transversals hE hW (by simpa using hn) hα (by simpa using h)

end TopComb.LineTransversals

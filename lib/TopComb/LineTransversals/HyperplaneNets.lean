module

public import TopComb.LineTransversals.HyperplaneTransversals
public import TopComb.Piercing.Duality
import TopComb.Cuttings.CuttingLemma
import TopComb.Cuttings.HyperplaneCuttings

/-!
# Weak nets of hyperplanes

Let `n` hyperplanes in a space of dimension `d` be given, with repetitions allowed, and let
`r > 0`. Then there are `O(r ^ d)` hyperplanes such that every connected set that meets more than
`n / r` of the given hyperplanes meets one of these `O(r ^ d)` hyperplanes. They are the hyperplanes
that contain the facets of the simplices of a `1 / r`-cutting: a connected set that misses all of
them lies in the interior of one simplex, or it misses all simplices.

* `TopComb.LineTransversals.exists_hyperplaneNet`: **weak nets of hyperplanes for connected sets**.
* `TopComb.LineTransversals.exists_hyperplaneNet_mass`: the same for probability weights on finitely
  many hyperplanes, with `O(1 / ε ^ d)` hyperplanes for the connected sets that are met by
  hyperplanes of total weight at least `ε`.
* `TopComb.LineTransversals.exists_hyperplanes_le_fractionalTransversalNumber`: for nonempty
  connected sets the least number of hyperplanes that meet all sets is `O(t ^ d)`, where `t` is the
  fractional transversal number for hyperplanes.

## References

* N. Alon, G. Kalai, *Bounding the piercing number*, Discrete Comput. Geom. 13 (1995), 245–256.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 10.6.3.
-/

public section

open Finset Module

universe u v

namespace TopComb.LineTransversals

open Cuttings Piercing

/-- The zero set of an affine form that is not constant is a hyperplane. -/
theorem exists_eq_setOf_eq_zero_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (g : E →ᵃ[ℝ] ℝ) (h : ∃ x, g x ≠ 0) {p : E} (hp : g p = 0) :
    ∃ H : AffineSubspace ℝ E, finrank ℝ H.direction + 1 = finrank ℝ E ∧
      (H : Set E) = {x | g x = 0} := by
  have hg : ∀ x, g x = g.linear (x - p) := fun x => by
    have := g.linear_apply_vsub x p
    rw [vsub_eq_sub, vsub_eq_sub, hp, sub_zero] at this
    exact this.symm
  have hne : g.linear ≠ 0 := by
    rintro h0
    obtain ⟨x, hx⟩ := h
    exact hx (by rw [hg, h0, LinearMap.zero_apply])
  refine ⟨AffineSubspace.mk' p (LinearMap.ker g.linear), ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    have h1 := LinearMap.finrank_range_add_finrank_ker g.linear
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, finrank_self] at h1
    omega
  · ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, ← hg]
    rfl

/-- **Weak nets of hyperplanes for connected sets.** For every `d` there is a number `K` such that
for every finite family of hyperplanes `H i`, `i ∈ V`, in a space of dimension `d`, repetitions
allowed, and for every `r > 0` there is a set of at most `K r ^ d` hyperplanes with the following
property: every connected set that meets more than `|V| / r` of the hyperplanes `H i` meets one of
its members. -/
theorem exists_hyperplaneNet (d : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = d → ∀ {ι : Type v} (H : ι → AffineSubspace ℝ E) (V : Finset ι),
        (∀ i ∈ V, (H i : Set E).Nonempty ∧ finrank ℝ (H i).direction + 1 = d) →
          ∀ r : ℝ, 0 < r → ∃ N : Finset (AffineSubspace ℝ E), (#N : ℝ) ≤ K * r ^ d ∧
            (∀ G ∈ N, finrank ℝ G.direction + 1 = d) ∧
              ∀ C : Set E, IsPreconnected C → ∀ I ⊆ V, (∀ i ∈ I, H i ∈ hyperplaneTransversals C) →
                (#V / r : ℝ) < #I → ∃ G ∈ N, G ∈ hyperplaneTransversals C := by
  classical
  obtain ⟨K, hK, h⟩ := exists_isCutting_affineSubspace.{u, v} d
  refine ⟨(d + 1) * K, by positivity, ?_⟩
  intro E _ _ _ hd ι H V hV r hr
  rcases lt_or_ge r 1 with hr1 | hr1
  · refine ⟨∅, by simpa using by positivity, by simp, fun C _ I hI _ hlt => ?_⟩
    have h1 : (#I : ℝ) ≤ #V := Nat.cast_le.2 (card_le_card hI)
    have h2 : (#V : ℝ) ≤ #V / r :=
      (le_div_iff₀ hr).2 (mul_le_of_le_one_right (by positivity) hr1.le)
    linarith
  obtain ⟨𝒞, h𝒞, hcard, -⟩ := h hd H V hV r hr1
  obtain ⟨s, hs, hs0, hsC⟩ := h𝒞.exists_sides_of_lt_card
  have h1 : ∀ g : E →ᵃ[ℝ] ℝ, ∃ G : AffineSubspace ℝ E, g ∈ s.filter (fun g => ∃ x, g x = 0) →
      finrank ℝ G.direction + 1 = d ∧ (G : Set E) = {x | g x = 0} := fun g => by
    by_cases hg : g ∈ s.filter fun g => ∃ x, g x = 0
    · obtain ⟨hgs, p, hp⟩ := mem_filter.1 hg
      obtain ⟨G, hG⟩ := exists_eq_setOf_eq_zero_of_mem g (hs0 g hgs) hp
      exact ⟨G, fun _ => hd ▸ hG⟩
    · exact ⟨⊤, fun h => absurd h hg⟩
  choose G hG using h1
  refine ⟨(s.filter fun g => ∃ x, g x = 0).image G, ?_, ?_, fun C hC I hI hIC hlt => ?_⟩
  · calc (#((s.filter fun g => ∃ x, g x = 0).image G) : ℝ) ≤ ((finrank ℝ E + 1) * #𝒞 : ℕ) :=
          Nat.cast_le.2 (card_image_le.trans ((card_filter_le _ _).trans hs))
      _ = (d + 1) * #𝒞 := by rw [hd]; push_cast; ring
      _ ≤ (d + 1) * (K * r ^ d) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = _ := by ring
  · rintro _ hG'
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hG'
    exact (hG g hg).1
  · obtain ⟨g, hg, x, hxC, hx⟩ := hsC C hC I hI (fun i hi => (hIC i hi).2) hlt
    have hg' : g ∈ s.filter fun g => ∃ x, g x = 0 := mem_filter.2 ⟨hg, x, hx⟩
    refine ⟨G g, mem_image_of_mem _ hg', ?_, x, ?_, hxC⟩
    · rw [hd]
      exact (hG g hg').1
    · rw [(hG g hg').2]
      exact hx

/-- **Weak nets of hyperplanes for weights.** For every `d` there is a number `K` such that for
finitely supported probability weights `w` on the hyperplanes of a space of dimension `d` and for
every `ε > 0` there is a set of at most `K / ε ^ d` hyperplanes with the following property: if the
hyperplanes that meet a connected set `C` have total weight at least `ε`, then `C` meets a member of
the set. -/
theorem exists_hyperplaneNet_mass (d : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = d → ∀ w : AffineSubspace ℝ E →₀ ℝ, 0 ≤ w → mass w Set.univ = 1 →
        ∀ ε : ℝ, 0 < ε → ∃ N : Finset (AffineSubspace ℝ E), (#N : ℝ) ≤ K / ε ^ d ∧
          (∀ G ∈ N, finrank ℝ G.direction + 1 = d) ∧
            ∀ C : Set E, IsPreconnected C → ε ≤ mass w (hyperplaneTransversals C) →
              ∃ G ∈ N, G ∈ hyperplaneTransversals C := by
  classical
  obtain ⟨K, hK, h⟩ := exists_hyperplaneNet.{u, u} d
  refine ⟨K * 2 ^ d, by positivity, ?_⟩
  intro E _ _ _ hd w hw hw1 ε hε
  set l : ℕ := Fintype.card w.support with hl
  obtain ⟨m, hm⟩ := exists_multiplicities (y := fun x : w.support => w x) (fun x => hw x) (l + 1)
  have hsum : ∑ x : w.support, w x = 1 := by
    rw [← hw1, mass_univ]
    exact sum_coe_sort _ _
  have h2 := (hm univ).2
  rw [hsum, mul_one] at h2
  let f : (Σ x : w.support, Fin (m x)) → AffineSubspace ℝ E := fun e => e.1
  obtain ⟨N, hN, hN1, hN2⟩ := h hd f
    {e | (f e : Set E).Nonempty ∧ finrank ℝ (f e).direction + 1 = d}
    (fun e he => (mem_filter.1 he).2) (2 / ε) (by positivity)
  refine ⟨N, hN.trans_eq ?_, hN1, fun C hC hCw => ?_⟩
  · rw [div_pow]
    ring
  refine hN2 C hC ({e | f e ∈ hyperplaneTransversals C} : Finset _) (fun e he => ?_)
    (fun e he => (mem_filter.1 he).2) ?_
  · have h3 := (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, h3.2.mono Set.inter_subset_left, h3.1.trans hd⟩
  · have h4 : (#{e : Σ x : w.support, Fin (m x) |
        (f e : Set E).Nonempty ∧ finrank ℝ (f e).direction + 1 = d} : ℝ) ≤ (l + 1 : ℕ) + l := by
      refine le_trans (Nat.cast_le.2 ((card_filter_le _ _).trans_eq ?_)) h2
      simp
    have h5 : ((l + 1 : ℕ) : ℝ) * ε ≤ #{e | f e ∈ hyperplaneTransversals C} := by
      have h6 : mass w (hyperplaneTransversals C) =
          ∑ x ∈ ({x | (x : AffineSubspace ℝ E) ∈ hyperplaneTransversals C} : Finset w.support),
            w x := by
        rw [mass, sum_filter, sum_filter, ← sum_coe_sort w.support]
      have h7 := card_filter_sigma m
        (fun x : w.support => (x : AffineSubspace ℝ E) ∈ hyperplaneTransversals C)
      change _ ≤ ((#{e : Σ x : w.support, Fin (m x) |
        (e.1 : AffineSubspace ℝ E) ∈ hyperplaneTransversals C} : ℕ) : ℝ)
      rw [h7]
      refine le_trans ?_ (hm _).1
      rw [← h6]
      exact mul_le_mul_of_nonneg_left hCw (Nat.cast_nonneg _)
    refine lt_of_lt_of_le ?_ h5
    rw [div_div_eq_mul_div, div_lt_iff₀ two_pos]
    refine (mul_le_mul_of_nonneg_right h4 hε.le).trans_lt ?_
    push_cast
    nlinarith

/-- **The transversal number for hyperplanes is bounded by a power of the fractional transversal
number.** For every `d` there is a number `K` such that for every finite family of nonempty
connected sets in a space of dimension `d ≥ 1` with fractional transversal number `t` for
hyperplanes there are at most `K t ^ d` hyperplanes such that every set is met by one of them. -/
theorem exists_hyperplanes_le_fractionalTransversalNumber {d : ℕ} (hd0 : 0 < d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
        finrank ℝ E = d → ∀ {ι : Type*} [Finite ι] {W : ι → Set E}, (∀ i, IsConnected (W i)) →
          ∃ N : Finset (AffineSubspace ℝ E),
            (#N : ℝ) ≤ K * fractionalTransversalNumber (fun i => hyperplaneTransversals (W i)) ^ d ∧
              (∀ G ∈ N, finrank ℝ G.direction + 1 = d) ∧
                ∀ i, ∃ G ∈ N, G ∈ hyperplaneTransversals (W i) := by
  classical
  obtain ⟨K, hK, h⟩ := exists_hyperplaneNet_mass.{u} d
  refine ⟨K, hK, ?_⟩
  intro E _ _ _ hd ι _ W hW
  have := Fintype.ofFinite ι
  obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching
    (U := fun i => hyperplaneTransversals (W i))
    (fun i => exists_mem_hyperplaneTransversals (by omega) (hW i).nonempty)
  have h1 : IsLeast {t | ∃ w : AffineSubspace ℝ E →₀ ℝ,
      IsFractionalTransversal (fun i => hyperplaneTransversals (W i)) w ∧ mass w Set.univ = t}
      (mass w Set.univ) := ⟨⟨w, hw, rfl⟩, by
    rintro _ ⟨w', hw', rfl⟩
    exact hwy.trans_le (hy.sum_le hw')⟩
  rw [fractionalTransversalNumber, h1.csInf_eq]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have := mass_nonneg hw.1 Set.univ
    exact ⟨∅, by simpa using by positivity, by simp, fun i => hι.elim i⟩
  set t := mass w Set.univ with ht
  have ht1 : 0 < t := by
    refine (zero_lt_one.trans_le (hw.2 i₀)).trans_le ?_
    rw [ht, mass_univ, mass]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw.1 x
  obtain ⟨N, hN, hN1, hN2⟩ := h hd (t⁻¹ • w) (smul_nonneg (inv_nonneg.2 ht1.le) hw.1)
    (by rw [mass_smul (inv_ne_zero ht1.ne'), ← ht, inv_mul_cancel₀ ht1.ne']) t⁻¹ (inv_pos.2 ht1)
  refine ⟨N, hN.trans_eq ?_, hN1, fun i => hN2 _ (hW i).isPreconnected ?_⟩
  · rw [inv_pow, div_inv_eq_mul]
  · rw [mass_smul (inv_ne_zero ht1.ne')]
    exact le_mul_of_one_le_right (inv_nonneg.2 ht1.le) (hw.2 i)

end TopComb.LineTransversals

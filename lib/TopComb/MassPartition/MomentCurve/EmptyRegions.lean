module

public import TopComb.MassPartition.Masses
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Point sets on the moment curve and the regions of an arrangement of hyperplanes

D. Avis, *Non-partitionable point sets*, Inform. Process. Lett. 19 (1984), 125–129, calls a set `S`
of `n` points in `ℝ^d` `α(n)`-partitionable if there are `d` hyperplanes with a common point that
divide `ℝ^d` into `2^d` open regions such that no `2^d - 1` regions together contain more than
`α(n)` points of `S` (`IsPartitionable`). For points on the moment curve `t ↦ (t, t², …, t^d)`:

* `card_regions_le`, `card_regions_le_of_even`: `k` hyperplanes have at most `k d + 1` open regions
  with a point of the curve from a given finite set, and at most `k d` if `d` is even;
* `le_card_empty_regions`: `d` hyperplanes leave at least `2^d - d² - 1` open regions empty (the
  Theorem of the paper, p. 126);
* `exists_few_regions`: at most `d² + 1` open regions contain all but at most `d²` of the points
  (the Corollary, p. 127);
* `IsPartitionable.card_le_add_sq`, `not_strictMono_of_isPartitionable`: for `d ≥ 5`, if every set
  of `n` points in `ℝ^d` is `α(n)`-partitionable, then `n - α(n) ≤ d²`;
* `isPartitionable_four`: in dimension four, every set of `n` points on the curve is
  `(n - ⌊n/16⌋)`-partitionable (Section 3); there are four hyperplanes with at least `⌊n/16⌋` points
  in each of the 16 open regions (`exists_four_hyperplanes`). They come from a Gray code of length
  16 in which every binary digit changes at most four times.

Also `exists_common_point`: hyperplanes for which all the open orthants are nonempty have a common
point.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped RealInnerProductSpace

namespace TopComb.MassPartition

open TopComb.Products

variable {d k : ℕ}

/-! ### The number of nonempty regions -/

/-- The open orthants of the hyperplanes `⟪uᵢ, y⟫ = aᵢ` that contain a point `γ(t)`, `t ∈ T`, of the
moment curve. -/
def curveRegions (u : Fin k → E d) (a : Fin k → ℝ) (T : Finset ℝ) : Finset (Fin k → ZMod 2) := by
  classical
  exact univ.filter fun β => ∃ t ∈ T, momentCurve d t ∈ affineOrthant u a β

theorem mem_curveRegions {u : Fin k → E d} {a : Fin k → ℝ} {T : Finset ℝ} {β : Fin k → ZMod 2} :
    β ∈ curveRegions u a T ↔ ∃ t ∈ T, momentCurve d t ∈ affineOrthant u a β := by
  classical
  simp [curveRegions]

theorem eq_of_rootsBelow_eq {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ i, x i ≠ 0)
    {s t : ℝ} {β γ : Fin k → ZMod 2} (hs : momentCurve d s ∈ orthant x β)
    (ht : momentCurve d t ∈ orthant x γ) (h : rootsBelow x s = rootsBelow x t) : β = γ := by
  by_contra hne
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact (rootsBelow_lt hx hst hs ht hne).ne h
  · refine hne (funext fun i => ?_)
    have h1 := hs i
    have h2 := ht i
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 (β i) with hb | hb <;> rcases h01 (γ i) with hc | hc <;>
      simp only [hb, hc, walshSign_zero, walshSign_one] at h1 h2 ⊢ <;> linarith
  · exact (rootsBelow_lt hx hst ht hs (Ne.symm hne)).ne h.symm

theorem hypPoint_ne_zero {u : E d} (hu : u ≠ 0) (a : ℝ) : hypPoint u a ≠ 0 := by
  intro h
  refine hu (PiLp.ext fun i => ?_)
  have := congrArg (fun p : EuclideanSpace ℝ (Fin (d + 1)) => p i.castSucc) h
  simpa [hypPoint] using this

/-- The regions with a point of the curve are counted by the number of the roots below it. -/
theorem card_regions_le_card_curveRoots {u : Fin k → E d} (hu : ∀ i, u i ≠ 0) (a : Fin k → ℝ)
    (T : Finset ℝ) :
    (curveRegions u a T).card ≤ (curveRoots fun i => hypPoint (u i) (a i)).card + 1 := by
  choose! t ht htβ using fun β (h : β ∈ curveRegions u a T) => mem_curveRegions.1 h
  rw [← card_range ((curveRoots fun i => hypPoint (u i) (a i)).card + 1)]
  refine card_le_card_of_injOn (fun β => rootsBelow (fun i => hypPoint (u i) (a i)) (t β))
    (fun β _ => ?_) fun β hβ γ hγ h => ?_
  · exact mem_coe.2 (mem_range.2 (Nat.lt_succ_iff.2 (card_filter_le _ _)))
  · refine eq_of_rootsBelow_eq (fun i => hypPoint_ne_zero (hu i) (a i)) ?_ ?_ h
    · rw [← affineOrthant_eq_orthant]
      exact htβ β hβ
    · rw [← affineOrthant_eq_orthant]
      exact htβ γ hγ

/-- `k` hyperplanes in `ℝ^d` have at most `k d + 1` open regions that contain a point of a given
finite set on the moment curve. -/
theorem card_regions_le {u : Fin k → E d} (hu : ∀ i, u i ≠ 0) (a : Fin k → ℝ) (T : Finset ℝ) :
    (curveRegions u a T).card ≤ k * d + 1 :=
  (card_regions_le_card_curveRoots hu a T).trans (Nat.succ_le_succ (card_curveRoots_le _))

/-- A polynomial of even degree with the full number of real roots has the same sign below and above
all its roots. -/
theorem eval_mul_eval_pos {P : ℝ[X]} (hP : P ≠ 0) (hroots : P.roots.card = P.natDegree)
    (heven : Even P.natDegree) {s t : ℝ} (hs : ∀ r ∈ P.roots, s < r) (ht : ∀ r ∈ P.roots, r < t) :
    0 < P.eval s * P.eval t := by
  have hev (w : ℝ) : P.eval w = P.leadingCoeff * (P.roots.map fun r => w - r).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hroots]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have h1 : (P.roots.map fun r => s - r).prod = (P.roots.map fun r => r - s).prod := by
    have := Multiset.prod_map_neg (P.roots.map fun r => r - s)
    rw [Multiset.map_map, Multiset.card_map, hroots, heven.neg_one_pow, one_mul] at this
    rw [← this]
    simp
  have h2 : 0 < (P.roots.map fun r => r - s).prod :=
    Multiset.prod_pos fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact sub_pos.2 (hs r hr)
  have h3 : 0 < (P.roots.map fun r => t - r).prod :=
    Multiset.prod_pos fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact sub_pos.2 (ht r hr)
  have h4 : 0 < P.leadingCoeff * P.leadingCoeff := mul_self_pos.2 (leadingCoeff_ne_zero.2 hP)
  rw [hev s, hev t, h1, mul_mul_mul_comm]
  exact mul_pos h4 (mul_pos h2 h3)

/-- For even `d ≥ 2`, `k ≥ 1` hyperplanes in `ℝ^d` have at most `k d` open regions that contain a
point of a given finite set on the moment curve: if there are `k d` crossings, then the regions
before the first and after the last crossing agree. -/
theorem card_regions_le_of_even (hd : Even d) (hd0 : d ≠ 0) (hk : k ≠ 0) {u : Fin k → E d}
    (hu : ∀ i, u i ≠ 0) (a : Fin k → ℝ) (T : Finset ℝ) : (curveRegions u a T).card ≤ k * d := by
  by_contra! hlt
  let x : Fin k → EuclideanSpace ℝ (Fin (d + 1)) := fun i => hypPoint (u i) (a i)
  have hx : ∀ i, x i ≠ 0 := fun i => hypPoint_ne_zero (hu i) (a i)
  have hR : (curveRoots x).card = k * d :=
    le_antisymm (card_curveRoots_le _) (by
      have := card_regions_le_card_curveRoots hu a T
      change _ ≤ (curveRoots x).card + 1 at this
      omega)
  choose! t ht htβ using fun β (h : β ∈ curveRegions u a T) => mem_curveRegions.1 h
  have hor (β) (h : β ∈ curveRegions u a T) : momentCurve d (t β) ∈ orthant x β := by
    rw [← affineOrthant_eq_orthant]
    exact htβ β h
  -- all numbers of roots below occur
  have himg : (curveRegions u a T).image (fun β => rootsBelow x (t β)) = range (k * d + 1) := by
    refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
    · obtain ⟨β, _, rfl⟩ := mem_image.1 hn
      rw [mem_range, Nat.lt_succ_iff, ← hR]
      exact card_filter_le _ _
    · rw [card_image_of_injOn fun β hβ γ hγ h => eq_of_rootsBelow_eq hx (hor β hβ) (hor γ hγ) h,
        card_range]
      exact hlt
  obtain ⟨β, hβ, hβ0⟩ := mem_image.1 (himg ▸ mem_range.2 (Nat.succ_pos (k * d)))
  obtain ⟨γ, hγ, hγ0⟩ := mem_image.1 (himg ▸ mem_range.2 (Nat.lt_succ_self (k * d)))
  have hbelow : ∀ z ∈ curveRoots x, t β ≤ z := fun z hz => not_lt.1 fun h =>
    absurd hβ0 (card_pos.2 ⟨z, mem_filter.2 ⟨hz, h⟩⟩).ne'
  have habove : ∀ z ∈ curveRoots x, z < t γ := by
    have h : (curveRoots x).filter (fun z => z < t γ) = curveRoots x :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hR]; exact hγ0.ge)
    exact fun z hz => (mem_filter.1 (h.ge hz)).2
  have hne : β ≠ γ := by
    rintro rfl
    have : k * d ≠ 0 := mul_ne_zero hk hd0
    exact this (hγ0.symm.trans hβ0)
  -- every polynomial has `d` real roots
  have hprod : ∏ i, hypPoly (x i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hypPoly_ne_zero (hx i)
  have hle (i) : (hypPoly (x i)).roots.card ≤ d := (card_roots' _).trans (natDegree_hypPoly_le _)
  have hcard : ∀ i, (hypPoly (x i)).roots.card = d := by
    have h1 : k * d ≤ ∑ i, (hypPoly (x i)).roots.card := by
      rw [← hR]
      refine (Multiset.toFinset_card_le _).trans_eq ?_
      rw [roots_prod _ _ hprod, Multiset.card_bind]
      rfl
    by_contra! hex
    obtain ⟨i, hi⟩ := hex
    have h2 : ∑ i, (hypPoly (x i)).roots.card < ∑ _i : Fin k, d :=
      sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ i, lt_of_le_of_ne (hle i) hi⟩
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hmem (i) {r : ℝ} (hr : r ∈ (hypPoly (x i)).roots) : r ∈ curveRoots x :=
    mem_curveRoots hx i (by rw [hypValue_momentCurve]; exact (mem_roots'.1 hr).2)
  refine hne (funext fun i => ?_)
  have hdeg : (hypPoly (x i)).natDegree = d :=
    le_antisymm (natDegree_hypPoly_le _) ((hcard i).symm.le.trans (card_roots' _))
  have h1 := hor β hβ i
  have h2 := hor γ hγ i
  rw [hypValue_momentCurve] at h1 h2
  have h3 := eval_mul_eval_pos (hypPoly_ne_zero (hx i)) ((hcard i).trans hdeg.symm)
    (hdeg.symm ▸ hd) (s := t β) (t := t γ)
    (fun r hr => lt_of_le_of_ne (hbelow r (hmem i hr)) fun he => by
      rw [he, (mem_roots'.1 hr).2, mul_zero] at h1
      exact lt_irrefl _ h1)
    (fun r hr => habove r (hmem i hr))
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 (β i) with hb | hb <;> rcases h01 (γ i) with hc | hc <;>
    simp only [hb, hc, walshSign_zero, walshSign_one] at h1 h2 ⊢ <;> nlinarith

/-- **Avis's theorem** (*Non-partitionable point sets* (1984), p. 126): for a finite set of points
on the moment curve in `ℝ^d`, any `d` hyperplanes leave at least `2^d - d² - 1` of the `2^d` open
regions empty. The hyperplanes need not have a common point. -/
theorem le_card_empty_regions {u : Fin d → E d} (hu : ∀ i, u i ≠ 0) (a : Fin d → ℝ) (T : Finset ℝ) :
    2 ^ d - d ^ 2 - 1 ≤ ((curveRegions u a T)ᶜ).card := by
  have h := card_regions_le hu a T
  rw [card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin, sq]
  omega

/-- **Avis's corollary** (*Non-partitionable point sets* (1984), p. 127): for a finite set of points
on the moment curve in `ℝ^d` and any `d` hyperplanes, at most `d² + 1` open regions together contain
all but at most `d²` of the points. -/
theorem exists_few_regions {u : Fin d → E d} (hu : ∀ i, u i ≠ 0) (a : Fin d → ℝ) (T : Finset ℝ) :
    ∃ B : Finset (Fin d → ZMod 2), B.card ≤ d ^ 2 + 1 ∧
      T.card - d ^ 2 ≤ {t | t ∈ T ∧ ∃ β ∈ B, momentCurve d t ∈ affineOrthant u a β}.ncard := by
  classical
  let x : Fin d → EuclideanSpace ℝ (Fin (d + 1)) := fun i => hypPoint (u i) (a i)
  refine ⟨curveRegions u a T, (card_regions_le hu a T).trans_eq (by rw [sq]), ?_⟩
  have hsub : ((T \ curveRoots x : Finset ℝ) : Set ℝ) ⊆
      {t | t ∈ T ∧ ∃ β ∈ curveRegions u a T, momentCurve d t ∈ affineOrthant u a β} := by
    intro t ht
    obtain ⟨htT, htR⟩ := mem_sdiff.1 (mem_coe.1 ht)
    have hne (i) : hypValue (x i) (momentCurve d t) ≠ 0 := fun h0 =>
      htR (mem_curveRoots (fun i => hypPoint_ne_zero (hu i) (a i)) i h0)
    have hor : momentCurve d t ∈
        affineOrthant u a fun i => if 0 < hypValue (x i) (momentCurve d t) then 0 else 1 := by
      intro i
      rw [← hypValue_hypPoint]
      dsimp only
      split_ifs with h
      · simpa [walshSign_zero] using h
      · have := lt_of_le_of_ne (not_lt.1 h) (hne i)
        simpa [walshSign_one] using this
    exact ⟨htT, _, mem_curveRegions.2 ⟨t, htT, hor⟩, hor⟩
  calc T.card - d ^ 2 ≤ T.card - (curveRoots x).card :=
        Nat.sub_le_sub_left ((card_curveRoots_le x).trans_eq (sq d).symm) _
    _ ≤ (T \ curveRoots x).card := le_card_sdiff _ _
    _ = ((T \ curveRoots x : Finset ℝ) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (T.finite_toSet.subset fun t ht => ht.1)

/-! ### Partitionable sets -/

/-- A finite set `S` of points of `ℝ^d` is *partitionable* with the bound `r` if there are `d`
hyperplanes `⟪uᵢ, y⟫ = aᵢ` with a common point that divide `ℝ^d` into `2^d` open regions, no
`2^d - 1` of which together contain more than `r` points of `S`. For `r = α(n)` and `n` points this
is the `α(n)`-partitionability of D. Avis, *Non-partitionable point sets* (1984). -/
def IsPartitionable (S : Finset (E d)) (r : ℕ) : Prop :=
  ∃ (u : Fin d → E d) (a : Fin d → ℝ), (∃ p, ∀ i, ⟪u i, p⟫ = a i) ∧
    (∀ β, (affineOrthant u a β).Nonempty) ∧
    ∀ β₀, {y | y ∈ S ∧ ∃ β, β ≠ β₀ ∧ y ∈ affineOrthant u a β}.ncard ≤ r

theorem ne_zero_of_forall_nonempty {u : Fin k → E d} {a : Fin k → ℝ}
    (h : ∀ β, (affineOrthant u a β).Nonempty) (i : Fin k) : u i ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := h fun _ => 0
  obtain ⟨z, hz⟩ := h fun _ => 1
  have h1 := hy i
  have h2 := hz i
  simp only [h0, inner_zero_left, walshSign_zero, walshSign_one] at h1 h2
  linarith

/-- For `d ≥ 5`, a set of `n` points on the moment curve in `ℝ^d` is `r`-partitionable only if
`n ≤ r + d²`. -/
theorem IsPartitionable.card_le_add_sq (hd : 5 ≤ d) {T : Finset ℝ} {r : ℕ}
    (h : IsPartitionable (T.map ⟨momentCurve d, momentCurve_injective (by omega)⟩) r) :
    T.card ≤ r + d ^ 2 := by
  obtain ⟨u, a, -, hne, hr⟩ := h
  have hu := ne_zero_of_forall_nonempty hne
  -- a region without points
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ ∉ curveRegions u a T := by
    have h1 := le_card_empty_regions hu a T
    have h2 : ∀ d, 5 ≤ d → d ^ 2 + 1 < 2 ^ d := fun d hd => by
      induction d, hd using Nat.le_induction with
      | base => norm_num
      | succ d hd ih => rw [pow_succ 2 d]; nlinarith
    have h3 := h2 d hd
    obtain ⟨β₀, h⟩ := card_pos.1 ((by omega : 0 < 2 ^ d - d ^ 2 - 1).trans_le h1)
    exact ⟨β₀, mem_compl.1 h⟩
  obtain ⟨B, -, hB⟩ := exists_few_regions hu a T
  have hinj := momentCurve_injective (d := d) (by omega)
  have hle : {t | t ∈ T ∧ ∃ β ∈ B, momentCurve d t ∈ affineOrthant u a β}.ncard ≤ r := by
    refine le_trans ?_ (hr β₀)
    rw [← Set.ncard_image_of_injective _ hinj]
    refine Set.ncard_le_ncard ?_ ((finite_toSet _).subset fun y hy => mem_coe.2 hy.1)
    rintro _ ⟨t, ⟨ht, β, -, hβ⟩, rfl⟩
    refine ⟨mem_map.2 ⟨t, ht, rfl⟩, β, ?_, hβ⟩
    rintro rfl
    exact hβ₀ (mem_curveRegions.2 ⟨t, ht, hβ⟩)
  omega

/-- **There are non-partitionable sets in dimension `d ≥ 5`** (D. Avis, *Non-partitionable point
sets* (1984)): if `α` is a function such that every finite set `S` of points of `ℝ^d` is
`α(|S|)`-partitionable, then `n - α(n) ≤ d²` for all `n`, so `n - α(n)` is not increasing. -/
theorem not_strictMono_of_isPartitionable (hd : 5 ≤ d) {α : ℕ → ℕ}
    (h : ∀ S : Finset (E d), IsPartitionable S (α S.card)) :
    (∀ n, n ≤ α n + d ^ 2) ∧ ¬ StrictMono fun n : ℕ => (n : ℤ) - α n := by
  have hn (n : ℕ) : n ≤ α n + d ^ 2 := by
    let T : Finset ℝ := (range n).map ⟨((↑) : ℕ → ℝ), Nat.cast_injective⟩
    have hT : T.card = n := by simp [T]
    have h1 := h (T.map ⟨momentCurve d, momentCurve_injective (by omega)⟩)
    rw [card_map, hT] at h1
    simpa [hT] using h1.card_le_add_sq hd
  refine ⟨hn, fun hmono => ?_⟩
  have h1 (n : ℕ) : (n : ℤ) - α 0 ≤ n - α n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : (n : ℤ) - α n < (n + 1 : ℕ) - α (n + 1) := hmono n.lt_succ_self
      omega
  have h2 := h1 (α 0 + d ^ 2 + 1)
  have h3 := hn (α 0 + d ^ 2 + 1)
  omega

/-! ### Dimension four -/

/-- If all `2^k` open orthants of `k` hyperplanes are nonempty, then the hyperplanes have a common
point. -/
theorem exists_common_point {u : Fin k → E d} {a : Fin k → ℝ}
    (h : ∀ β, (affineOrthant u a β).Nonempty) : ∃ p, ∀ i, ⟪u i, p⟫ = a i := by
  let L : E d →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun i => (innerSL ℝ (u i)).toLinearMap
  have hL (y) (i) : L y i = ⟪u i, y⟫ := rfl
  have htop : LinearMap.range L = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    -- the coefficients of the functional
    let c (i : Fin k) : ℝ := f (Pi.single i 1)
    have hfc (v : Fin k → ℝ) : f v = ∑ i, v i * c i := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h0
      exact hf (LinearMap.ext fun v => by rw [hfc]; simp [h0])
    have hzero (y : E d) : ∑ i, ⟪u i, y⟫ * c i = 0 := by
      exact (hfc (L y)).symm.trans (hker ⟨y, rfl⟩)
    -- a region on which all terms have a prescribed sign
    have hsign (ε : ZMod 2) : ∃ y, 0 < ∑ i, walshSign ε * ((⟪u i, y⟫ - a i) * c i) := by
      obtain ⟨y, hy⟩ := h fun i => ε + if 0 ≤ c i then 0 else 1
      have hterm (i) : 0 ≤ walshSign ε * ((⟪u i, y⟫ - a i) * c i) ∧
          (c i ≠ 0 → 0 < walshSign ε * ((⟪u i, y⟫ - a i) * c i)) := by
        have h1 := hy i
        dsimp only at h1
        rw [walshSign_add] at h1
        split_ifs at h1 with hc
        · rw [walshSign_zero, mul_one] at h1
          have h2 : walshSign ε * ((⟪u i, y⟫ - a i) * c i) =
            (walshSign ε * (⟪u i, y⟫ - a i)) * c i := by ring
          rw [h2]
          exact ⟨mul_nonneg h1.le hc, fun h0 => mul_pos h1 (lt_of_le_of_ne hc h0.symm)⟩
        · rw [walshSign_one] at h1
          have h2 : walshSign ε * ((⟪u i, y⟫ - a i) * c i) =
            (walshSign ε * -1 * (⟪u i, y⟫ - a i)) * -c i := by ring
          rw [h2]
          have h3 := mul_pos h1 (neg_pos.2 (not_le.1 hc))
          exact ⟨h3.le, fun _ => h3⟩
      exact ⟨y, sum_pos' (fun i _ => (hterm i).1) ⟨i₀, mem_univ _, (hterm i₀).2 hi₀⟩⟩
    obtain ⟨y, hy⟩ := hsign 0
    obtain ⟨z, hz⟩ := hsign 1
    rw [← mul_sum, walshSign_zero] at hy
    rw [← mul_sum, walshSign_one] at hz
    simp only [sub_mul, sum_sub_distrib, hzero] at hy hz
    linarith
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.1 htop a
  exact ⟨p, fun i => by rw [← hL, hp]⟩

/-- A polynomial of degree at most `d` is an affine function along the moment curve in `ℝ^d`. -/
theorem exists_forall_eval_eq {P : ℝ[X]} (hP : P.natDegree ≤ d) :
    ∃ (u : E d) (a : ℝ), ∀ t, ⟪u, momentCurve d t⟫ - a = P.eval t := by
  refine ⟨WithLp.toLp 2 fun i => P.coeff (i.val + 1), -P.coeff 0, fun t => ?_⟩
  rw [← eval_curvePoly]
  congr 1
  ext n
  rcases n with _ | n
  · rw [coeff_curvePoly_zero, neg_neg]
  · by_cases hn : n < d
    · exact coeff_curvePoly_succ (WithLp.toLp 2 fun i : Fin d => P.coeff (i.val + 1)) _ ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_curvePoly_le _ _).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega))]

/-- A finite set of at least `(N + 1) m` real numbers is cut by `N` numbers into `N + 1` parts with
at least `m` elements each. -/
theorem exists_thresholds (N : ℕ) {m : ℕ} {T : Finset ℝ} (hT : (N + 1) * m ≤ T.card) :
    ∃ c : Fin N → ℝ, StrictMono c ∧ ∀ j : ℕ, j ≤ N →
      m ≤ (T.filter fun t => (∀ l, l.val < j → c l < t) ∧ ∀ l, j ≤ l.val → t < c l).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun l => l.val, fun l l' h => Nat.cast_lt.2 (Fin.lt_def.1 h), fun _ _ => Nat.zero_le _⟩
  let e := T.orderEmbOfFin rfl
  have hidx {l : ℕ} (hl : l < N) : (l + 1) * m < T.card :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hm) hT
  let c : Fin N → ℝ := fun l =>
    (e ⟨(l.val + 1) * m - 1, by have := hidx l.isLt; omega⟩ + e ⟨(l.val + 1) * m, hidx l.isLt⟩) / 2
  have hstep (l : Fin N) : e ⟨(l.val + 1) * m - 1, by have := hidx l.isLt; omega⟩ <
      e ⟨(l.val + 1) * m, hidx l.isLt⟩ := by
    have : 0 < (l.val + 1) * m := Nat.mul_pos (Nat.succ_pos _) hm
    exact e.strictMono (Fin.lt_def.2 (by dsimp only; omega))
  -- the position of the elements with respect to `c`
  have hlow (l : Fin N) (i : Fin T.card) (hi : i.val < (l.val + 1) * m) : e i < c l := by
    have h1 : e i ≤ e ⟨(l.val + 1) * m - 1, by have := hidx l.isLt; omega⟩ :=
      e.monotone (Fin.le_def.2 (by dsimp only; omega))
    have := hstep l
    simp only [c]
    linarith
  have hhigh (l : Fin N) (i : Fin T.card) (hi : (l.val + 1) * m ≤ i.val) : c l < e i := by
    have h1 : e ⟨(l.val + 1) * m, hidx l.isLt⟩ ≤ e i := e.monotone (Fin.le_def.2 hi)
    have := hstep l
    simp only [c]
    linarith
  refine ⟨c, fun l l' h => ?_, fun j hj => ?_⟩
  · exact (hlow l' ⟨(l.val + 1) * m, hidx l.isLt⟩
      (Nat.mul_lt_mul_of_pos_right (by have := Fin.lt_def.1 h; omega) hm)).trans' (by
        have := hstep l
        simp only [c]
        linarith)
  · have hb (i : Fin m) : j * m + i.val < T.card := by
      have h1 : j * m + m ≤ (N + 1) * m := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right m (by omega)
      omega
    let f : Fin m → ℝ := fun i => e ⟨j * m + i.val, hb i⟩
    have hf : Function.Injective f := fun i i' h => by
      have := congrArg Fin.val (e.injective h)
      dsimp only at this
      exact Fin.ext (by omega)
    calc m = (univ.image f).card := by
          rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card fun t ht => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 ht
        refine mem_filter.2
          ⟨orderEmbOfFin_mem _ _ _, fun l hl => hhigh l _ ?_, fun l hl => hlow l _ ?_⟩
        · exact (Nat.mul_le_mul_right m hl).trans (Nat.le_add_right _ _)
        · calc j * m + i.val < j * m + m := by omega
            _ = (j + 1) * m := by ring
            _ ≤ (l.val + 1) * m := Nat.mul_le_mul_right m (by omega)

/-- The binary digit that changes at each of the 15 steps of a Gray code of length 16. Every digit
changes at most four times. -/
def grayFlip : Fin 15 → Fin 4 := ![0, 1, 0, 2, 0, 3, 2, 1, 2, 3, 0, 3, 1, 2, 1]

/-- The word of the Gray code after `j` steps: the digits are the parities of the numbers of the
later changes. -/
def grayWord (j : Fin 16) (i : Fin 4) : ZMod 2 :=
  ∑ l ∈ univ.filter (fun l => grayFlip l = i), if j.val ≤ l.val then 1 else 0

theorem grayWord_surjective : Function.Surjective grayWord := by
  decide +kernel

/-- **Partitions in dimension four** (D. Avis, *Non-partitionable point sets* (1984), Section 3).
For `n` points on the moment curve in `ℝ⁴` there are four hyperplanes with a common point such that
each of the 16 open regions contains at least `⌊n / 16⌋` of the points. -/
theorem exists_four_hyperplanes (T : Finset ℝ) :
    ∃ (u : Fin 4 → E 4) (a : Fin 4 → ℝ), (∃ p, ∀ i, ⟪u i, p⟫ = a i) ∧
      (∀ β, (affineOrthant u a β).Nonempty) ∧
      ∀ β, T.card / 16 ≤ {t | t ∈ T ∧ momentCurve 4 t ∈ affineOrthant u a β}.ncard := by
  obtain ⟨c, hc, hcT⟩ := exists_thresholds 15 (m := T.card / 16) (T := T) (by omega)
  let P : Fin 4 → ℝ[X] := fun i => ∏ l ∈ univ.filter (fun l => grayFlip l = i), (X - C (c l))
  have hP (i) : (P i).natDegree ≤ 4 := by
    rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    revert i
    decide +kernel
  choose u a hua using fun i => exists_forall_eval_eq (hP i)
  -- the region of the points between two consecutive thresholds
  have hreg (j : Fin 16) (t : ℝ) (h1 : ∀ l, l.val < j.val → c l < t)
      (h2 : ∀ l, j.val ≤ l.val → t < c l) : momentCurve 4 t ∈ affineOrthant u a (grayWord j) := by
    intro i
    rw [hua, grayWord, walshSign_sum, eval_prod, ← prod_mul_distrib]
    refine prod_pos fun l _ => ?_
    rw [eval_sub, eval_X, eval_C]
    split_ifs with hl
    · rw [walshSign_one]
      linarith [h2 l hl]
    · rw [walshSign_zero]
      linarith [h1 l (not_le.1 hl)]
  have hne : ∀ β, (affineOrthant u a β).Nonempty := by
    -- the thresholds cut a set of 16 numbers
    intro β
    obtain ⟨j, rfl⟩ := grayWord_surjective β
    obtain ⟨t, ht1, ht2⟩ : ∃ t, (∀ l, l.val < j.val → c l < t) ∧ ∀ l, j.val ≤ l.val → t < c l := by
      by_cases h0 : j.val = 0
      · exact ⟨c 0 - 1, fun l hl => by omega,
          fun l _ => by have := hc.monotone (Fin.zero_le l); linarith⟩
      · by_cases h15 : j.val = 15
        · exact ⟨c (Fin.last 14) + 1,
            fun l _ => by have := hc.monotone (Fin.le_last l); linarith, fun l hl => by omega⟩
        · have hlt : c ⟨j.val - 1, by omega⟩ < c ⟨j.val, by omega⟩ :=
            hc (Fin.lt_def.2 (by dsimp only; omega))
          obtain ⟨t, h1, h2⟩ := exists_between hlt
          exact ⟨t, fun l hl => (hc.monotone (Fin.le_def.2 (by dsimp only; omega))).trans_lt h1,
            fun l hl => h2.trans_le (hc.monotone (Fin.le_def.2 hl))⟩
    exact ⟨_, hreg j t ht1 ht2⟩
  refine ⟨u, a, exists_common_point hne, hne, fun β => ?_⟩
  obtain ⟨j, rfl⟩ := grayWord_surjective β
  refine (hcT j.val (by omega)).trans ?_
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun t ht => ?_) (T.finite_toSet.subset fun t ht => ht.1)
  obtain ⟨ht, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
  exact ⟨ht, hreg j t h1 h2⟩

theorem disjoint_affineOrthant {u : Fin k → E d} {a : Fin k → ℝ} {β γ : Fin k → ZMod 2} {y : E d}
    (h1 : y ∈ affineOrthant u a β) (h2 : y ∈ affineOrthant u a γ) : β = γ := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  funext i
  have h3 := h1 i
  have h4 := h2 i
  rcases h01 (β i) with hb | hb <;> rcases h01 (γ i) with hc | hc <;>
    simp only [hb, hc, walshSign_zero, walshSign_one] at h3 h4 ⊢ <;> linarith

/-- In dimension four every set of `n` points on the moment curve is
`(n - ⌊n / 16⌋)`-partitionable (D. Avis, *Non-partitionable point sets* (1984), Section 3). -/
theorem isPartitionable_four (T : Finset ℝ) :
    IsPartitionable (T.map ⟨momentCurve 4, momentCurve_injective (by omega)⟩)
      (T.card - T.card / 16) := by
  obtain ⟨u, a, hp, hne, hT⟩ := exists_four_hyperplanes T
  refine ⟨u, a, hp, hne, fun β₀ => ?_⟩
  have hinj := momentCurve_injective (d := 4) (by omega)
  let A : Set ℝ := {t | t ∈ T ∧ momentCurve 4 t ∈ affineOrthant u a β₀}
  have hA : A ⊆ T := fun t ht => ht.1
  have h1 : ((T : Set ℝ) \ A).ncard = T.card - A.ncard := by
    rw [Set.ncard_sdiff hA (T.finite_toSet.subset hA), Set.ncard_coe_finset]
  refine le_trans ?_ (h1.le.trans (Nat.sub_le_sub_left (hT β₀) _))
  rw [← Set.ncard_image_of_injective ((T : Set ℝ) \ A) hinj]
  refine Set.ncard_le_ncard ?_ ((T.finite_toSet.subset Set.sdiff_subset).image _)
  rintro y ⟨hy, β, hβ, hyβ⟩
  obtain ⟨t, ht, rfl⟩ := mem_map.1 hy
  exact ⟨t, ⟨ht, fun h => hβ (disjoint_affineOrthant hyβ h.2)⟩, rfl⟩

end TopComb.MassPartition

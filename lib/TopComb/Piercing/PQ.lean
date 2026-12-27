module

public import Mathlib.Combinatorics.Compactness
public import Mathlib.Combinatorics.Pigeonhole
public import TopComb.Leray.FractionalHelly
public import TopComb.Piercing.WeakNets

@[expose] public section

/-!
# The (p, q)-theorem

A family of sets has the *`(p, q)`-property* if among any `p` members some `q` members have a common
point. By the theorem of N. Alon and D. J. Kleitman, conjectured by H. Hadwiger and H. Debrunner,
for `p ≥ q ≥ d + 1` every finite family of nonempty convex sets in a real vector space of dimension
`d` with the `(p, q)`-property is pierced by a set of points whose number depends only on `p` and
`d`. For `p = q = d + 1` this is a weak form of Helly's theorem.

* `TopComb.Piercing.HasPQProperty`: the `(p, q)`-property.
* `TopComb.Piercing.exists_piercing_of_hasPQProperty`: **the (p, q)-theorem** for finite families of
  nonempty convex sets, with the number `TopComb.Piercing.pqBound d p` of points.
* `TopComb.Piercing.exists_piercing_of_hasPQProperty_of_isCompact`: the theorem for arbitrary
  families of nonempty compact convex sets.
* `TopComb.Piercing.exists_piercing_of_forall_exists_piercing`: the consequence for families such
  that any `p` members are pierced by fewer than `p / d` points.
* `TopComb.Piercing.exists_forall_le_load_of_hasPQProperty`: the fractional version; for all
  probability weights on the sets some point lies in sets of total weight at least
  `1 / ((d + 1) C(d (p - 1) + 1, d + 1))`.

## The proof

It is the proof of Alon and Kleitman. Repeat each set according to its weight. Among
`d (p - 1) + 1` members of the new family there are `d + 1` copies of one set or `p` different sets,
so some `d + 1` of them have a common point. By double counting, a positive fraction of the families
of `d + 1` members have a common point, and the fractional Helly theorem gives a point in sets of
large total weight. By the duality in `TopComb.Piercing.Duality` there are probability weights on
the points for which every set has at least a fixed weight `β`, and a weak `β`-net pierces all sets.

## References

* N. Alon, D. J. Kleitman, *Piercing convex sets and the Hadwiger–Debrunner (p, q)-problem*,
  Adv. Math. 96 (1992), 103–112.
* N. Alon, D. J. Kleitman, *Piercing convex sets*, Bull. Amer. Math. Soc. 27 (1992), 252–256,
  arXiv:math/9210213.
* H. Hadwiger, H. Debrunner, *Über eine Variante zum Hellyschen Satz*, Arch. Math. 8 (1957),
  309–313.
-/

noncomputable section

open Finset Module

namespace TopComb.Piercing

/-- **The `(p, q)`-property** of a family of sets: among any `p` members of the family there are `q`
members with a common point. -/
def HasPQProperty {ι X : Type*} (p q : ℕ) (U : ι → Set X) : Prop :=
  ∀ s : Finset ι, #s = p → ∃ t ⊆ s, #t = q ∧ (⋂ i ∈ t, U i).Nonempty

theorem HasPQProperty.mono {ι X : Type*} {p q q' : ℕ} {U : ι → Set X} (h : HasPQProperty p q U)
    (hq : q' ≤ q) : HasPQProperty p q' U := fun s hs => by
  obtain ⟨t, hts, ht, x, hx⟩ := h s hs
  obtain ⟨t', ht', hc⟩ := exists_subset_card_eq (hq.trans_eq ht.symm)
  exact ⟨t', ht'.trans hts, hc, x, Set.biInter_subset_biInter_left (fun i hi => ht' hi) hx⟩

theorem HasPQProperty.comp {ι κ X : Type*} {p q : ℕ} {U : ι → Set X} (h : HasPQProperty p q U)
    {f : κ → ι} (hf : Function.Injective f) : HasPQProperty p q (U ∘ f) := fun s hs => by
  classical
  obtain ⟨t, hts, ht, x, hx⟩ := h (s.map ⟨f, hf⟩) (by rw [card_map, hs])
  obtain ⟨t', ht', rfl⟩ := subset_map_iff.1 hts
  refine ⟨t', ht', by rwa [card_map] at ht, x, Set.mem_iInter₂.2 fun k hk => ?_⟩
  exact Set.mem_iInter₂.1 hx (f k) (mem_map_of_mem ⟨f, hf⟩ hk)

/-! ### Many intersecting subfamilies -/

/-- **Many intersecting subfamilies.** If among any `P` members of a family of `n ≥ P` sets some `k`
members have a common point, then at least `C(n, k) / C(P, k)` of the subfamilies of `k` sets have a
common point. -/
theorem HasPQProperty.choose_le {κ X : Type*} [Fintype κ] {P k : ℕ} {W : κ → Set X}
    (h : HasPQProperty P k W) (hP : P ≤ Fintype.card κ) :
    (Fintype.card κ).choose k ≤
      {s : Finset κ | #s = k ∧ (⋂ i ∈ s, W i).Nonempty}.ncard * P.choose k := by
  classical
  set n := Fintype.card κ with hn
  set G : Finset (Finset κ) := {s | #s = k ∧ (⋂ i ∈ s, W i).Nonempty} with hG
  have hGc : {s : Finset κ | #s = k ∧ (⋂ i ∈ s, W i).Nonempty}.ncard = #G := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp [hG]
  rw [hGc]
  have hkP : k ≤ P := by
    obtain ⟨s, hs⟩ := exists_subset_card_eq (s := (univ : Finset κ)) (n := P) (by simpa using hP)
    obtain ⟨t, hts, ht, -⟩ := h s hs.2
    rw [← ht, ← hs.2]
    exact card_le_card hts
  have h1 : #(univ.powersetCard P : Finset (Finset κ)) * 1 ≤ #G * (n - k).choose (P - k) := by
    refine card_mul_le_card_mul (fun s T => T ⊆ s) (fun s hs => ?_) fun T hT => ?_
    · obtain ⟨t, hts, ht, hne⟩ := h s (mem_powersetCard.1 hs).2
      exact card_pos.2 ⟨t, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ht, hne⟩, hts⟩⟩
    · have hTk : #T = k := (mem_filter.1 hT).2.1
      have h2 : #(univ \ T) = n - k := by rw [card_sdiff_of_subset (subset_univ T), hTk, card_univ]
      rw [← h2, ← card_powersetCard]
      refine card_le_card_of_injOn (· \ T) (fun s hs => ?_) fun s hs s' hs' hss => ?_
      · obtain ⟨hs, hTs⟩ := mem_filter.1 hs
        refine mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ s) subset_rfl, ?_⟩
        rw [card_sdiff_of_subset hTs, (mem_powersetCard.1 hs).2, hTk]
      · rw [← sdiff_union_of_subset (mem_filter.1 hs).2,
          ← sdiff_union_of_subset (mem_filter.1 hs').2]
        exact congrArg (· ∪ T) hss
  rw [mul_one, card_powersetCard, card_univ, ← hn] at h1
  have h2 := Nat.choose_mul (n := n) hkP
  have h3 : 0 < (n - k).choose (P - k) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ h3
  calc n.choose k * (n - k).choose (P - k) = n.choose P * P.choose k := h2.symm
    _ ≤ #G * (n - k).choose (P - k) * P.choose k := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

/-- **Repeated members.** If a family of nonempty sets has the `(p, k + 1)`-property and members may
be repeated, then the family with repetitions has the `(k (p - 1) + 1, k + 1)`-property. -/
theorem HasPQProperty.sigma {ι X : Type*} {p k : ℕ} {U : ι → Set X} (h : HasPQProperty p (k + 1) U)
    (hU : ∀ i, (U i).Nonempty) (m : ι → ℕ) :
    HasPQProperty (k * (p - 1) + 1) (k + 1) fun e : Σ i, Fin (m i) => U e.1 := fun s hs => by
  classical
  rcases le_or_gt p #(s.image Sigma.fst) with hp | hp
  · -- `p` different sets
    obtain ⟨s', hs', hc⟩ := exists_subset_card_eq hp
    obtain ⟨t, hts, ht, x, hx⟩ := h s' hc
    have hlift : ∀ i : t, ∃ e ∈ s, e.1 = i := fun i => mem_image.1 (hs' (hts i.2))
    choose g hg hg1 using hlift
    refine ⟨univ.image g, image_subset_iff.2 fun i _ => hg i, ?_, x,
      Set.mem_iInter₂.2 fun e he => ?_⟩
    · rw [card_image_of_injective, card_univ, Fintype.card_coe, ht]
      intro i j hij
      exact Subtype.ext (by rw [← hg1 i, ← hg1 j, hij])
    · obtain ⟨i, -, rfl⟩ := mem_image.1 he
      simp only [hg1 i]
      exact Set.mem_iInter₂.1 hx i i.2
  · -- `k + 1` copies of one set
    obtain ⟨i, -, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := k)
      (fun e (he : e ∈ s) => mem_image_of_mem Sigma.fst he) (by
        have : #(s.image Sigma.fst) * k ≤ (p - 1) * k := Nat.mul_le_mul_right _ (by omega)
        rw [hs, mul_comm k]
        omega)
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hi)
    obtain ⟨x, hx⟩ := hU i
    refine ⟨t, ht.trans (filter_subset _ _), hc, x, Set.mem_iInter₂.2 fun e he => ?_⟩
    simp only [(mem_filter.1 (ht he)).2]
    exact hx

/-! ### The theorem of Alon and Kleitman -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **The fractional version of the (p, q)-theorem**: let `U i` be a finite family of nonempty
convex sets in a real vector space of dimension `d` such that among any `p` members some `d + 1`
members have a common point. For all probability weights on the family there is a point that lies in
members of total weight at least `1 / ((d + 1) C(d (p - 1) + 1, d + 1))`. -/
theorem exists_forall_le_load_of_hasPQProperty {ι : Type*} [Fintype ι] {U : ι → Set E}
    (hU : ∀ i, Convex ℝ (U i)) (hne : ∀ i, (U i).Nonempty) {p : ℕ} (hp : finrank ℝ E + 1 ≤ p)
    (h : HasPQProperty p (finrank ℝ E + 1) U) {y : ι → ℝ} (hy : y ∈ probVectors ι) :
    ∃ x, 1 / ((finrank ℝ E + 1) *
      ((finrank ℝ E * (p - 1) + 1).choose (finrank ℝ E + 1) : ℝ)) ≤ load U y x := by
  classical
  set d := finrank ℝ E with hd
  set P := d * (p - 1) + 1 with hPdef
  have hdP : d + 1 ≤ P := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [hPdef, h0]
    · have : d * 1 ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
      omega
  have hC : (0 : ℝ) < P.choose (d + 1) := by exact_mod_cast Nat.choose_pos hdP
  set β : ℝ := 1 / ((d + 1) * P.choose (d + 1)) with hβ
  -- the statement up to an error of `|ι| / M`
  have key : ∀ M : ℕ, P ≤ M → ∃ x, β * M ≤ M * load U y x + Fintype.card ι := by
    intro M hM
    obtain ⟨m, hm⟩ := exists_multiplicities hy.1 M
    have hcard : Fintype.card (Σ i, Fin (m i)) = ∑ i, m i := by simp
    have h1 := (hm univ).1
    rw [hy.2, mul_one, ← hcard] at h1
    have h1' : M ≤ Fintype.card (Σ i, Fin (m i)) := by exact_mod_cast h1
    have h2 := (h.sigma hne m).choose_le (hM.trans h1')
    obtain ⟨x, hx⟩ := Leray.exists_div_mul_le_ncard_of_convex
      (U := fun e : Σ i, Fin (m i) => U e.1) (fun e => hU e.1)
      (hdP.trans (hM.trans h1')) (a := 1 / P.choose (d + 1)) (by positivity) (by
        rw [one_div, inv_mul_le_iff₀ hC, mul_comm (P.choose (d + 1) : ℝ)]
        exact_mod_cast h2)
    refine ⟨x, ?_⟩
    have h3 : ({e : Σ i, Fin (m i) | x ∈ U e.1}.ncard : ℝ) ≤ M * load U y x + Fintype.card ι := by
      refine le_trans (le_of_eq ?_) (hm {i | x ∈ U i}).2
      rw [← card_filter_sigma m (fun i => x ∈ U i), ← Set.ncard_coe_finset]
      congr 3
      ext
      simp
    refine le_trans ?_ (hx.trans h3)
    have h4 : 1 / (P.choose (d + 1) : ℝ) / (d + 1) = β := by
      rw [hβ, div_div, mul_comm]
    rw [h4]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the load takes only finitely many values
  have hfin : (Set.range (load U y)).Finite :=
    (Set.finite_range fun s : Finset ι => ∑ i ∈ s, y i).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨({i | x ∈ U i} : Finset ι), by simp [load]⟩)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.exists_max_image _ id hfin ⟨_, 0, rfl⟩
  refine ⟨x, ?_⟩
  by_contra! hlt
  obtain ⟨M, hM⟩ := exists_nat_gt ((Fintype.card ι : ℝ) / (β - load U y x))
  obtain ⟨z, hz⟩ := key (max M P) (le_max_right _ _)
  have h1 : load U y z ≤ load U y x := hx _ ⟨z, rfl⟩
  have h2 : (M : ℝ) ≤ (max M P : ℕ) := by exact_mod_cast le_max_left M P
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hM
  have h3 : (0 : ℝ) ≤ (max M P : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_right h2 (sub_pos.2 hlt).le]

/-- The number of points in the (p, q)-theorem in dimension `d`:
`(2 (d + 1))^d ((d + 1) C(d (p - 1) + 1, d + 1))^(d + 1)`. -/
def pqBound (d p : ℕ) : ℕ :=
  (2 * (d + 1)) ^ d * ((d + 1) * (d * (p - 1) + 1).choose (d + 1)) ^ (d + 1)

/-- **The (p, q)-theorem** (N. Alon, D. J. Kleitman, *Piercing convex sets and the
Hadwiger–Debrunner (p, q)-problem*, 1992). Let `p ≥ q ≥ d + 1`, and let `U i` be a finite family of
nonempty convex sets in a real vector space of dimension `d` such that among any `p` members some
`q` members have a common point. Then there is a set of at most `pqBound d p` points that meets all
`U i`. -/
theorem exists_piercing_of_hasPQProperty {ι : Type*} [Finite ι] {U : ι → Set E}
    (hU : ∀ i, Convex ℝ (U i)) (hne : ∀ i, (U i).Nonempty) {p q : ℕ} (hq : finrank ℝ E + 1 ≤ q)
    (hpq : q ≤ p) (h : HasPQProperty p q U) :
    ∃ N : Finset E, #N ≤ pqBound (finrank ℝ E) p ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨w, hw, hw1, hwU⟩ := exists_forall_le_mass fun y hy =>
    exists_forall_le_load_of_hasPQProperty hU hne (hq.trans hpq) (h.mono hq) hy
  set d := finrank ℝ E with hd
  have hC : (0 : ℝ) < (d * (p - 1) + 1).choose (d + 1) := by
    refine Nat.cast_pos.2 (Nat.choose_pos ?_)
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0]
    · have : d * 1 ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
      omega
  obtain ⟨N, hN, hNC⟩ := exists_weakNet_mass hw hw1
    (ε := 1 / ((d + 1) * (d * (p - 1) + 1).choose (d + 1))) (by positivity)
  refine ⟨N, ?_, fun i => hNC _ (hU i) (hwU i)⟩
  have : (#N : ℝ) ≤ (pqBound d p : ℕ) := by
    refine hN.trans_eq ?_
    rw [pqBound, ← hd]
    push_cast
    rw [one_div, inv_pow, div_inv_eq_mul]
  exact_mod_cast this

/-- **The (p, q)-theorem for infinite families of compact sets.** Let `p ≥ q ≥ d + 1`, and let
`U i`, `i ∈ ι`, be nonempty compact convex sets in a Hausdorff topological vector space of dimension
`d` such that among any `p` members some `q` members have a common point. Then there is a set of at
most `pqBound d p` points that meets all `U i`. -/
theorem exists_piercing_of_hasPQProperty_of_isCompact [TopologicalSpace E] [T2Space E] {ι : Type*}
    {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i)) (hne : ∀ i, (U i).Nonempty)
    (hc : ∀ i, IsCompact (U i)) {p q : ℕ} (hq : finrank ℝ E + 1 ≤ q) (hpq : q ≤ p)
    (h : HasPQProperty p q U) :
    ∃ N : Finset E, #N ≤ pqBound (finrank ℝ E) p ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  classical
  set T := pqBound (finrank ℝ E) p with hT
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨∅, by simp, fun i => hι.elim i⟩
  -- the theorem for finite subfamilies, as a colouring of the subfamily by `T` points
  have hfin (s : Finset ι) : ∃ (x : Fin T → E) (g : ι → Fin T), ∀ i ∈ s, x (g i) ∈ U i := by
    obtain ⟨N, hN, h'⟩ := exists_piercing_of_hasPQProperty 
      (U := fun i : (insert i₀ s : Finset ι) => U i)
      (fun i => hU i) (fun i => hne i) hq hpq (h.comp Subtype.val_injective)
    obtain ⟨f⟩ : Nonempty (N ↪ Fin T) := Function.Embedding.nonempty_of_card_le (by simpa using hN)
    have h2 (i : ι) : ∃ k : Fin T, i ∈ s → Function.extend f Subtype.val 0 k ∈ U i := by
      by_cases hi : i ∈ s
      · obtain ⟨x, hx, hxU⟩ := h' ⟨i, mem_insert_of_mem hi⟩
        refine ⟨f ⟨x, hx⟩, fun _ => ?_⟩
        rwa [f.injective.extend_apply]
      · obtain ⟨x, hx, -⟩ := h' ⟨i₀, mem_insert_self _ _⟩
        exact ⟨f ⟨x, hx⟩, fun hi' => (hi hi').elim⟩
    choose g hg using h2
    exact ⟨_, g, fun i hi => hg i hi⟩
  choose x g hxg using hfin
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  -- the members of one colour have a common point
  have hcol (k : Fin T) : ∃ z, ∀ i, χ i = k → z ∈ U i := by
    by_cases hk : ∃ i, χ i = k
    · obtain ⟨j, hj⟩ := hk
      obtain ⟨z, -, hz⟩ := (hc j).inter_iInter_nonempty (fun i : {i // χ i = k} => U i)
        (fun i => (hc i).isClosed) fun u => by
          obtain ⟨t, hst, ht⟩ := hχ (insert j (u.map (Function.Embedding.subtype _)))
          refine ⟨x t k, ?_, Set.mem_iInter₂.2 fun i hi => ?_⟩
          · have h1 := ht j (mem_insert_self _ _)
            rw [← hj, h1]
            exact hxg t j (hst (mem_insert_self _ _))
          · have hi' : (i : ι) ∈ insert j (u.map (Function.Embedding.subtype _)) :=
              mem_insert_of_mem (mem_map_of_mem (Function.Embedding.subtype _) hi)
            have h2 : g t i = k := (ht i hi').symm.trans i.2
            have h3 := hxg t i (hst hi')
            rwa [h2] at h3
      exact ⟨z, fun i hi => Set.mem_iInter.1 hz ⟨i, hi⟩⟩
    · exact ⟨0, fun i hi => (hk ⟨i, hi⟩).elim⟩
  choose z hz using hcol
  exact ⟨univ.image z, card_image_le.trans_eq (by simp), fun i =>
    ⟨z (χ i), mem_image_of_mem z (mem_univ _), hz _ i rfl⟩⟩

/-! ### Families whose subfamilies are pierced by few points -/

/-- If any `p` members of a family of sets are pierced by some number `m` of points with `d m < p`,
then the family has the `(p, d + 1)`-property. -/
theorem hasPQProperty_of_forall_exists_piercing {ι Y : Type*} {U : ι → Set Y} {d p : ℕ}
    (h : ∀ s : Finset ι, #s = p → ∃ N : Finset Y, d * #N < p ∧ ∀ i ∈ s, ∃ x ∈ N, x ∈ U i) :
    HasPQProperty p (d + 1) U := by
  classical
  intro s hs
  obtain ⟨N, hN, hNU⟩ := h s hs
  have : Nonempty Y := by
    obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #s by omega)
    obtain ⟨x, -, -⟩ := hNU i hi
    exact ⟨x⟩
  choose! x hx hxU using hNU
  obtain ⟨z, -, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hx
    (show #N * d < #s by rw [hs, mul_comm]; exact hN)
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hz)
  refine ⟨t, hts.trans (filter_subset _ _), ht, z, Set.mem_iInter₂.2 fun i hi => ?_⟩
  obtain ⟨his, rfl⟩ := mem_filter.1 (hts hi)
  exact hxU i his

/-- **Piercing numbers of infinite families** (N. Alon, D. J. Kleitman, *Piercing convex sets*,
arXiv:math/9210213, Theorem 1.2). Let `p ≥ d + 1`, and let `U i`, `i ∈ ι`, be nonempty compact
convex sets in a Hausdorff topological vector space of dimension `d` such that any `p` members are
pierced by fewer than `p / d` points. Then the family has the `(p, d + 1)`-property, and there is a
set of at most `pqBound d p` points that meets all `U i`. -/
theorem exists_piercing_of_forall_exists_piercing [TopologicalSpace E] [T2Space E] {ι : Type*}
    {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i)) (hne : ∀ i, (U i).Nonempty)
    (hc : ∀ i, IsCompact (U i)) {p : ℕ} (hp : finrank ℝ E + 1 ≤ p)
    (h : ∀ s : Finset ι, #s = p →
      ∃ N : Finset E, finrank ℝ E * #N < p ∧ ∀ i ∈ s, ∃ x ∈ N, x ∈ U i) :
    HasPQProperty p (finrank ℝ E + 1) U ∧
      ∃ N : Finset E, #N ≤ pqBound (finrank ℝ E) p ∧ ∀ i, ∃ x ∈ N, x ∈ U i :=
  have hPQ := hasPQProperty_of_forall_exists_piercing h
  ⟨hPQ, exists_piercing_of_hasPQProperty_of_isCompact hU hne hc le_rfl hp hPQ⟩

end TopComb.Piercing

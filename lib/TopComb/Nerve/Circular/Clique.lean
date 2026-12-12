module

public import TopComb.Nerve.Circular.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import TopComb.Nerve.Circular.HomotopyType
public import TopComb.Nerve.FiberLemma

/-!
# The clique complexes `N̄(n, k)` of evenly spaced circular arcs

* `TopComb.Nerve.Circular.cyclePower n k`: the `k`-th distance power of the `n`-cycle, whose edges
  are the edges of `N(n, k)` (`TopComb.Nerve.Circular.cyclePower_adj_iff`).
* `TopComb.Nerve.Circular.cliqueComplex n k`: the clique complex `N̄(n, k)` (Definition 8.1 of
  arXiv:1410.4336), the clique complex of the `1`-skeleton of `N(n, k)`, through the vendored
  `SimpleGraph.cliqueComplex`. Its faces are the nonempty sets of vertices at pairwise cyclic
  distance at most `k` (`TopComb.Nerve.Circular.mem_cliqueComplex`).
* `TopComb.Nerve.Circular.modMap n k`: the map `i ↦ i mod n` from `Fin (n + k)` to `Fin n` of
  Theorem 8.5 of arXiv:1410.4336. It is simplicial from `N̄(n + k, k)` to `N(n, k)`
  (`TopComb.Nerve.Circular.modSimplicialMap`), surjective on faces
  (`TopComb.Nerve.Circular.exists_image_modMap_eq`), and the preimage of every face of `N(n, k)`
  contains a vertex at cyclic distance at most `k` from all of its vertices
  (`TopComb.Nerve.Circular.exists_near_of_mem_nervePre`), so its full subcomplex in the flag
  complex `N̄(n + k, k)` is a cone.
* `TopComb.Nerve.Circular.exists_homotopyEquiv_modMap`: Theorem 8.5 of arXiv:1410.4336, by the
  simplicial fiber lemma; `TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd` and
  `TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even`: Theorem 8.2 of
  arXiv:1410.4336, from Theorems 8.5 and 3.6 as the paper suggests (before Theorem 8.5), with stable
  forms.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap

namespace TopComb.Nerve.Circular

open Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- `x` lies in the cyclic interval `[i, i + k]_n` exactly when `x - i`, read in `{0, …, n-1}`, is
at most `k`. -/
theorem mem_cyclicInterval_iff_val_sub {k : ℕ} {i x : Fin n} :
    x ∈ cyclicInterval n i k ↔ (x - i).val ≤ k := by
  rw [cyclicInterval, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [add_sub_cancel_left, Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (Nat.lt_succ_iff.1 ht)
  · intro h
    refine ⟨(x - i).val, Finset.mem_range.2 (Nat.lt_succ_of_le h), ?_⟩
    rw [Fin.cast_val_eq_self, add_sub_cancel]

/-- The `k`-th distance power of the `n`-cycle: distinct `i` and `j` are adjacent when
`j ∈ [i, i + k]_n` or `i ∈ [j, j + k]_n`. -/
def cyclePower (n k : ℕ) [NeZero n] : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => j ∈ cyclicInterval n i k

theorem cyclePower_adj {k : ℕ} {i j : Fin n} :
    (cyclePower n k).Adj i j ↔ i ≠ j ∧ ((j - i).val ≤ k ∨ (i - j).val ≤ k) := by
  rw [cyclePower, SimpleGraph.fromRel_adj, mem_cyclicInterval_iff_val_sub,
    mem_cyclicInterval_iff_val_sub]

/-- The edges of `cyclePower n k` are the edges of `N(n, k)`: `cyclePower n k` is the
`1`-skeleton of `N(n, k)`. -/
theorem cyclePower_adj_iff {k : ℕ} {i j : Fin n} :
    (cyclePower n k).Adj i j ↔ i ≠ j ∧ ({i, j} : Finset (Fin n)) ∈ nervePre n k := by
  rw [cyclePower_adj, nervePre_eq, mem_generated]
  refine and_congr_right fun _ => ?_
  simp only [Finset.insert_nonempty, true_and, Set.mem_range, exists_exists_eq_and,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_cyclicInterval_iff_val_sub]
  constructor
  · rintro (h | h)
    · exact ⟨i, by simp, h⟩
    · exact ⟨j, h, by simp⟩
  · rintro ⟨a, hi, hj⟩
    rcases le_total (i - a).val (j - a).val with h | h
    · left
      have : j - i = (j - a) - (i - a) := by abel
      rw [this, Fin.sub_val_of_le h]
      omega
    · right
      have : i - j = (i - a) - (j - a) := by abel
      rw [this, Fin.sub_val_of_le h]
      omega

/-- `N̄(n, k)` (Definition 8.1 of arXiv:1410.4336): the clique complex of the `1`-skeleton of
`N(n, k)`, the `k`-th distance power of the `n`-cycle. -/
def cliqueComplex (n k : ℕ) [NeZero n] : AbstractSimplicialComplex (Fin n) :=
  (cyclePower n k).cliqueComplex

/-- The precomplex underlying `N̄(n, k)`. -/
abbrev cliquePre (n k : ℕ) [NeZero n] : PreAbstractSimplicialComplex (Fin n) :=
  (cliqueComplex n k).toPreAbstractSimplicialComplex

/-- The faces of `N̄(n, k)` are the nonempty sets of vertices at pairwise cyclic distance at most
`k`. -/
theorem mem_cliqueComplex {k : ℕ} {s : Finset (Fin n)} :
    s ∈ cliquePre n k ↔ s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, (j - i).val ≤ k ∨ (i - j).val ≤ k := by
  change s ∈ (cyclePower n k).cliqueComplex ↔ _
  rw [SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun _ => ⟨fun h i hi j hj => ?_, fun h i hi j hj hij => ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · exact (cyclePower_adj.1 (h hi hj hij)).2
  · exact cyclePower_adj.2 ⟨hij, h i hi j hj⟩

theorem finite_cliquePre (n k : ℕ) [NeZero n] : (cliquePre n k).faces.Finite := Set.toFinite _

/-! ### The map `i ↦ i mod n` of Theorem 8.5 of arXiv:1410.4336 -/

local instance instNeZeroAdd (n k : ℕ) [NeZero n] : NeZero (n + k) :=
  ⟨by have := NeZero.ne n; omega⟩

theorem val_sub_eq {m : ℕ} (a b : Fin m) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else m + a.val - b.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le (Fin.le_def.2 h)
  · exact Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (by omega))

/-- A face of `N(n, k)` lies in an arc starting at one of its own vertices. -/
theorem exists_mem_subset_cyclicInterval {k : ℕ} {τ : Finset (Fin n)} (hne : τ.Nonempty)
    {v : Fin n} (hτ : τ ⊆ cyclicInterval n v k) :
    ∃ v' ∈ τ, τ ⊆ cyclicInterval n v' k := by
  obtain ⟨v', hv', hmin⟩ := Finset.exists_min_image τ (fun x => (x - v).val) hne
  refine ⟨v', hv', fun x hx => ?_⟩
  have h₁ := mem_cyclicInterval_iff_val_sub.1 (hτ hx)
  have h₂ := hmin x hx
  rw [mem_cyclicInterval_iff_val_sub, show x - v' = (x - v) - (v' - v) by abel,
    Fin.sub_val_of_le (Fin.le_def.2 h₂)]
  omega

/-- The map `i ↦ i mod n` from `Fin (n + k)` to `Fin n` (Theorem 8.5 of arXiv:1410.4336). -/
def modMap (n k : ℕ) [NeZero n] (i : Fin (n + k)) : Fin n :=
  (i.val : Fin n)

theorem val_modMap {k : ℕ} (i : Fin (n + k)) : (modMap n k i).val = i.val % n :=
  Fin.val_natCast _ _

theorem val_modMap_sub_modMap {k : ℕ} {t x : Fin (n + k)} (h : t.val ≤ x.val) :
    (modMap n k x - modMap n k t).val = (x.val - t.val) % n := by
  have : modMap n k x = ((x.val - t.val : ℕ) : Fin n) + modMap n k t := by
    rw [modMap, modMap, ← Nat.cast_add, Nat.sub_add_cancel h]
  rw [this, add_sub_cancel_right, Fin.val_natCast]

/-- `i ↦ i mod n` maps faces of `N̄(n + k, k)` to faces of `N(n, k)`: a face with least vertex
`t` goes into the arc `[t, t + k]_n`. -/
theorem image_modMap_mem {k : ℕ} {s : Finset (Fin (n + k))} (hs : s ∈ cliquePre (n + k) k) :
    s.image (modMap n k) ∈ nervePre n k := by
  obtain ⟨hne, hcl⟩ := mem_cliqueComplex.1 hs
  set t := s.min' hne
  rw [nervePre_eq, mem_generated]
  refine ⟨hne.image _, _, ⟨modMap n k t, rfl⟩, fun z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  have htx : t.val ≤ x.val := Fin.le_def.1 (s.min'_le x hx)
  have hnear := hcl t (s.min'_mem hne) x hx
  rw [val_sub_eq, val_sub_eq] at hnear
  rw [mem_cyclicInterval_iff_val_sub, val_modMap_sub_modMap htx]
  have hxlt := x.isLt
  split_ifs at hnear
  · rcases hnear with h | h
    · exact (Nat.mod_le _ _).trans h
    · exact (Nat.mod_le _ _).trans (by omega)
  · rcases hnear with h | h
    · exact (Nat.mod_le _ _).trans h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact (Nat.mod_le _ _).trans (by omega)

/-- `i ↦ i mod n` as a simplicial map `N̄(n + k, k) → N(n, k)` (Theorem 8.5 of arXiv:1410.4336). -/
def modSimplicialMap (n k : ℕ) [NeZero n] : SimplicialMap (cliquePre (n + k) k) (nervePre n k) where
  toFun := modMap n k
  map_face' _ hs := image_modMap_mem hs

/-- Every face of `N(n, k)` is the image of a face of `N̄(n + k, k)` (Theorem 8.5 of
arXiv:1410.4336: `f([i, i + k]_{n+k}) = [i, i + k]_n`). -/
theorem exists_image_modMap_eq {k : ℕ} {τ : Finset (Fin n)} (hτ : τ ∈ nervePre n k) :
    ∃ σ ∈ cliquePre (n + k) k, σ.image (modMap n k) = τ := by
  rw [nervePre_eq, mem_generated] at hτ
  obtain ⟨hne, _, ⟨i, rfl⟩, hτi⟩ := hτ
  have hi := i.isLt
  let g : Fin n → Fin (n + k) := fun x => ((i.val + (x - i).val : ℕ) : Fin (n + k))
  have hg : ∀ x ∈ τ, (g x).val = i.val + (x - i).val := fun x hx => by
    have := mem_cyclicInterval_iff_val_sub.1 (hτi hx)
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨τ.image g, mem_cliqueComplex.2 ⟨hne.image _, fun a ha b hb => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    have h₁ := mem_cyclicInterval_iff_val_sub.1 (hτi hx)
    have h₂ := mem_cyclicInterval_iff_val_sub.1 (hτi hy)
    rw [val_sub_eq, val_sub_eq, hg x hx, hg y hy]
    split_ifs <;> omega
  · rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := τ)]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply, id]
    rw [modMap, hg x hx, Nat.cast_add, Fin.cast_val_eq_self, Fin.cast_val_eq_self,
      add_sub_cancel]

/-- The preimage of a face `τ` of `N(n, k)` under `i ↦ i mod n` has a vertex `w` at cyclic
distance at most `k` from all of its vertices (the cases (i)–(iv) of the proof of Theorem 8.5 of
arXiv:1410.4336). -/
theorem exists_near_of_mem_nervePre {k : ℕ} {τ : Finset (Fin n)} (hτ : τ ∈ nervePre n k) :
    ∃ w : Fin (n + k), modMap n k w ∈ τ ∧
      ∀ y : Fin (n + k), modMap n k y ∈ τ → (y - w).val ≤ k ∨ (w - y).val ≤ k := by
  rw [nervePre_eq, mem_generated] at hτ
  obtain ⟨hne, _, ⟨v₀, rfl⟩, hτv₀⟩ := hτ
  obtain ⟨v, hv, hτv⟩ := exists_mem_subset_cyclicInterval hne hτv₀
  have hvn := v.isLt
  have hw : ∀ a : Fin n, modMap n k ⟨a.val, by omega⟩ = a := fun a => by
    ext
    rw [val_modMap, Nat.mod_eq_of_lt a.isLt]
  rcases le_or_gt n (k + 1) with hkn | hkn
  · refine ⟨⟨v.val, by omega⟩, by rw [hw]; exact hv, fun y _ => ?_⟩
    have := y.isLt
    rw [val_sub_eq, val_sub_eq]
    split_ifs <;> omega
  have hmem := fun x (hx : x ∈ τ) => (mem_cyclicInterval_iff (k := k) (by omega)).1 (hτv hx)
  have hf : ∀ y : Fin (n + k), (y.val < n ∧ (modMap n k y).val = y.val) ∨
      (n ≤ y.val ∧ (modMap n k y).val = y.val - n) := fun y => by
    have := y.isLt
    rcases lt_or_ge y.val n with h | h
    · exact Or.inl ⟨h, by rw [val_modMap, Nat.mod_eq_of_lt h]⟩
    · exact Or.inr ⟨h, by rw [val_modMap, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
  by_cases hvk : v.val < k
  · refine ⟨⟨v.val, by omega⟩, by rw [hw]; exact hv, fun y hy => ?_⟩
    have := y.isLt
    have hx := hmem _ hy
    rw [val_sub_eq, val_sub_eq]
    rcases hf y with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂] at hx <;> split_ifs <;> simp only <;> omega
  by_cases hW : ∃ x ∈ τ, x.val < k
  · obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (τ.filter fun x => x.val < k)
      (fun x => x.val) (by obtain ⟨x, hx, hxk⟩ := hW; exact ⟨x, Finset.mem_filter.2 ⟨hx, hxk⟩⟩)
    obtain ⟨haτ, hak⟩ := Finset.mem_filter.1 ha
    have hamem := hmem a haτ
    have hw' : modMap n k ⟨a.val + n, by omega⟩ = a := by
      ext
      rw [val_modMap, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    refine ⟨⟨a.val + n, by omega⟩, by rw [hw']; exact haτ, fun y hy => ?_⟩
    have := y.isLt
    have hx := hmem _ hy
    have hxa : (modMap n k y).val < k → (modMap n k y).val ≤ a.val := fun h =>
      hamax _ (Finset.mem_filter.2 ⟨hy, h⟩)
    rw [val_sub_eq, val_sub_eq]
    rcases hf y with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂] at hx hxa <;> split_ifs <;> simp only <;>
      omega
  · simp only [not_exists, not_and, not_lt] at hW
    refine ⟨⟨v.val, by omega⟩, by rw [hw]; exact hv, fun y hy => ?_⟩
    have := y.isLt
    have hx := hmem _ hy
    have hxk := hW _ hy
    rw [val_sub_eq, val_sub_eq]
    rcases hf y with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂] at hx hxk <;> split_ifs <;> simp only <;>
      omega

/-- The preimage of a face of `N(n, k)` under `i ↦ i mod n`, the full subcomplex of `N̄(n + k, k)`
on its vertices, is a cone. -/
theorem isCone_fullSub_modMap {k : ℕ} {τ : Finset (Fin n)} (hτ : τ ∈ nervePre n k) :
    ∃ w, IsCone (fullSub (cliquePre (n + k) k) (modMap n k ⁻¹' (τ : Set (Fin n)))) w := by
  obtain ⟨w, hwτ, hw⟩ := exists_near_of_mem_nervePre hτ
  refine ⟨w, ⟨⟨?_, ?_⟩, fun σ hσ => ⟨?_, ?_⟩⟩⟩
  · rw [mem_cliqueComplex]
    exact ⟨Finset.singleton_nonempty w, by simp⟩
  · simpa using hwτ
  · obtain ⟨hσ, hσS⟩ := mem_fullSub.1 hσ
    obtain ⟨-, hcl⟩ := mem_cliqueComplex.1 hσ
    rw [mem_cliqueComplex]
    refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · simp
    · exact hw b (hσS hb)
    · exact (hw a (hσS ha)).symm
    · exact hcl a ha b hb
  · rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨hwτ, (mem_fullSub.1 hσ).2⟩

/-- **Theorem 8.5 of arXiv:1410.4336**: for `n ≥ 1` and `k ≥ 0`, the map `i ↦ i mod n` is a
simplicial homotopy equivalence `N̄(n + k, k) → N(n, k)`. The preimage of every face is a cone,
and the simplicial fiber lemma (Theorem 4.2 of arXiv:1005.0538) applies. -/
theorem exists_homotopyEquiv_modMap (n k : ℕ) [NeZero n] :
    ∃ e : Realization (cliqueComplex (n + k) k) ≃ₕ Realization (nerveComplex n k),
      ⇑e.toFun = (modSimplicialMap n k).realizationMap :=
  exists_homotopyEquiv_realizationMap_of_contractible_preimage (finite_cliquePre _ _)
    (finite_nervePre n k) (modSimplicialMap n k) fun _ hτ =>
      have ⟨_, h⟩ := isCone_fullSub_modMap hτ
      contractibleSpace_poly_top_of_isCone h

/-- **Theorem 8.5 of arXiv:1410.4336**, stable form. -/
theorem stablyEquiv_cliquePre_add (n k : ℕ) [NeZero n] :
    StablyEquiv (cliquePre (n + k) k) (nervePre n k) :=
  stablyEquiv_of_contractible_preimage (finite_cliquePre _ _) (finite_nervePre n k)
    (modSimplicialMap n k) fun _ hτ =>
      have ⟨_, h⟩ := isCone_fullSub_modMap hτ
      contractibleSpace_poly_top_of_isCone h

/-- **Theorem 8.2 of arXiv:1410.4336** (Adamaszek), odd case, stable form: for `2k < n` and
`l/(2l+1) < k/n < (l+1)/(2l+3)`, `N̄(n, k)` is stably a `(2l+1)`-sphere. -/
theorem stablyEquiv_cliqueComplex_odd {n k : ℕ} [NeZero n] (h : 2 * k < n) (l : ℕ)
    (h₁ : l * n < k * (2 * l + 1)) (h₂ : k * (2 * l + 3) < (l + 1) * n) :
    StablyEquiv (cliquePre n k) (crossBoundary (2 * l + 2)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + k := ⟨n - k, by omega⟩
  have : NeZero n' := ⟨by omega⟩
  exact (stablyEquiv_cliquePre_add n' k).trans
    (stablyEquiv_nerveComplex_odd l (by nlinarith) (by nlinarith))

/-- **Theorem 8.2 of arXiv:1410.4336** (Adamaszek), even case, stable form: for `2k < n` and
`k/n = l/(2l+1)`, `N̄(n, k)` is stably `n - 2k` points joined with a `(2l-1)`-sphere. -/
theorem stablyEquiv_cliqueComplex_even {n k : ℕ} [NeZero n] (h : 2 * k < n) (l : ℕ)
    (h' : k * (2 * l + 1) = l * n) :
    StablyEquiv (cliquePre n k) (pointsJoinCross (n - 2 * k) (2 * l)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + k := ⟨n - k, by omega⟩
  have : NeZero n' := ⟨by omega⟩
  rw [show n' + k - 2 * k = n' - k by omega]
  exact (stablyEquiv_cliquePre_add n' k).trans (stablyEquiv_nerveComplex_even l (by nlinarith))

/-- **Theorem 8.2 of arXiv:1410.4336** (Adamaszek, *Clique complexes and graph powers*, Israel J.
Math. 196 (2013), Corollary 6.7), odd case: for `0 ≤ k < n/2` and
`l/(2l+1) < k/n < (l+1)/(2l+3)`, `N̄(n, k) ≃ S^{2l+1}`. Proved, as the paper suggests, from
Theorems 8.5 and 3.6. -/
theorem nonempty_homotopyEquiv_cliqueComplex_odd {n k : ℕ} [NeZero n] (h : 2 * k < n) (l : ℕ)
    (h₁ : l * n < k * (2 * l + 1)) (h₂ : k * (2 * l + 3) < (l + 1) * n) :
    Nonempty (Realization (cliqueComplex n k) ≃ₕ Examples.Sphere (2 * l + 1)) := by
  obtain ⟨e⟩ := (stablyEquiv_cliqueComplex_odd h l h₁ h₂).nonempty_homotopyEquiv
  obtain ⟨f⟩ := nonempty_homeomorph_crossBoundary (2 * l + 1)
  exact ⟨(realizationHomeomorph _).toHomotopyEquiv.trans (e.trans f.toHomotopyEquiv)⟩

/-- **Theorem 8.2 of arXiv:1410.4336** (Adamaszek, *Clique complexes and graph powers*, Israel J.
Math. 196 (2013), Corollary 6.7), even case: for `0 ≤ k < n/2` and `k/n = l/(2l+1)`,
`N̄(n, k) ≃ ⋁^{n-2k-1} S^{2l}`. -/
theorem nonempty_homotopyEquiv_cliqueComplex_even {n k : ℕ} [NeZero n] (h : 2 * k < n) (l : ℕ)
    (h' : k * (2 * l + 1) = l * n) :
    Nonempty (Realization (cliqueComplex n k) ≃ₕ
      TopCat.sphereBouquet (n - 2 * k - 1) (2 * l)) := by
  obtain ⟨e⟩ := (stablyEquiv_cliqueComplex_even h l h').nonempty_homotopyEquiv
  obtain ⟨f⟩ := nonempty_homotopyEquiv_pointsJoinCross (m := n - 2 * k) (by omega) (2 * l)
  exact ⟨(realizationHomeomorph _).toHomotopyEquiv.trans (e.trans f)⟩

end TopComb.Nerve.Circular

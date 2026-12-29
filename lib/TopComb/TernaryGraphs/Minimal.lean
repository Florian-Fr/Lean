module

public import TopComb.TernaryGraphs.CycleHomology

/-! # Minimal obstructions to the bound on total reduced Betti numbers -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {x : ℕ → V} {n : ℕ}
  {T W : Finset V}

/-- Each vertex of an induced cycle has at most two neighbors on the cycle. -/
theorem RingSet.two (h : RingSet G W) {v a b c} (hv : v ∈ W) (ha : a ∈ W)
    (hb : b ∈ W) (hc : c ∈ W) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hne : a ≠ b) : c = a ∨ c = b := by
  obtain ⟨n, hn, -, x, hx, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_vertices.mp hv
  obtain ⟨j, hj, rfl⟩ := mem_vertices.mp ha
  obtain ⟨k, hk, rfl⟩ := mem_vertices.mp hb
  obtain ⟨r, hr, rfl⟩ := mem_vertices.mp hc
  have hn' : 2 ≤ n := by omega
  rw [hx.adj hn' hi hj] at hva
  rw [hx.adj hn' hi hk] at hvb
  rw [hx.adj hn' hi hr] at hvc
  grind

theorem RingSet.closed (h : RingSet G W) (ht : T ⊆ W) (hne : T.Nonempty)
    (hcl : ∀ v ∈ T, ∀ a ∈ W, G.Adj v a → a ∈ T) : W ⊆ T := by
  obtain ⟨n, hn, -, x, hx, rfl⟩ := h
  have hm (i) (hi : i < n) : x i ∈ vertices x n := mem_vertices.mpr ⟨i, hi, rfl⟩
  have he (i) (hi : i + 1 < n) : G.Adj (x i) (x (i+1)) :=
    (hx _ _ (by omega) hi).2.mpr (.inl rfl)
  have h₀ : x 0 ∈ T := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨i, hi, rfl⟩ := mem_vertices.mp (ht hv)
    induction i with
    | zero => exact hv
    | succ i ih => exact ih (by omega) (hcl _ hv _ (hm _ (by omega)) (he _ hi).symm)
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_vertices.mp hv
  clear hv
  induction i with
  | zero => exact h₀
  | succ i ih => exact hcl _ (ih (by omega)) _ (hm _ hi) (he _ hi)

theorem ring_subset (h : HasCycle (G.induce (W : Set V))) : ∃ T ⊆ W, RingSet G T := by
  obtain ⟨n, hn, hd, x, hx⟩ := h
  let y := fun i => (x i).val
  refine ⟨vertices y n, ?_, n, hn, hd, y, ?_, rfl⟩
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_vertices.mp hv
    exact (x i).property
  intro i j hij hj
  obtain ⟨he, ha⟩ := hx _ _ hij hj
  exact ⟨fun h => he (Subtype.ext h), by simpa [y] using ha⟩

variable [Fintype V] (K : Type*) [Field K]

/-- No proper subset of a cycle supports a minimal obstruction. -/
theorem RingSet.proper_good (h : RingSet G W) (ht : T ⊂ W) : Good K (indep G T) := by
  by_contra hn
  obtain ⟨U, hu, hm⟩ := minimal_subset hn
  have hs := hu.trans ht.1
  apply ht.2
  apply Subset.trans _ hu
  apply h.closed hs hm.nonempty
  intro v hv w hw hve
  obtain ⟨a, b, ha, hb, hab⟩ := (diagram hm).two_neighbors ⟨v, hv⟩
  have he : a.val ≠ b.val := fun he => (diagram hm).diff hab (Subtype.ext he)
  rcases h.two (hs hv) (hs a.2) (hs b.2) hw ha hb hve he with rfl | rfl
  · exact a.property
  · exact b.property

/-- A graph is ternary if and only if every induced subgraph satisfies the bound. -/
theorem ternary_iff (G : SimpleGraph V) :
    ¬HasCycle G ↔ ∀ W, betti K (indep G W) ≤ 1 := by
  refine ⟨betti_le_one K, fun h he => ?_⟩
  obtain ⟨n, hn, hd, x, hx⟩ := he
  have hw : RingSet G (vertices x n) :=
    ⟨n, hn, hd, x, fun i j hij hj => by simpa using hx i j hij hj, rfl⟩
  have := h (vertices x n)
  rw [hw.betti_eq_two K] at this
  omega

/-- The minimal induced subgraphs with total Betti number two are the cycles
of length divisible by three. -/
theorem minimal_iff (G : SimpleGraph V) (W) :
    (betti K (indep G W) = 2 ∧ ∀ T ⊂ W, betti K (indep G T) ≤ 1) ↔ RingSet G W := by
  constructor
  · rintro ⟨h, ht⟩
    have hn : ¬Good K (indep G W) := by
      rintro ⟨d, hd⟩
      have := hd.betti_le (lower_indep _ _)
      omega
    obtain ⟨U, hu, hm⟩ := minimal_subset hn
    obtain ⟨T, hs, he⟩ := ring_subset hm.cycle
    by_cases hw : W ⊆ T
    · rwa [Subset.antisymm hw (hs.trans hu)]
    have hb := ht T ⟨hs.trans hu, hw⟩
    rw [he.betti_eq_two K] at hb
    omega
  intro h
  refine ⟨h.betti_eq_two K, fun T ht => ?_⟩
  obtain ⟨d, hd⟩ := h.proper_good K ht
  exact hd.betti_le (lower_indep _ _)

/-- The flag-complex characterization following Theorem 1.2. A flag complex
minimal under induced subcomplexes with total reduced Betti number two is the
clique complex of the complement of a cycle of length divisible by three. -/
theorem minimal_flag_iff (G : SimpleGraph V) (W) :
    (betti K (SetChain.cliqueFaces G W) = 2 ∧
      ∀ T ⊂ W, betti K (SetChain.cliqueFaces G T) ≠ 2) ↔ RingSet Gᶜ W := by
  have he (U) : SetChain.cliqueFaces G U = indep Gᶜ U := by
    ext s
    simp [SetChain.cliqueFaces, indep]
  simp_rw [he]
  rw [← minimal_iff K]
  refine and_congr_right fun _ => ⟨fun h T ht => ?_, fun h T ht => by have := h T ht; omega⟩
  by_cases hg : Good K (indep Gᶜ T)
  · obtain ⟨_, hg⟩ := hg
    exact hg.betti_le (lower_indep _ _)
  obtain ⟨U, hu, hm⟩ := minimal_subset hg
  obtain ⟨Z, hz, hr⟩ := ring_subset hm.cycle
  exact (h Z ⟨(hz.trans hu).trans ht.1, fun h' => ht.2 (h'.trans (hz.trans hu))⟩
    (hr.betti_eq_two K)).elim

end TopComb.TernaryGraphs

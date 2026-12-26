module

public import TopComb.Polytopes.Dissections
public import TopComb.Polytopes.Nestohedron

/-!
# The associahedron

`associahedron m` is Loday's associahedron in `ℝ^m`: the nestohedron of the intervals of the path
with `m` vertices, that is, the Minkowski sum of the simplices `conv {e_a, …, e_b}` for `a ≤ b`. The
proper intervals `{a, …, b - 2}` correspond to the diagonals `(a, b)` of a convex `(m + 2)`-gon, and
the nested sets to the dissections. With `m = n + 1` this is the `n`-dimensional associahedron, and
the polygon has `n + 3` vertices.

* `TopComb.Polytopes.tightSystem_associahedron`: **the nonempty faces of the associahedron correspond
  to the dissections of the `(m + 2)`-gon**, with the opposite order. The face of a dissection is
  given by the equations `∑ x i = |{intervals in I}|` for the intervals `I` of its diagonals.
* `TopComb.Polytopes.affineDim_associahedron`: the dimension is `m - 1`.
* `TopComb.Polytopes.nonempty_homeomorph_sphere_dissectionComplex`: **the complex of the dissections
  of a convex `(d + 4)`-gon is a sphere of dimension `d`**; thus for the `(n + 3)`-gon the dimension
  is `n - 1`.
* `TopComb.Polytopes.ncard_extremePoints_associahedron`: **the number of the vertices is the Catalan
  number** `C_m`.

## References

* C. W. Lee, *The associahedron and triangulations of the n-gon*, 1989.
* J.-L. Loday, *Realization of the Stasheff polytope*, 2004.
* A. Postnikov, *Permutohedra, associahedra, and beyond*, 2009.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {m : ℕ}

/-- The nonempty intervals of `Fin m`. -/
def intervals (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun I => I.Nonempty ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z, x ≤ z → z ≤ y → z ∈ I

theorem mem_intervals {I : Finset (Fin m)} :
    I ∈ intervals m ↔ I.Nonempty ∧ ∀ x ∈ I, ∀ y ∈ I, ∀ z, x ≤ z → z ≤ y → z ∈ I := by
  simp [intervals]

/-- The intervals form a building set. -/
theorem isBuildingSet_intervals (m : ℕ) : IsBuildingSet (intervals m) where
  nonempty I hI := (mem_intervals.1 hI).1
  singleton_mem i := mem_intervals.2 ⟨Finset.singleton_nonempty i, fun x hx y hy z hxz hzy => by
    rw [Finset.mem_singleton] at hx hy ⊢
    subst hx
    exact le_antisymm (hzy.trans hy.le) hxz⟩
  union_mem I hI J hJ hIJ := by
    obtain ⟨w, hw⟩ := hIJ
    obtain ⟨hwI, hwJ⟩ := Finset.mem_inter.1 hw
    have hI' := (mem_intervals.1 hI).2
    have hJ' := (mem_intervals.1 hJ).2
    refine mem_intervals.2 ⟨⟨w, Finset.mem_union_left J hwI⟩, fun x hx y hy z hxz hzy => ?_⟩
    rw [Finset.mem_union] at hx hy ⊢
    rcases le_total z w with hzw | hzw
    · rcases hx with hx | hx
      · exact Or.inl (hI' x hx w hwI z hxz hzw)
      · exact Or.inr (hJ' x hx w hwJ z hxz hzw)
    · rcases hy with hy | hy
      · exact Or.inl (hI' w hwI y hy z hzw hzy)
      · exact Or.inr (hJ' w hwJ y hy z hzw hzy)

theorem univ_mem_intervals (hm : 1 ≤ m) : Finset.univ ∈ intervals m :=
  mem_intervals.2 ⟨⟨⟨0, hm⟩, Finset.mem_univ _⟩, fun _ _ _ _ z _ _ => Finset.mem_univ z⟩

/-- The interval `{a, …, b - 2}` of a chord `(a, b)`. -/
def chordInterval (m : ℕ) (p : ℕ × ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => p.1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 ≤ p.2

theorem mem_chordInterval {p : ℕ × ℕ} {i : Fin m} :
    i ∈ chordInterval m p ↔ p.1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 ≤ p.2 := by
  simp [chordInterval]

theorem chordInterval_mem_intervals {p : ℕ × ℕ} (h : p.1 + 2 ≤ p.2) (h' : p.2 < m + 2) :
    chordInterval m p ∈ intervals m := by
  refine mem_intervals.2 ⟨⟨⟨p.1, by omega⟩, mem_chordInterval.2 ⟨le_rfl, h⟩⟩,
    fun x hx y hy z hxz hzy => ?_⟩
  rw [mem_chordInterval] at hx hy ⊢
  have h1 : (x : ℕ) ≤ z := hxz
  have h2 : (z : ℕ) ≤ y := hzy
  omega

theorem chordInterval_injective {p q : ℕ × ℕ} (hp : p.1 + 2 ≤ p.2) (hp' : p.2 < m + 2)
    (hq : q.1 + 2 ≤ q.2) (hq' : q.2 < m + 2) (h : chordInterval m p = chordInterval m q) :
    p = q := by
  have h1 : ∀ i : Fin m, (p.1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 ≤ p.2) ↔ (q.1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 ≤ q.2) :=
    fun i => by rw [← mem_chordInterval, h, mem_chordInterval]
  have h2 := (h1 ⟨p.1, by omega⟩).1 (by simp only; omega)
  have h3 := (h1 ⟨q.1, by omega⟩).2 (by simp only; omega)
  have h4 := (h1 ⟨p.2 - 2, by omega⟩).1 (by simp only; omega)
  have h5 := (h1 ⟨q.2 - 2, by omega⟩).2 (by simp only; omega)
  simp only at h2 h3 h4 h5
  exact Prod.ext (by omega) (by omega)

private theorem exists_chordInterval_eq {I : Finset (Fin m)} (hI : I ∈ intervals m) :
    ∃ p : ℕ × ℕ, p.1 + 2 ≤ p.2 ∧ p.2 < m + 2 ∧ chordInterval m p = I := by
  obtain ⟨hne, hI'⟩ := mem_intervals.1 hI
  have h1 : ((I.min' hne : Fin m) : ℕ) ≤ (I.max' hne : Fin m) := I.min'_le_max' hne
  refine ⟨((I.min' hne : ℕ), (I.max' hne : ℕ) + 2), by simp only; omega, by simp only; omega, ?_⟩
  ext i
  rw [mem_chordInterval]
  constructor
  · rintro ⟨h2, h3⟩
    exact hI' _ (I.min'_mem hne) _ (I.max'_mem hne) i h2 (by
      change (i : ℕ) ≤ _
      omega)
  · intro hi
    have h2 : ((I.min' hne : Fin m) : ℕ) ≤ i := I.min'_le i hi
    have h3 : (i : ℕ) ≤ (I.max' hne : Fin m) := I.le_max' i hi
    exact ⟨h2, by omega⟩

theorem chordInterval_root : chordInterval m (0, m + 1) = Finset.univ := by
  ext i
  rw [mem_chordInterval]
  simp only [Finset.mem_univ, iff_true]
  omega

/-- **Diagonals and intervals**: the diagonal `(a, b)` of the `(m + 2)`-gon corresponds to the proper
interval `{a, …, b - 2}` of `{0, …, m - 1}`. -/
noncomputable def diagonalEquivTube (m : ℕ) : Diagonal (m + 2) ≃ Tube (intervals m) :=
  Equiv.ofBijective
    (fun p => ⟨chordInterval m p.1, chordInterval_mem_intervals p.2.1 p.2.2.1, fun h =>
      p.2.2.2 (chordInterval_injective p.2.1 p.2.2.1
        (by have := p.2.1; have := p.2.2.1; simp only; omega) (by simp only; omega)
        (h.trans chordInterval_root.symm))⟩)
    ⟨fun p q h => Subtype.ext (chordInterval_injective p.2.1 p.2.2.1 q.2.1 q.2.2.1
      (congrArg Subtype.val h)), fun I => by
      obtain ⟨p, h1, h2, h3⟩ := exists_chordInterval_eq I.2.1
      refine ⟨⟨p, h1, h2, ?_⟩, Subtype.ext h3⟩
      rintro rfl
      exact I.2.2 (h3.symm.trans chordInterval_root)⟩

@[simp] theorem coe_diagonalEquivTube (p : Diagonal (m + 2)) :
    (diagonalEquivTube m p : Finset (Fin m)) = chordInterval m p.1 := rfl

/-- **The dissections are the nested sets of intervals.** -/
theorem map_mem_nestedSets_iff {N : Finset (Diagonal (m + 2))} :
    N.map (diagonalEquivTube m).toEmbedding ∈ nestedSets (intervals m) ↔ IsDissection N := by
  have himage : (N.map (diagonalEquivTube m).toEmbedding).image Subtype.val =
      N.image fun p => chordInterval m p.1 := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  change IsNested _ _ ↔ _
  rw [himage]
  constructor
  · rintro ⟨-, hN⟩ p hp q hq hpq
    have h1 := p.2
    have h2 := q.2
    unfold Crosses at hpq
    have hU : chordInterval m p.1 ∪ chordInterval m q.1 = chordInterval m (p.1.1, q.1.2) := by
      ext i
      rw [Finset.mem_union, mem_chordInterval, mem_chordInterval, mem_chordInterval]
      simp only
      omega
    have h3 := hN {chordInterval m p.1, chordInterval m q.1} (by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩)
    rw [Finset.sup_insert, Finset.sup_singleton, id, id] at h3
    change chordInterval m p.1 ∪ chordInterval m q.1 ∈ _ →
      chordInterval m p.1 ∪ chordInterval m q.1 ∈ _ at h3
    rw [hU] at h3
    have h4 := h3 (chordInterval_mem_intervals (by simp only; omega) (by simp only; omega))
    rcases Finset.mem_insert.1 h4 with h5 | h5
    · have := chordInterval_injective (by simp only; omega) (by simp only; omega) h1.1 h1.2.1 h5
      have := congrArg Prod.snd this
      simp only at this
      omega
    · have := chordInterval_injective (by simp only; omega) (by simp only; omega) h2.1 h2.2.1
        (Finset.mem_singleton.1 h5)
      have := congrArg Prod.fst this
      simp only at this
      omega
  · intro hN
    constructor
    · intro I hI
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hI
      exact chordInterval_mem_intervals p.2.1 p.2.2.1
    · intro M hM hU
      obtain ⟨u, hu1, hu2, hu⟩ := exists_chordInterval_eq hU
      have hsub : ∀ q ∈ N, chordInterval m q.1 ∈ M → u.1 ≤ q.1.1 ∧ q.1.2 ≤ u.2 := by
        intro q _ hqM
        have h1 : chordInterval m q.1 ⊆ chordInterval m u := hu ▸ Finset.le_sup (f := id) hqM
        have h2 := q.2
        have h3 := mem_chordInterval.1 (h1 (mem_chordInterval.2
          (show q.1.1 ≤ ((⟨q.1.1, by omega⟩ : Fin m) : ℕ) ∧ _ by simp only; omega)))
        have h4 := mem_chordInterval.1 (h1 (mem_chordInterval.2
          (show q.1.1 ≤ ((⟨q.1.2 - 2, by omega⟩ : Fin m) : ℕ) ∧ _ by simp only; omega)))
        simp only at h3 h4
        omega
      have hcov : ∀ c, u.1 ≤ c → c + 2 ≤ u.2 →
          ∃ q ∈ N, chordInterval m q.1 ∈ M ∧ q.1.1 ≤ c ∧ c + 2 ≤ q.1.2 := by
        intro c hc hc'
        have h1 : (⟨c, by omega⟩ : Fin m) ∈ M.sup id := hu ▸ mem_chordInterval.2 ⟨hc, hc'⟩
        obtain ⟨I, hI, hcI⟩ := Finset.mem_sup.1 h1
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (hM hI)
        exact ⟨q, hq, hI, mem_chordInterval.1 hcI⟩
      let L := N.filter fun q => chordInterval m q.1 ∈ M ∧ q.1.1 = u.1
      have hL : L.Nonempty := by
        obtain ⟨q, hq, hqM, h1, -⟩ := hcov u.1 le_rfl hu1
        have h2 := hsub q hq hqM
        exact ⟨q, Finset.mem_filter.2 ⟨hq, hqM, by omega⟩⟩
      obtain ⟨p, hp, hmax⟩ := L.exists_max_image (fun q => q.1.2) hL
      obtain ⟨hpN, hpM, hpu⟩ := Finset.mem_filter.1 hp
      have h1 := hsub p hpN hpM
      have h2 : p.1.2 = u.2 := by
        by_contra hne
        have h3 := p.2
        obtain ⟨q, hq, hqM, h4, h5⟩ := hcov (p.1.2 - 1) (by omega) (by omega)
        have h6 := hsub q hq hqM
        by_cases h7 : q.1.1 = u.1
        · have := hmax q (Finset.mem_filter.2 ⟨hq, hqM, h7⟩)
          omega
        · exact hN p hpN q hq ⟨by omega, by omega, by omega⟩
      rw [← hu, ← show p.1 = u from Prod.ext hpu h2]
      exact hpM

/-- **Loday's associahedron** in `ℝ^m`, of dimension `m - 1`: the Minkowski sum of the simplices of the
intervals of `{0, …, m - 1}`. -/
noncomputable def associahedron (m : ℕ) : Set (Fin m → ℝ) := nestohedron (intervals m)

theorem isPolytope_associahedron (m : ℕ) : IsPolytope (associahedron m) :=
  isPolytope_nestohedron _

/-- **The nonempty faces of the associahedron correspond to the dissections** of the `(m + 2)`-gon. -/
theorem tightSystem_associahedron (hm : 1 ≤ m) :
    TightSystem (associahedron m) (fun p : Diagonal (m + 2) => coordSum (chordInterval m p.1))
      (fun p => tubeBound (intervals m) (chordInterval m p.1)) {N | IsDissection N} := by
  have h := ((isBuildingSet_intervals m).tightSystem (univ_mem_intervals hm)).congr
    (diagonalEquivTube m)
  have hset : {N : Finset (Diagonal (m + 2)) | N.map (diagonalEquivTube m).toEmbedding ∈
      nestedSets (intervals m)} = {N | IsDissection N} :=
    Set.ext fun _ => map_mem_nestedSets_iff
  rw [hset] at h
  exact h

/-- **The dimension of the associahedron.** -/
theorem affineDim_associahedron (hm : 1 ≤ m) : affineDim (associahedron m) = m - 1 := by
  rw [associahedron, (isBuildingSet_intervals m).affineDim_nestohedron (univ_mem_intervals hm),
    Fintype.card_fin]

/-- The poset of the nonempty faces of the associahedron is the poset of the dissections, with the
opposite order. -/
noncomputable def associahedronFaceOrderIso (hm : 1 ≤ m) :
    ({N : Finset (Diagonal (m + 2)) // IsDissection N})ᵒᵈ ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (associahedron m)} :=
  (tightSystem_associahedron hm).orderIso

/-- **The face of a dissection** `N` has the dimension `m - 1 - |N|`. -/
theorem affineDim_tightFace_associahedron (hm : 1 ≤ m) {N : Finset (Diagonal (m + 2))}
    (hN : IsDissection N) :
    affineDim (tightFace (associahedron m)
      (fun p : Diagonal (m + 2) => coordSum (chordInterval m p.1))
      (fun p => tubeBound (intervals m) (chordInterval m p.1)) N) + N.card = m - 1 := by
  rw [(tightSystem_associahedron hm).affineDim_add_card (fun _ h _ hM => h.mono hM) hN,
    affineDim_associahedron hm]

/-- **The complex of the dissections of a convex `(d + 4)`-gon is a sphere of dimension `d`.** -/
theorem nonempty_homeomorph_sphere_dissectionComplex (d : ℕ) :
    Nonempty ((dissectionComplex (d + 4)).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  refine (tightSystem_associahedron (m := d + 2) (by omega)).nonempty_homeomorph_sphere
    (fun N => ?_) (affineDim_associahedron (by omega))
  rw [mem_dissectionComplex, mem_ofPred_eq]
  constructor
  · intro h
    rcases N.eq_empty_or_nonempty with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', h⟩
  · rintro (rfl | h)
    · exact fun p hp => absurd hp (Finset.notMem_empty p)
    · exact h.2

/-- **The number of vertices of the associahedron** `associahedron m` is the Catalan number `C_m`. -/
theorem ncard_extremePoints_associahedron (hm : 1 ≤ m) :
    ((associahedron m).extremePoints ℝ).ncard = catalan m := by
  rw [(tightSystem_associahedron hm).ncard_extremePoints fun _ h _ hM => h.mono hM,
    affineDim_associahedron hm]
  exact ncard_triangulations hm

end TopComb.Polytopes

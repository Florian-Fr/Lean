module

public import TopComb.SegmentDivision.EquivariantDegreeZero

/-!
# Pseudo-equivariant self-maps of degree zero of the boundary of the simplex

If `n` is not a prime power, then the boundary of the simplex `Δ^{n-1}` has a null-homotopic
self-map that is pseudo-equivariant: it commutes with a permutation of the coordinates at every
point whose nonzero coordinates are kept in order by the permutation.

* `endpoints F`: the first and the last element of a finite set `F`;
* `exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map`: the statement above, Theorem 4.3 of
  S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*, arXiv:1907.11183.

The map is the push map for the centers of the faces `F` with at least two vertices, where the
subspace `U F` is the line parallel to the edge between the first and the last vertex of `F`.
A permutation that keeps the order of the vertices of `F` maps the first and the last vertex of `F`
to those of the image of `F`. Since `U F` is of dimension one, every multiplicity is possible. In
the paper several points in the interior of one face are used instead of multiplicities.
-/

@[expose] public section

noncomputable section

open Finset Metric

namespace TopComb.SegmentDivision

open CenteredSpace

variable {n : ℕ}

/-- The first and the last element of a finite set. -/
def endpoints (F : Finset (Fin n)) : Finset (Fin n) :=
  F.filter fun i => (∀ j ∈ F, i ≤ j) ∨ ∀ j ∈ F, j ≤ i

theorem mem_endpoints {F : Finset (Fin n)} {i : Fin n} :
    i ∈ endpoints F ↔ i ∈ F ∧ ((∀ j ∈ F, i ≤ j) ∨ ∀ j ∈ F, j ≤ i) := Finset.mem_filter

theorem endpoints_subset (F : Finset (Fin n)) : endpoints F ⊆ F := filter_subset _ _

theorem card_endpoints {F : Finset (Fin n)} (hF : 2 ≤ #F) : #(endpoints F) = 2 := by
  have hne : F.Nonempty := card_pos.1 (by omega)
  have h : endpoints F = {F.min' hne, F.max' hne} := by
    ext i
    rw [mem_endpoints, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, h | h⟩
      · exact Or.inl (le_antisymm (h _ (F.min'_mem hne)) (F.min'_le i hi))
      · exact Or.inr (le_antisymm (F.le_max' i hi) (h _ (F.max'_mem hne)))
    · rintro (rfl | rfl)
      · exact ⟨F.min'_mem hne, Or.inl fun j hj => F.min'_le j hj⟩
      · exact ⟨F.max'_mem hne, Or.inr fun j hj => F.le_max' j hj⟩
  rw [h, card_pair (F.min'_lt_max'_of_card (by omega)).ne]

/-- A permutation that is strictly increasing on `F` maps the first and the last element of `F` to
those of the image of `F`. -/
theorem endpoints_map {F : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : StrictMonoOn π (F : Set (Fin n))) :
    endpoints (F.map π.toEmbedding) = (endpoints F).map π.toEmbedding := by
  ext i
  obtain ⟨i, rfl⟩ := π.surjective i
  have h (j : Fin n) (G : Finset (Fin n)) : π j ∈ G.map π.toEmbedding ↔ j ∈ G := by simp
  rw [h, mem_endpoints, mem_endpoints, h]
  refine and_congr_right fun hi => or_congr ?_ ?_
  · constructor
    · exact fun H j hj => (hπ.le_iff_le hi hj).1 (H _ ((h j F).2 hj))
    · intro H k hk
      obtain ⟨j, rfl⟩ := π.surjective k
      exact (hπ.le_iff_le hi ((h j F).1 hk)).2 (H j ((h j F).1 hk))
  · constructor
    · exact fun H j hj => (hπ.le_iff_le hj hi).1 (H _ ((h j F).2 hj))
    · intro H k hk
      obtain ⟨j, rfl⟩ := π.surjective k
      exact (hπ.le_iff_le ((h j F).1 hk) hi).2 (H j ((h j F).1 hk))

/-- If the coordinates in `F` of the direction of the point `x` of the boundary of the simplex are
larger than the other coordinates and `F` is a proper subset, then `x` is not zero on `F`. -/
theorem coord_ne_zero_of_forall_lt {F : Finset (Fin n)} (hF : #F < n) {x : simplexBoundary n}
    (h : ∀ i ∈ F, ∀ j ∉ F, (boundaryToSphere n x).1.1 j < (boundaryToSphere n x).1.1 i)
    {i : Fin n} (hi : i ∈ F) : (x : Fin n → ℝ) i ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ F := by
    by_contra! H
    have : F = univ := Finset.eq_univ_iff_forall.2 H
    simp [this] at hF
  have h₁ := h i hi j hj
  have h₂ (k : Fin n) : (boundaryToSphere n x).1.1 k =
      ‖centered x.1‖⁻¹ * ((x : Fin n → ℝ) k - (n : ℝ)⁻¹) := by
    rw [← centered_apply x.2.1]; rfl
  have hpos : 0 < ‖centered x.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (centered_ne_zero x.2))
  rw [h₂, h₂, mul_lt_mul_iff_right₀ hpos] at h₁
  have h₃ := x.2.1.1 j
  intro h₀
  linarith

/-- **Pseudo-equivariant self-maps of degree zero.** If `n ≥ 2` is not a prime power, then the
boundary of the simplex `Δ^{n-1}` has a null-homotopic self-map `f` such that `f (π x) = π (f x)`
for every point `x` and every permutation `π` that keeps the order of the coordinates of `x` that
are not zero. This is Theorem 4.3 of S. Avvakumov, R. Karasev, *Envy-free division using mapping
degree*, arXiv:1907.11183. -/
theorem exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map (hn : 2 ≤ n)
    (hnp : ¬ IsPrimePow n) :
    ∃ f : C(simplexBoundary n, simplexBoundary n), f.Nullhomotopic ∧
      ∀ (π : Equiv.Perm (Fin n)) (x : simplexBoundary n)
        (h : (x : Fin n → ℝ) ∘ π.symm ∈ simplexBoundary n),
        StrictMonoOn π {i | (x : Fin n → ℝ) i ≠ 0} →
        (f ⟨(x : Fin n → ℝ) ∘ π.symm, h⟩ : Fin n → ℝ) = (f x : Fin n → ℝ) ∘ π.symm := by
  have hn₃ : 3 ≤ n := by
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      exact absurd Nat.prime_two.isPrimePow hnp
    · exact h
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, hc, hsum⟩ := exists_binomial_combination hn hnp (fun k => 2 ≤ k)
    fun k _ _ => by omega
  obtain ⟨φ, hφ, h⟩ := exists_nullhomotopic_sphere_map hn₃ (fun k hk => (hc k hk).2) hsum
    endpoints_subset fun F hF => by
      have h₂ := card_endpoints (hc _ hF).1
      exact ⟨card_pos.1 (by omega), by rw [h₂]; exact even_two⟩
  refine ⟨boundaryMap φ, nullhomotopic_boundaryMap hφ, fun π x hx hπ =>
    boundaryMap_perm (h π _ _ (boundaryToSphere_perm π rfl) fun F _ hF₂ hF => ?_)⟩
  exact endpoints_map (hπ.mono fun i hi => coord_ne_zero_of_forall_lt hF₂ hF hi)

end TopComb.SegmentDivision

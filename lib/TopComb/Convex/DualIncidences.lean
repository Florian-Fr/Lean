module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TopComb.Convex.OriginDuality

/-!
# Incidences of points and hyperplanes in duality

Finitely many points and hyperplanes in a Euclidean space can be translated in such a way that no
point is `0` and no hyperplane contains `0`. The duality of points and hyperplanes then gives a dual
configuration with the same incidences.

* `TopComb.exists_dual_incidences`: **the roles of points and hyperplanes can be exchanged**: for
  finite sets of points and of hyperplanes there are a hyperplane for each point and a point for
  each hyperplane, injectively, with the same incidences.
* `TopComb.exists_dual_incidences_plane`: for `n` points and `m` lines in the plane there are `m`
  points and `n` lines with the same number of incidences.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.1.
-/

@[expose] public section

open Module Set Finset MeasureTheory

namespace TopComb

/-- Finitely many affine hyperplanes and finitely many points do not cover a Euclidean space of
positive dimension. -/
theorem exists_notMem_points_hyperplanes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (P : Finset E) (H : Finset (AffineSubspace ℝ E))
    (hH : ∀ h ∈ H, h ≠ ⊤) : ∃ c, c ∉ P ∧ ∀ h ∈ H, c ∉ h := by
  borelize E
  have h1 : (Measure.addHaar : Measure E) (⋃ h ∈ H, (h : Set E)) = 0 :=
    (measure_biUnion_null_iff H.countable_toSet).2 fun h hh =>
      Measure.addHaar_affineSubspace _ h (hH h hh)
  have h2 : (Measure.addHaar : Measure E) (P : Set E) = 0 := P.finite_toSet.measure_zero _
  by_contra hcon
  push Not at hcon
  have h3 : (univ : Set E) ⊆ P ∪ ⋃ h ∈ H, (h : Set E) := fun c _ => by
    by_cases hc : c ∈ P
    · exact .inl hc
    · obtain ⟨h, hh, hch⟩ := hcon c hc
      exact .inr (mem_iUnion₂.2 ⟨h, hh, hch⟩)
  have h4 : (Measure.addHaar : Measure E) univ = 0 :=
    measure_mono_null h3 (measure_union_null h2 h1)
  exact (isOpen_univ.measure_pos (Measure.addHaar : Measure E) univ_nonempty).ne' h4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exchange of points and hyperplanes.** For a finite set `P` of points and a finite set `H` of
hyperplanes in a Euclidean space of positive dimension there are hyperplanes `φ p`, `p ∈ P`, and
points `ψ h`, `h ∈ H`, all different, with `p ∈ h` if and only if `ψ h ∈ φ p`. -/
theorem exists_dual_incidences [Nontrivial E] (P : Finset E) (H : Finset (AffineSubspace ℝ E))
    (hH : ∀ h ∈ H, (h : Set E).Nonempty ∧ finrank ℝ h.direction + 1 = finrank ℝ E) :
    ∃ (φ : E → AffineSubspace ℝ E) (ψ : AffineSubspace ℝ E → E),
      InjOn φ P ∧ InjOn ψ H ∧
      (∀ p ∈ P, (φ p : Set E).Nonempty ∧ finrank ℝ (φ p).direction + 1 = finrank ℝ E) ∧
      ∀ p ∈ P, ∀ h ∈ H, p ∈ h ↔ ψ h ∈ φ p := by
  obtain ⟨c, hcP, hcH⟩ := exists_notMem_points_hyperplanes P H fun h hh htop => by
    have h1 := (hH h hh).2
    rw [htop, AffineSubspace.direction_top, finrank_top] at h1
    omega
  -- the translation by `-c`
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-c)
  have he : ∀ x, e x = x - c := fun x => by simp [e, sub_eq_neg_add]
  have hmem : ∀ (x : E) (h : AffineSubspace ℝ E), e x ∈ h.map (e : E →ᵃ[ℝ] E) ↔ x ∈ h := by
    intro x h
    rw [AffineSubspace.mem_map]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rwa [← e.injective hxy]
    · exact fun hx => ⟨x, hx, rfl⟩
  have hmap : ∀ h ∈ H, IsHyperplaneMissingZero (h.map (e : E →ᵃ[ℝ] E)) := by
    intro h hh
    refine ⟨?_, ?_, ?_⟩
    · rw [AffineSubspace.coe_map]
      exact (hH h hh).1.image _
    · have h1 : (h.map (e : E →ᵃ[ℝ] E)).direction = h.direction.map e.linear.toLinearMap :=
        AffineSubspace.map_direction _ _
      rw [h1, LinearEquiv.finrank_map_eq]
      exact (hH h hh).2
    · have h0 : (0 : E) = e c := by rw [he, sub_self]
      rw [h0, hmem]
      exact hcH h hh
  have hP : ∀ p ∈ P, e p ≠ 0 := fun p hp h0 => by
    rw [he, sub_eq_zero] at h0
    exact hcP (h0 ▸ hp)
  refine ⟨fun p => dualHyperplane (e p), fun h => dualPoint (h.map (e : E →ᵃ[ℝ] E)), ?_, ?_, ?_, ?_⟩
  · exact fun p _ q _ h => e.injective (dualHyperplane_injective h)
  · intro h hh g hg hhg
    have h1 : h.map (e : E →ᵃ[ℝ] E) = g.map (e : E →ᵃ[ℝ] E) := by
      rw [← dualHyperplane_dualPoint (hmap h hh), ← dualHyperplane_dualPoint (hmap g hg)]
      exact congrArg dualHyperplane hhg
    ext x
    rw [← hmem x h, h1, hmem]
  · intro p hp
    have h1 := isHyperplaneMissingZero_dualHyperplane (hP p hp)
    exact ⟨h1.1, h1.2.1⟩
  · intro p _ h hh
    rw [← hmem p h]
    exact mem_iff_dualPoint_mem (hmap h hh)

open scoped Classical in
/-- **Points and lines in the plane can be exchanged**: for every set of `n` points and `m` lines in
the plane there is a set of `m` points and `n` lines with the same number of incidences. -/
theorem exists_dual_incidences_plane (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    ∃ (Q : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      #Q = #L ∧ #M = #P ∧ (∀ ℓ ∈ M, finrank ℝ ℓ.direction = 1) ∧
      #{q ∈ Q ×ˢ M | q.1 ∈ q.2} = #{q ∈ P ×ˢ L | q.1 ∈ q.2} := by
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨φ, ψ, hφ, hψ, hd, h⟩ := exists_dual_incidences P L fun ℓ hℓ => by
    refine ⟨?_, by rw [hL ℓ hℓ, h2]⟩
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    have := hL _ hℓ
    rw [AffineSubspace.direction_bot, finrank_bot] at this
    exact zero_ne_one this
  refine ⟨L.image ψ, P.image φ, card_image_of_injOn hψ, card_image_of_injOn hφ, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hℓ
    have := (hd p hp).2
    omega
  · symm
    refine Finset.card_bij (fun q _ => (ψ q.2, φ q.1)) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨Finset.mem_image_of_mem _ hq.1.2, Finset.mem_image_of_mem _ hq.1.1⟩,
        (h _ hq.1.1 _ hq.1.2).1 hq.2⟩
    · intro q hq r hr hqr
      rw [Finset.mem_filter, Finset.mem_product] at hq hr
      rw [Prod.mk.injEq] at hqr
      exact Prod.ext (hφ hq.1.1 hr.1.1 hqr.2) (hψ hq.1.2 hr.1.2 hqr.1)
    · rintro ⟨x, m⟩ hx
      rw [Finset.mem_filter, Finset.mem_product] at hx
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hx.1.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx.1.2
      exact ⟨(p, ℓ), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hℓ⟩, (h p hp ℓ hℓ).2 hx.2⟩, rfl⟩

end TopComb

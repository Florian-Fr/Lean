module

public import TopComb.ProductTverberg.Main
public import TopComb.ColorfulIntersections.Transversal

/-!
# Affine maps and transversals

The affine case of the product Tverberg theorem in terms of families of convex sets, after
Section 1.3 of arXiv:2412.16055 (A. F. Holmsen, G. McCourt, D. McGinnis, S. Zerbib, *A topological
product Tverberg Theorem*).

* `HasLayerPartition.exists_hasTverbergPartition`: let `C i v` be convex sets and let `P a` be
  points with `P a ∈ C i (a i)` for all `i`. If the affine map with the values `P a` at the vertices
  `a` has a direction and a partition into `p` parts as in the product Tverberg theorem, one of the
  families `C i` has a Tverberg partition into `p` parts.
* `exists_line_transversal`: Montejano's theorem on three red and three blue convex sets in a real
  vector space of dimension `3`, as a consequence of the product Tverberg theorem for the `3 × 3`
  array.
-/

@[expose] public section

open Function Set Module

namespace TopComb.ProductTverberg

open ColorfulIntersections

variable {m n p : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Let `C i v` be convex sets and let `P a ∈ C i (a i)` for all `a` in the array and all `i`. If
the affine map `x ↦ ∑ a, x a • P a` has a direction and a partition of `[n]` into `p` parts as in
the product Tverberg theorem, one of the families `C i` has a Tverberg partition into `p` parts. -/
theorem HasLayerPartition.exists_hasTverbergPartition {C : Fin m → Fin n → Set E}
    {P : (Fin m → Fin n) → E} (hP : ∀ a i, P a ∈ C i (a i))
    (h : HasLayerPartition (fun x => ∑ a, x a • P a) p) : ∃ i, HasTverbergPartition (C i) p := by
  obtain ⟨i, c, hc, y, hy⟩ := h
  refine ⟨i, c, hc, y, mem_iInter.2 fun j => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_iInter.1 hy j
  change ∑ a, x a • P a ∈ _
  rw [← Finset.sum_filter_of_ne (p := fun a => x a ≠ 0) fun a _ ha h0 => ha (by rw [h0, zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => hx.1.1 a) ?_ fun a ha =>
    subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨a i, hx.2 a (Finset.mem_filter.1 ha).2, hP a i⟩)
  rw [Finset.sum_filter_ne_zero, hx.1.2]

/-- **Montejano's theorem** (Section 1.3 of arXiv:2412.16055). Let `R 0, R 1, R 2` and
`B 0, B 1, B 2` be convex sets in a real vector space of dimension `3` such that every `R i` meets
every `B j`. There is a line that meets all sets `R i` or a line that meets all sets `B j`. The
proof applies `hasLayerPartition_of_isPrimePow` to an affine map on the simplex with a `3 × 3` array
of vertices; `ColorfulIntersections.exists_line_transversal_of_three` is the same result with a
proof from the theorem on colorful intersections and Tverberg partitions. -/
theorem exists_line_transversal (hE : finrank ℝ E = 3) {R B : Fin 3 → Set E}
    (hR : ∀ i, Convex ℝ (R i)) (hB : ∀ j, Convex ℝ (B j)) (h : ∀ i j, (R i ∩ B j).Nonempty) :
    (∃ L : AffineSubspace ℝ E, finrank ℝ L.direction = 1 ∧ ∀ i, ((L : Set E) ∩ R i).Nonempty) ∨
      ∃ L : AffineSubspace ℝ E, finrank ℝ L.direction = 1 ∧
        ∀ j, ((L : Set E) ∩ B j).Nonempty := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let e : E ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hE])
  choose P hPR hPB using h
  let Q (a : Fin 2 → Fin 3) : E := P (a 0) (a 1)
  let C : Fin 2 → Fin 3 → Set E := ![R, B]
  have hC : ∀ i v, Convex ℝ (C i v) := Fin.forall_fin_two.2 ⟨hR, hB⟩
  have hQ (a : Fin 2 → Fin 3) : ∀ i, Q a ∈ C i (a i) := Fin.forall_fin_two.2 ⟨hPR _ _, hPB _ _⟩
  obtain ⟨i, c, hc, y, hy⟩ := hasLayerPartition_of_isPrimePow (d := 3) (m := 2) (n := 3)
    Nat.prime_two.isPrimePow (by norm_num) (f := fun x => ∑ a, x a • e (Q a))
    (Continuous.continuousOn (by fun_prop))
  have hlayer : HasLayerPartition (fun x => ∑ a, x a • Q a) 2 := by
    refine ⟨i, c, hc, e.symm y, mem_iInter.2 fun j => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_iInter.1 hy j
    exact ⟨x, hx, by simp⟩
  obtain ⟨i, hi⟩ := hlayer.exists_hasTverbergPartition hQ
  have hne (v : Fin 3) : (C i v).Nonempty := ⟨Q fun _ => v, hQ (fun _ => v) i⟩
  obtain ⟨A, hA, hAC⟩ := hi.exists_transversal (r := 1) (hC i) hne (by simp)
  obtain ⟨z, hzA, -⟩ := hAC 0
  obtain ⟨W, hAW, hW⟩ := exists_le_finrank_eq A.direction hA (by omega)
  have hmain : ∃ L : AffineSubspace ℝ E, finrank ℝ L.direction = 1 ∧
      ∀ v, ((L : Set E) ∩ C i v).Nonempty := by
    refine ⟨AffineSubspace.mk' z W, by rw [AffineSubspace.direction_mk', hW], fun v => ?_⟩
    obtain ⟨x, hxA, hx⟩ := hAC v
    refine ⟨x, ?_, hx⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    exact hAW (AffineSubspace.vsub_mem_direction hxA hzA)
  revert hmain
  refine Fin.cases Or.inl (fun i => ?_) i
  obtain rfl := Fin.fin_one_eq_zero i
  exact Or.inr

end TopComb.ProductTverberg

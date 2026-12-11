module

public import TopComb.PLMfd.Polyhedron
public import TopComb.RegNbhd.Derived

@[expose] public section

/-!
# PL domination

`TopComb.exists_le_mul_of_isPLOn`: let `h, g` be PL on a compact polyhedron `Q`, with `g ≥ 0` and
`h = 0` wherever `g = 0`. Then `h ≤ L g` on `Q` for some `L ≥ 0`.

Proof: triangulate `Q` with `h` and `g` affine on the simplices. At a vertex `v`, either
`g v = 0` (then `h v = 0`) or `h v ≤ (|h v| / g v) g v`. Take `L = ∑ |h v| / g v` over the
vertices with `g v ≠ 0`, and use convex combinations.

This replaces a Hoffman-type separation bound in the proof of expansion invariance:
for neighbourhood functions `κ_F` of `F = Y ∩ C` and `ψ_Y + κ_C`, it gives
`κ_F ≤ L (ψ_Y + κ_C)`.
-/

noncomputable section

open Set Geometry

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **PL domination.** -/
theorem exists_le_mul_of_isPLOn {Q : Set E} (hQ : IsCompactPolyhedron Q) {h g : E → ℝ}
    (hh : TauCeti.IsPLOn h Q) (hg : TauCeti.IsPLOn g Q) (hg0 : ∀ x ∈ Q, 0 ≤ g x)
    (hz : ∀ x ∈ Q, g x = 0 → h x = 0) : ∃ L, 0 ≤ L ∧ ∀ x ∈ Q, h x ≤ L * g x := by
  classical
  obtain ⟨K, ⟨hKf, hKQ⟩, -, hKA⟩ := hQ.exists_triangulation (Y := fun i : Fin 0 => ∅)
    (fun i => i.elim0) (fun i => i.elim0) (f := ![h, g]) fun m => by
      fin_cases m
      exacts [hh, hg]
  set T : Finset E := hKf.toFinset.biUnion id
  have hvQ : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ Q := fun s hs v hv =>
    hKQ ▸ K.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
  have hvT : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ T := fun s hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hKf.mem_toFinset.2 hs, hv⟩
  set L : ℝ := ∑ v ∈ T.filter (fun v => g v ≠ 0), |h v| / g v
  have hterm : ∀ v ∈ T, v ∈ Q → 0 ≤ |h v| / g v := fun v _ hv =>
    div_nonneg (abs_nonneg _) (hg0 v hv)
  have hvert : ∀ s ∈ K.faces, ∀ v ∈ s, h v ≤ L * g v := by
    intro s hs v hv
    have hvq := hvQ s hs v hv
    by_cases hgv : g v = 0
    · rw [hz v hvq hgv, hgv, mul_zero]
    · have hgp : 0 < g v := (hg0 v hvq).lt_of_ne' hgv
      have h1 : |h v| / g v ≤ L := by
        refine Finset.single_le_sum (f := fun v => |h v| / g v) (fun u hu => ?_)
          (Finset.mem_filter.2 ⟨hvT s hs v hv, hgv⟩)
        obtain ⟨huT, -⟩ := Finset.mem_filter.1 hu
        obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.1 huT
        exact div_nonneg (abs_nonneg _) (hg0 u (hvQ t (hKf.mem_toFinset.1 ht) u hut))
      calc h v ≤ |h v| := le_abs_self _
        _ = |h v| / g v * g v := by field_simp
        _ ≤ L * g v := mul_le_mul_of_nonneg_right h1 hgp.le
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun v hv => by
    obtain ⟨hvT', -⟩ := Finset.mem_filter.1 hv
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hvT'
    exact div_nonneg (abs_nonneg _) (hg0 v (hvQ t (hKf.mem_toFinset.1 ht) v hvt))
  refine ⟨L, hL0, fun x hx => ?_⟩
  rw [← hKQ] at hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨Ah, hAh⟩ := hKA s hs 0
  obtain ⟨Ag, hAg⟩ := hKA s hs 1
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  have hAh' : ∀ y ∈ convexHull ℝ (s : Set E), h y = Ah y := fun y hy => by
    simpa using hAh hy
  have hAg' : ∀ y ∈ convexHull ℝ (s : Set E), g y = Ag y := fun y hy => by
    simpa using hAg hy
  have ehx : h (∑ y ∈ s, w y • y) = ∑ y ∈ s, w y • h y := by
    rw [hAh' _ hxs, TopComb.RegNbhd.affine_sum_smul Ah s w (fun y => y) hw1]
    exact Finset.sum_congr rfl fun y hy => by rw [hAh' y (subset_convexHull ℝ _ hy)]
  have egx : g (∑ y ∈ s, w y • y) = ∑ y ∈ s, w y • g y := by
    rw [hAg' _ hxs, TopComb.RegNbhd.affine_sum_smul Ag s w (fun y => y) hw1]
    exact Finset.sum_congr rfl fun y hy => by rw [hAg' y (subset_convexHull ℝ _ hy)]
  rw [ehx, egx, Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy => by
    simp only [smul_eq_mul]
    nlinarith [hvert s hs y hy, hw0 y hy]

end TopComb

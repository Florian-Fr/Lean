module

public import TopComb.GCW.CellAttachment
public import Mathlib.Topology.UnitInterval

/-!
# Extending maps and homotopies over attached equivariant cells

Let `B` be obtained from a closed subspace `A` by attaching equivariant cells `G/H_j × Dⁿ`
(`TopComb.GCellAttachment`). A family of `G`-maps out of `B`, parametrized by a locally compact
space `W`, is given by a family of `G`-maps out of `A` and, for each cell, a map
`W × Dⁿ → Y^{H_j}` agreeing on `W × ∂Dⁿ` with the map on `A` through the attaching map; the
extension exists and is unique on `W × B` (`exists_extend_prod`, `eqOn_of_extend`). This is the
pushout property of the square II(1.3) of T. tom Dieck, *Transformation Groups*, multiplied by
`W`; the product with `W` is again a pushout because `W` is locally compact.

For `W = I` this gives **tom Dieck II(1.5)**: homotopies given cellwise relative to the boundary
extend uniquely to `G`-homotopies relative to `A` (`exists_homotopy_rel`). The homotopies of the
cells are given in adjoint form, as maps `I × Dⁿ → Y^{H_j}`, which correspond to `G`-homotopies
`G/H_j × Dⁿ × I → Y` by `(gH_j, x, t) ↦ g • k_j (t, x)`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v w

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {W : Type*} [TopologicalSpace W]

omit [ContinuousSMul G X] in
/-- Uniqueness of extensions over the cells: two functions on `W × X` that agree on `W × A` and
on the images of the characteristic maps agree on `W × B`. -/
theorem eqOn_of_extend {Y W : Type*} {F F' : W × X → Y} (hA : ∀ w, ∀ x ∈ A, F (w, x) = F' (w, x))
    (hcell : ∀ j w (g : G) x, F (w, g • c.charMap j x) = F' (w, g • c.charMap j x)) :
    EqOn F F' (univ ×ˢ B) := by
  rintro ⟨w, y⟩ ⟨-, hy⟩
  by_cases hyA : y ∈ A
  · exact hA w y hyA
  · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq y hy hyA
    exact hcell j w g x

/-- **Extension over attached cells.** A family, parametrized by a locally compact space `W`, of
`G`-maps `a` on `A` and maps `k_j : W × Dⁿ → Y^{H_j}` that agree with `a ∘ φ_j` on `W × ∂Dⁿ`
extends to a family of `G`-maps on `B` (continuous on `W × B`), given on the cells by
`(w, g • φ_j x) ↦ g • k_j (w, x)`. -/
theorem exists_extend_prod (hA : IsClosed A) [LocallyCompactSpace W] (a : W × X → Y)
    (ha : ContinuousOn a (univ ×ˢ A)) (haG : ∀ (g : G) w, ∀ x ∈ A, a (w, g • x) = g • a (w, x))
    (k : c.ι → C(W × CubeDisk n, Y)) (hkfix : ∀ j, ∀ h ∈ c.isotropy j, ∀ p, h • k j p = k j p)
    (hk : ∀ j w (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → k j (w, x) = a (w, c.charMap j x)) :
    ∃ F : W × X → Y, ContinuousOn F (univ ×ˢ B) ∧
      (∀ (g : G) w, ∀ b ∈ B, F (w, g • b) = g • F (w, b)) ∧
      (∀ w, ∀ x ∈ A, F (w, x) = a (w, x)) ∧
      ∀ j w (g : G) x, F (w, g • c.charMap j x) = g • k j (w, x) := by
  classical
  have hex : ∀ y, y ∈ B → y ∉ A → ∃ q : Σ _ : c.ι, G × CubeDisk n,
      ‖(q.2.2 : Fin n → ℝ)‖ < 1 ∧ c.cellMap q.1 q.2 = y := fun y hy hyA ↦ by
    obtain ⟨j, g, x, hx, h⟩ := c.exists_eq y hy hyA
    exact ⟨⟨j, g, x⟩, hx, h⟩
  let F : W × X → Y := fun p ↦
    if hp : p.2 ∈ B ∧ p.2 ∉ A then
      (fun q : Σ _ : c.ι, G × CubeDisk n ↦ q.2.1 • k q.1 (p.1, q.2.2))
        (hex p.2 hp.1 hp.2).choose
    else a p
  have hFA : ∀ w, ∀ x ∈ A, F (w, x) = a (w, x) := fun w x hx ↦ by
    simp only [F, hx, not_true_eq_false, and_false, ↓reduceDIte]
  have hFcell : ∀ j w (g : G) x, F (w, g • c.charMap j x) = g • k j (w, x) := by
    intro j w g x
    rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
    · have hmem : g • c.charMap j x ∈ B ∧ g • c.charMap j x ∉ A :=
        ⟨c.smul_charMap_mem j g x, (c.smul_charMap_mem_base_iff j g x).not.2 hx.ne⟩
      simp only [F, hmem, not_false_eq_true, and_self, ↓reduceDIte]
      have hspec := (hex _ hmem.1 hmem.2).choose_spec
      generalize (hex _ hmem.1 hmem.2).choose = q at hspec ⊢
      obtain ⟨j', g', x'⟩ := q
      obtain ⟨hx', hxx'⟩ := hspec
      obtain ⟨rfl, rfl, h3⟩ := c.injective hx' hx hxx'
      conv_rhs => rw [← hkfix _ _ (inv_mem h3) (w, _)]
      rw [smul_smul, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · rw [hFA w _ (c.smul_mem_base g _ (c.charMap_mem_base j x hx)), haG g w _
        (c.charMap_mem_base j x hx), hk j w x hx]
  refine ⟨F, ?_, ?_, hFA, hFcell⟩
  · refine c.continuousOn_prod_of hA ?_ fun j ↦ ?_
    · exact ha.congr fun p hp ↦ hFA p.1 p.2 hp.2
    · have : (fun q : W × (G × CubeDisk n) ↦ F (q.1, c.cellMap j q.2)) =
          fun q ↦ q.2.1 • k j (q.1, q.2.2) := funext fun q ↦ hFcell j q.1 q.2.1 q.2.2
      rw [this]
      exact continuous_fst.comp continuous_snd |>.smul
        ((k j).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  · intro g w b hb
    by_cases hbA : b ∈ A
    · rw [hFA w _ (c.smul_mem_base g b hbA), hFA w b hbA, haG g w b hbA]
    · obtain ⟨j, g', x, -, rfl⟩ := c.exists_eq b hb hbA
      rw [smul_smul, hFcell, hFcell, mul_smul]

/-- **tom Dieck II(1.5).** Let `f` be a `G`-map on `B`, and for each cell `j` let `k_j` be a
homotopy `I × Dⁿ → Y^{H_j}` of `f ∘ φ_j` relative to the boundary. Then there is a `G`-homotopy
`F` of `f` on `B`, relative to `A`, given on the cells by `F (t, g • φ_j x) = g • k_j (t, x)`; it is
unique on `I × B` (`eqOn_of_extend`). -/
theorem exists_homotopy_rel (hA : IsClosed A) (f : X → Y) (hf : ContinuousOn f B)
    (hfG : ∀ (g : G), ∀ b ∈ B, f (g • b) = g • f b) (k : c.ι → C(I × CubeDisk n, Y))
    (hkfix : ∀ j, ∀ h ∈ c.isotropy j, ∀ p, h • k j p = k j p)
    (hk0 : ∀ j x, k j (0, x) = f (c.charMap j x))
    (hkrel : ∀ j t (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → k j (t, x) = f (c.charMap j x)) :
    ∃ F : I × X → Y, ContinuousOn F (univ ×ˢ B) ∧
      (∀ (g : G) t, ∀ b ∈ B, F (t, g • b) = g • F (t, b)) ∧
      (∀ b ∈ B, F (0, b) = f b) ∧ (∀ t, ∀ x ∈ A, F (t, x) = f x) ∧
      ∀ j t (g : G) x, F (t, g • c.charMap j x) = g • k j (t, x) := by
  obtain ⟨F, hFc, hFG, hFA, hFcell⟩ := c.exists_extend_prod hA (fun p ↦ f p.2)
    ((hf.mono c.subset).comp continuous_snd.continuousOn fun p hp ↦ hp.2)
    (fun g _ x hx ↦ hfG g x (c.subset hx)) k hkfix hkrel
  refine ⟨F, hFc, hFG, fun b hb ↦ ?_, hFA, hFcell⟩
  by_cases hbA : b ∈ A
  · exact hFA 0 b hbA
  · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq b hb hbA
    rw [hFcell, hk0, hfG g _ (c.charMap_mem j x)]

end GCellAttachment

end TopComb

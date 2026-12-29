module

public import TopComb.ProductTverberg.Main
public import TopComb.TolerantTverberg.Sharp.Clean

/-!
# A forbidden grid

Let the vertices of a copy of the grid `[2 q - 1]^d`, `q ≥ r` a prime power, have a common
reference label `a`, and let `g i s` be a word that differs from `a` on the grid exactly on the
level `s` in direction `i`. Then not all these words are clean on the grid:
`exists_not_isClean_grid`.
This follows from the topological product Tverberg theorem of A. F. Holmsen, G. McCourt,
D. McGinnis and S. Zerbib, `TopComb.ProductTverberg.hasLayerPartition_of_isPrimePow`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1.
-/

@[expose] public section

open Finset TopComb.ProductTverberg

namespace TopComb.TolerantTverberg

variable {V : Type} [Fintype V] [DecidableEq V] {r d q : ℕ}

/-- **The forbidden grid** (Section 5.1 of arXiv:2612.30206). Let `x` be an embedding of the grid
`[2 q - 1]^d` into the vertices, and let the word `g i s` differ from `a` at `x u` exactly if
`u i = s`. Then one of the words `g i s` is not clean on the grid. -/
theorem exists_not_isClean_grid (hq : IsPrimePow q) (hrq : r ≤ q) (hd : 1 ≤ d)
    {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V))
    (x : (Fin d → Fin (2 * q - 1)) ↪ V) (a : Fin r) (g : Fin d → Fin (2 * q - 1) → V → Fin r)
    (hg : ∀ i s u, g i s (x u) = a ↔ u i ≠ s) :
    ∃ i s, ¬ IsClean f (Kq d q) (g i s) (univ.map x) := by
  classical
  have h1q : 1 < q := hq.one_lt
  have hdim : (d + d) * (q - 1) < d * (2 * q - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1q
    have h1 : 2 * (1 + 1 + m) - 1 = 2 * m + 3 := by omega
    have h2 : 1 + 1 + m - 1 = m + 1 := by omega
    rw [h1, h2]
    nlinarith
  obtain ⟨i, c, hc, y, hy⟩ := hasLayerPartition_of_isPrimePow hq hdim
    (f := fun z => f (Function.extend x z 0)) (ContinuousOn.comp_extend x hf)
  rw [Set.mem_iInter] at hy
  -- a part with only one level
  obtain ⟨j₀, hj₀⟩ : ∃ j, #{w | c w = j} < 2 := by
    obtain ⟨j, -, hj⟩ := exists_card_fiber_lt_of_card_lt_mul
      (s := (univ : Finset (Fin (2 * q - 1)))) (t := (univ : Finset (Fin q))) (f := c) (n := 2) (by
        simp only [card_univ, Fintype.card_fin]
        omega)
    exact ⟨j, hj⟩
  obtain ⟨s, hs⟩ := hc j₀
  have hs' : ∀ w, c w = j₀ ↔ w = s := fun w => by
    refine ⟨fun hw => ?_, fun hw => hw ▸ hs⟩
    exact card_le_one.1 (Nat.lt_succ_iff.1 hj₀) w (by simp [hw]) s (by simp [hs])
  -- the slabs of the parts, numbered such that the label `a` has the number `j₀`
  let π : Fin r → Fin q := fun b => Equiv.swap (Fin.castLE hrq a) j₀ (Fin.castLE hrq b)
  have hπa : π a = j₀ := Equiv.swap_apply_left _ _
  have hπ : Function.Injective π := (Equiv.injective _).comp (Fin.castLE_injective hrq)
  let P : Fin r → Finset V := fun b => ({u | c (u i) = π b} : Finset _).map x
  have hP : ∀ {b v}, v ∈ P b ↔ ∃ u, c (u i) = π b ∧ x u = v := by
    intro b v
    simp only [P, mem_map, mem_filter, mem_univ, true_and]
  have hsub : univ.biUnion P ⊆ univ.map x :=
    biUnion_subset.2 fun b _ => map_subset_map.2 (subset_univ _)
  refine ⟨i, s, not_isClean_of_faces a P (fun b hb v hv => ?_) (fun v hv => ?_)
    (fun b b' _ _ hbb => disjoint_left.2 fun v hv hv' => ?_) hsub ?_ y fun b => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hP.1 hv
    exact (hg i s u).2 fun h => hb (hπ (by rw [hπa, ← hu, h, hs]))
  · obtain ⟨u, hu, rfl⟩ := hP.1 hv
    exact fun h => (hg i s u).1 h ((hs' _).1 (hu.trans hπa))
  · obtain ⟨u, hu, rfl⟩ := hP.1 hv
    obtain ⟨u', hu', h⟩ := hP.1 hv'
    obtain rfl := x.injective h
    exact hbb (hπ (hu.symm.trans hu'))
  · refine (card_le_card hsub).trans ?_
    rw [card_map, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact le_max_right _ _
  · obtain ⟨z, hz, hzy⟩ := hy (π b)
    have h1 : z ∈ face {u : Fin d → Fin (2 * q - 1) | c (u i) = π b} :=
      ⟨hz.1, fun u hu => by_contra fun h => hu (hz.2 u h)⟩
    have h2 : Function.extend x z 0 ∈ face (x '' {u | c (u i) = π b}) := by
      rw [← image_extend_face]
      exact ⟨z, h1, rfl⟩
    refine ⟨_, face_mono ?_ h2, hzy⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mem_coe.2 (hP.2 ⟨u, hu, rfl⟩)

end TopComb.TolerantTverberg

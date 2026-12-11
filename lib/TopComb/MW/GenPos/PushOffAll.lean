module

public import TopComb.MW.GenPos.PushOffK.Assemble

@[expose] public section

/-!
# The push-off of a sphere off an obstacle, for every `k`

**Endpoint** `TopComb.MW.LinearFrame.pushOffStmt : ∀ k, TopComb.MW.LinearFrame.PushOffStmt k`, for
the statement of `lib/TopComb/MW/LinearFrame/Bridge/PushOff.lean`. It covers every `k`, including
`k = 0, 1`.

## Route (constructive)

1. Triangulate `M` by `K` with `U = u(∂I^{k+1})` and `Ξ` full subcomplexes `J ⊆ L`
   (`TopComb.UKCollar.exists_triangulation_full_family`). Pass to barycentric coordinates on the
   vertices of `K` (`TopComb.MW.PushOffK.Bridge`). There `|J|` and `|L|` are the points supported on
   the vertices in `U` and in `Ξ`, `baryMap` does not raise dimension under preimages, and the
   coordinate links of the faces of `J` are PL spheres (their vertices are interior points of
   `M`).
2. The collar theorem (`TopComb.MW.PushOffK.exists_collar`) gives a PL embedding
   `Â : |J| × [0,1] → |K|` with `Â (z, 0) = z` that misses `|L|` and `O` at positive height and
   moves points by at most the height. Its construction uses:
   * dual cells (`TopComb.MW.PushOffK.DualCell`);
   * caps built as generic embedded cones in ball charts of the links
     (`TopComb.MW.PushOffK.Caps`, `TopComb.MW.PushOffK.ConeEmbed`), which is the constructive form of the
     connectivity of the fibres;
   * the water-filling parametrization (`TopComb.MW.PushOffK.WaterFill`).
3. `A (x, t) = baryMap (Â (β (u x), ε t))`, where `β` inverts `baryMap` on `M`, and `ε` is small
   enough to stay in the unit ball.

The dimension counts used are `k + w + 3 ≤ m` and `2k + 3 ≤ m` (the latter from `k ≤ w`).
-/

noncomputable section

open Set TopComb Geometry

namespace TopComb.MW.LinearFrame

open PushOffK

/-- **`PushOffStmt k` holds for every `k`.** -/
theorem pushOffStmt (k : ℕ) : PushOffStmt k := by
  intro s m w M Ξ O hM hkw hdim hΞ hΞdim hΞM hΞball hint hOdim u hu hinj huΞ
  have hUpoly := isCompactPolyhedron_image_cubeBd hu
  have hUΞ : u '' CubeBd (k + 1) ⊆ Ξ := image_subset_iff.2 huΞ
  obtain ⟨K, hK, J, L, hJK, hLK, hJs, hLs⟩ :=
    exists_triangulation_pair hM.1 hUpoly hΞ (hUΞ.trans hΞM) hΞM
  obtain ⟨_⟩ : Nonempty (Fintype K.vertices) := ⟨(finite_vertices hK.1).fintype⟩
  obtain ⟨_⟩ : Nonempty (DecidableEq K.vertices) := ⟨Classical.decEq _⟩
  exact pushOff_of_triangulation hM hkw hdim hΞ hΞdim hΞM hΞball hint hOdim hu hinj huΞ hK hJK
    hLK hJs hLs

/-- `PushOffStmt k` for `k ≥ 2`. -/
theorem pushOffStmt_of_two_le (k : ℕ) (_ : 2 ≤ k) : PushOffStmt k := pushOffStmt k

end TopComb.MW.LinearFrame

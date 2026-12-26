module

public import TopComb.PLMfd.LinearSimplicial
public import TopComb.Polytope.PolyhedralComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeFaceGeometry
public import TauCeti.Analysis.Convex.Exposed

/-!
# Cutting a polyhedral complex by a hyperplane

Let `Γ` be a finite complex of convex polytopes in a finite-dimensional normed space `E`, and let
`h` be a continuous affine function on `E`. A polytope `c` is *cut* by `h` if `h` takes a positive
and a negative value on `c`; it is then divided into `half h c = {x ∈ c | 0 ≤ h x}`,
`half (-h) c = {x ∈ c | h x ≤ 0}` and `wall h c = {x ∈ c | h x = 0}`.

* `TopComb.StellarMoves.geometricOfInterior`: a family of nonempty polytopes that contains the
  nonempty faces of its members is a polyhedral complex if a member that contains a relative
  interior point of another member contains this member.
* `TopComb.StellarMoves.cutFamily Γ h U`: the cells of `Γ`, where the cells in the set `U` are
  replaced by their three parts.
* `TopComb.StellarMoves.cutComplex`: if `U` is the set of all cells that are cut by `h`, the result
  is a polyhedral complex with the same union.
-/

@[expose] public section

open Set Topology PaperLib

namespace TopComb.StellarMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E →ᴬ[ℝ] ℝ} {c d : Set E} {x : E}

/-! ### The parts of a polytope -/

/-- The affine function `h` takes a positive and a negative value on `c`. -/
def IsCut (h : E →ᴬ[ℝ] ℝ) (c : Set E) : Prop := (∃ x ∈ c, 0 < h x) ∧ ∃ x ∈ c, h x < 0

/-- The part of `c` on the nonnegative side of `h`. -/
def half (h : E →ᴬ[ℝ] ℝ) (c : Set E) : Set E := {x | x ∈ c ∧ 0 ≤ h x}

/-- The part of `c` on the hyperplane `h = 0`. -/
def wall (h : E →ᴬ[ℝ] ℝ) (c : Set E) : Set E := {x | x ∈ c ∧ h x = 0}

theorem isCut_neg : IsCut (-h) c ↔ IsCut h c := by
  simp [IsCut, and_comm]

theorem wall_neg : wall (-h) c = wall h c := by
  ext x; simp [wall]

theorem IsCut.mono (hc : IsCut h c) (hcd : c ⊆ d) : IsCut h d :=
  ⟨hc.1.imp fun _ hx => ⟨hcd hx.1, hx.2⟩, hc.2.imp fun _ hx => ⟨hcd hx.1, hx.2⟩⟩

theorem half_subset : half h c ⊆ c := fun _ hx => hx.1

theorem wall_subset : wall h c ⊆ c := fun _ hx => hx.1

theorem wall_subset_half : wall h c ⊆ half h c := fun _ hx => ⟨hx.1, hx.2.ge⟩

theorem half_mono (hcd : c ⊆ d) : half h c ⊆ half h d := fun _ hx => ⟨hcd hx.1, hx.2⟩

theorem half_union_half (h : E →ᴬ[ℝ] ℝ) (c : Set E) : half h c ∪ half (-h) c = c := by
  ext x
  simp only [half, mem_union, mem_ofPred_eq, ContinuousAffineMap.neg_apply, Left.nonneg_neg_iff]
  have := le_total 0 (h x)
  tauto

theorem half_inter_half (h : E →ᴬ[ℝ] ℝ) (c : Set E) : half h c ∩ half (-h) c = wall h c := by
  ext x
  simp only [half, wall, mem_inter_iff, mem_ofPred_eq, ContinuousAffineMap.neg_apply,
    Left.nonneg_neg_iff]
  exact ⟨fun hx => ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩, fun hx => ⟨⟨hx.1, hx.2.ge⟩, hx.1, hx.2.le⟩⟩

theorem half_eq_inter : half h c = c ∩ (h : E →ᵃ[ℝ] ℝ) ⁻¹' Ici 0 := rfl

theorem wall_eq_inter : wall h c = c ∩ (h : E →ᵃ[ℝ] ℝ) ⁻¹' {0} := rfl

theorem isConvexPolyhedron_half (hc : TauCeti.IsConvexPolyhedron c) :
    TauCeti.IsConvexPolyhedron (half h c) := by
  have : half h c = c ∩ {x | (-h) x ≤ 0} := by ext x; simp [half]
  rw [this]
  exact hc.inter (TauCeti.isConvexPolyhedron_setOf_le _)

theorem isConvexPolyhedron_wall (hc : TauCeti.IsConvexPolyhedron c) :
    TauCeti.IsConvexPolyhedron (wall h c) := by
  rw [← half_inter_half]
  exact (isConvexPolyhedron_half hc).inter (isConvexPolyhedron_half hc)

/-- A relative interior point of a cut convex set on the hyperplane. -/
theorem IsCut.exists_eq_zero [FiniteDimensional ℝ E] (hc : IsCut h c) (hconv : Convex ℝ c) :
    ∃ z ∈ intrinsicInterior ℝ c, h z = 0 := by
  obtain ⟨⟨a, ha, ha0⟩, b, hb, hb0⟩ := hc
  obtain ⟨p, hp⟩ := (show c.Nonempty from ⟨a, ha⟩).intrinsicInterior hconv
  have key : ∀ w ∈ c, h p * h w < 0 → ∃ z ∈ intrinsicInterior ℝ c, h z = 0 := by
    intro w hw hlt
    have hne : h p - h w ≠ 0 := by
      intro h0
      have : h p = h w := by linarith
      rw [this] at hlt
      nlinarith [mul_self_nonneg (h w)]
    refine ⟨AffineMap.lineMap p w (h p / (h p - h w)), ?_, ?_⟩
    · refine mem_intrinsicInterior_of_mem_openSegment hconv hp hw (lineMap_mem_openSegment ?_ ?_)
      · rcases lt_or_gt_of_ne (show h p ≠ 0 by rintro h0; simp [h0] at hlt) with h1 | h1
        · have : 0 < h w := by nlinarith
          exact div_pos_of_neg_of_neg h1 (by linarith)
        · have : h w < 0 := by nlinarith
          exact div_pos h1 (by linarith)
      · rcases lt_or_gt_of_ne (show h p ≠ 0 by rintro h0; simp [h0] at hlt) with h1 | h1
        · have : 0 < h w := by nlinarith
          rw [div_lt_one_of_neg (by linarith)]
          linarith
        · have : h w < 0 := by nlinarith
          rw [div_lt_one (by linarith)]
          linarith
    · have := (h : E →ᵃ[ℝ] ℝ).apply_lineMap p w (h p / (h p - h w))
      simp only [ContinuousAffineMap.coe_toAffineMap] at this
      rw [this, AffineMap.lineMap_apply_ring']
      field_simp
      ring
  rcases lt_trichotomy (h p) 0 with h1 | h1 | h1
  · exact key a ha (by nlinarith)
  · exact ⟨p, hp, h1⟩
  · exact key b hb (by nlinarith)

theorem IsCut.exists_pos [FiniteDimensional ℝ E] (hc : IsCut h c) (hconv : Convex ℝ c) :
    ∃ z ∈ intrinsicInterior ℝ c, 0 < h z := by
  obtain ⟨z, hz, hz0⟩ := hc.exists_eq_zero hconv
  obtain ⟨⟨a, ha, ha0⟩, -⟩ := hc
  refine ⟨AffineMap.lineMap z a (1 / 2 : ℝ), mem_intrinsicInterior_of_mem_openSegment hconv hz ha
    (lineMap_mem_openSegment (by norm_num) (by norm_num)), ?_⟩
  have := (h : E →ᵃ[ℝ] ℝ).apply_lineMap z a (1 / 2 : ℝ)
  simp only [ContinuousAffineMap.coe_toAffineMap] at this
  rw [this, AffineMap.lineMap_apply_ring', hz0]
  linarith

theorem mem_intrinsicInterior_Ici {y : ℝ} : y ∈ intrinsicInterior ℝ (Ici (0 : ℝ)) ↔ 0 < y := by
  constructor
  · intro hy
    obtain ⟨ε, hε, hε0⟩ := ((eventually_add_smul_sub_mem hy
      (show y + 1 ∈ Ici (0 : ℝ) from by
        have : (0 : ℝ) ≤ y := intrinsicInterior_subset hy
        simp only [mem_Ici]; linarith)).and self_mem_nhdsWithin).exists
    have : (0 : ℝ) < ε := hε0
    simp only [smul_eq_mul, mem_Ici] at hε
    linarith
  · intro hy
    exact interior_subset_intrinsicInterior (by simpa using hy)

/-- The relative interior of one half of a cut convex set. -/
theorem IsCut.mem_intrinsicInterior_half [FiniteDimensional ℝ E] (hc : IsCut h c)
    (hconv : Convex ℝ c) :
    x ∈ intrinsicInterior ℝ (half h c) ↔ x ∈ intrinsicInterior ℝ c ∧ 0 < h x := by
  rw [half_eq_inter, intrinsicInterior_inter_preimage _ hconv (convex_Ici 0),
    mem_intrinsicInterior_Ici]
  · rfl
  · obtain ⟨z, hz, hz0⟩ := hc.exists_pos hconv
    exact ⟨z, hz, mem_intrinsicInterior_Ici.2 hz0⟩

/-- The relative interior of the wall of a cut convex set. -/
theorem IsCut.mem_intrinsicInterior_wall [FiniteDimensional ℝ E] (hc : IsCut h c)
    (hconv : Convex ℝ c) :
    x ∈ intrinsicInterior ℝ (wall h c) ↔ x ∈ intrinsicInterior ℝ c ∧ h x = 0 := by
  rw [wall_eq_inter, intrinsicInterior_inter_preimage _ hconv (convex_singleton 0),
    intrinsicInterior_singleton]
  · rfl
  · obtain ⟨z, hz, hz0⟩ := hc.exists_eq_zero hconv
    exact ⟨z, hz, by rw [intrinsicInterior_singleton]; exact hz0⟩

/-- If `h ≥ 0` on a convex set and `h` vanishes at a relative interior point, then `h = 0`. -/
theorem eq_zero_of_mem_intrinsicInterior (hx : x ∈ intrinsicInterior ℝ c)
    (hx0 : h x = 0) (hh : ¬ IsCut h c) {y : E} (hy : y ∈ c) : h y = 0 := by
  obtain ⟨ε, hε, hε0⟩ := ((eventually_add_smul_sub_mem hx hy).and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hε0
  have h1 : h (x + ε • (x - y)) = h x + ε • (h x - h y) := affine_add_smul_sub (h : E →ᵃ[ℝ] ℝ) x y ε
  rw [hx0, smul_eq_mul, zero_add, zero_sub] at h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h2 | h2
  · exact hh ⟨⟨_, hε, by rw [h1]; nlinarith⟩, y, hy, h2⟩
  · exact hh ⟨⟨y, hy, h2⟩, _, hε, by rw [h1]; nlinarith⟩

/-- A set that is not cut and contains a point with `h > 0` lies on the nonnegative side. -/
theorem nonneg_of_not_isCut (hh : ¬ IsCut h c) (hx : x ∈ c) (hx0 : 0 < h x) {y : E} (hy : y ∈ c) :
    0 ≤ h y := not_lt.1 fun hlt => hh ⟨⟨x, hx, hx0⟩, y, hy, hlt⟩

/-! ### Polyhedral complexes from relative interiors -/

variable [FiniteDimensional ℝ E]

/-- A family of nonempty polytopes that contains the nonempty faces of its members is a polyhedral
complex if every member that contains a relative interior point of a member `P` contains `P`. -/
def geometricOfInterior (𝒞 : Set (Set E)) (hne : ∀ P ∈ 𝒞, P.Nonempty)
    (hpoly : ∀ P ∈ 𝒞, Convex.IsPolytope P)
    (hface : ∀ P ∈ 𝒞, ∀ F, Convex.IsFace P F → F.Nonempty → F ∈ 𝒞)
    (hint : ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, ∀ x ∈ intrinsicInterior ℝ P, x ∈ Q → P ⊆ Q) :
    GeometricPolyhedralComplex E where
  cells := 𝒞
  nonempty h := hne _ h
  isPolytope h := hpoly _ h
  mem_of_isFace h hF hF' := hface _ h _ hF hF'
  isFace_inter {P Q} hP hQ := by
    rw [(hpoly P hP).isFace_iff_isExtreme ((hpoly P hP).convex.inter (hpoly Q hQ).convex)]
    refine ⟨inter_subset_left, fun x hx y hy z hz hxy => ?_⟩
    have hM := Convex.isFace_minimalFace (hpoly P hP) hz.1
    have hMQ : Convex.minimalFace P z ⊆ Q :=
      hint _ (hface P hP _ hM ⟨z, Convex.mem_minimalFace P z⟩) Q hQ z
        (Convex.mem_intrinsicInterior_minimalFace (hpoly P hP) hz.1) hz.2
    exact ⟨hx, hMQ (hM.isExtreme.left_mem_of_mem_openSegment hx hy
        (Convex.mem_minimalFace P z) hxy)⟩

variable (Γ : GeometricPolyhedralComplex E)

omit [FiniteDimensional ℝ E] in
/-- A cell that contains a relative interior point of a cell `c` contains `c`. -/
theorem subset_of_mem_intrinsicInterior_cell (hc : c ∈ Γ.cells) (hd : d ∈ Γ.cells)
    (hx : x ∈ intrinsicInterior ℝ c) (hxd : x ∈ d) : c ⊆ d := by
  have hx' : x ∈ c ∩ d := ⟨intrinsicInterior_subset hx, hxd⟩
  exact inter_eq_left.1 (IsExposed.eq_of_mem_intrinsicInterior (Γ.isFace_inter hc hd) hx' hx)

omit [FiniteDimensional ℝ E] in
theorem mem_polytopeFaces_iff_cell (hc : c ∈ Γ.cells) :
    d ∈ polytopeFaces c ↔ d ∈ Γ.cells ∧ d ⊆ c := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Γ.mem_of_isFace hc h1 h2, h1.subset⟩
  · rintro ⟨h1, h2⟩
    have := Γ.isFace_inter hc h1
    rw [inter_eq_right.2 h2] at this
    exact ⟨this, Γ.nonempty h1⟩

omit [FiniteDimensional ℝ E] in
theorem mem_polytopeProperFaces_iff_cell (hc : c ∈ Γ.cells) :
    d ∈ polytopeProperFaces c ↔ d ∈ Γ.cells ∧ d ⊂ c := by
  have := mem_polytopeFaces_iff_cell Γ (d := d) hc
  rw [mem_polytopeFaces_iff] at this
  rw [mem_polytopeProperFaces_iff, ← and_assoc, this, and_assoc, ssubset_iff_subset_ne]

/-- Every point of a cell is a relative interior point of a face. -/
theorem exists_cell_intrinsicInterior (hc : c ∈ Γ.cells) (hx : x ∈ c) :
    ∃ d ∈ Γ.cells, d ⊆ c ∧ x ∈ intrinsicInterior ℝ d := by
  have hF := Convex.isFace_minimalFace (Γ.isPolytope hc) hx
  exact ⟨_, Γ.mem_of_isFace hc hF ⟨x, Convex.mem_minimalFace c x⟩, hF.subset,
    Convex.mem_intrinsicInterior_minimalFace (Γ.isPolytope hc) hx⟩

/-! ### Cut families -/

variable (h)

/-- The cells of `Γ`, where the cells in `U` are replaced by their halves and walls. -/
def cutFamily (U : Set (Set E)) : Set (Set E) :=
  {d | (d ∈ Γ.cells ∧ d ∉ U) ∨ ∃ c ∈ U, d = half h c ∨ d = half (-h) c ∨ d = wall h c}

/-- The cells of `Γ` that are cut by `h`. -/
def cutCells : Set (Set E) := {c ∈ Γ.cells | IsCut h c}

variable {h Γ}

theorem isPolytope_of_poly {P : Set E} (hc : IsCompact P) (hp : TauCeti.IsConvexPolyhedron P)
    (hne : P.Nonempty) : Convex.IsPolytope P :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.1 ⟨hne, hc, hp⟩).2

theorem isConvexPolyhedron_cell (hc : c ∈ Γ.cells) : TauCeti.IsConvexPolyhedron c :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.2
    ⟨Γ.nonempty hc, Γ.isPolytope hc⟩).isConvexPolyhedron

omit [FiniteDimensional ℝ E] in
theorem cell_convex (hc : c ∈ Γ.cells) : Convex ℝ c := (Γ.isPolytope hc).convex

theorem isPolytope_half (hc : c ∈ cutCells h Γ) : Convex.IsPolytope (half h c) := by
  refine isPolytope_of_poly ?_ (isConvexPolyhedron_half (isConvexPolyhedron_cell hc.1)) ?_
  · exact (Γ.isPolytope hc.1).isCompact.inter_right (isClosed_Ici.preimage h.continuous)
  · obtain ⟨⟨a, ha, ha0⟩, -⟩ := hc.2
    exact ⟨a, ha, ha0.le⟩

omit [FiniteDimensional ℝ E] in
theorem mem_cutCells_neg : c ∈ cutCells (-h) Γ ↔ c ∈ cutCells h Γ := by
  simp [cutCells, isCut_neg]

theorem nonempty_wall (hc : c ∈ cutCells h Γ) : (wall h c).Nonempty := by
  obtain ⟨z, hz, hz0⟩ := hc.2.exists_eq_zero (cell_convex hc.1)
  exact ⟨z, intrinsicInterior_subset hz, hz0⟩

theorem isPolytope_wall (hc : c ∈ cutCells h Γ) : Convex.IsPolytope (wall h c) := by
  refine isPolytope_of_poly ?_ (isConvexPolyhedron_wall (isConvexPolyhedron_cell hc.1))
    (nonempty_wall hc)
  exact (Γ.isPolytope hc.1).isCompact.inter_right (isClosed_singleton.preimage h.continuous)

/-- **Parents.** Every member of a cut family lies in a cell `p` of `Γ`; its relative interior
points are relative interior points of `p`, and it is `p` or one of the parts of `p`. -/
theorem exists_parent {U : Set (Set E)} (hU : U ⊆ cutCells h Γ) (hd : d ∈ cutFamily h Γ U) :
    ∃ p ∈ Γ.cells, d ⊆ p ∧ intrinsicInterior ℝ d ⊆ intrinsicInterior ℝ p ∧
      ((p ∉ U ∧ d = p) ∨ (p ∈ U ∧ (d = half h p ∨ d = half (-h) p ∨ d = wall h p))) := by
  rcases hd with ⟨hd, hdU⟩ | ⟨c, hcU, hd⟩
  · exact ⟨d, hd, Subset.rfl, Subset.rfl, .inl ⟨hdU, rfl⟩⟩
  · have hc := hU hcU
    have hconv := cell_convex hc.1
    refine ⟨c, hc.1, ?_, ?_, .inr ⟨hcU, hd⟩⟩
    · rcases hd with rfl | rfl | rfl
      exacts [half_subset, half_subset, wall_subset]
    · rcases hd with rfl | rfl | rfl
      · exact fun x hx => ((hc.2.mem_intrinsicInterior_half hconv).1 hx).1
      · exact fun x hx => (((isCut_neg.2 hc.2).mem_intrinsicInterior_half hconv).1 hx).1
      · exact fun x hx => ((hc.2.mem_intrinsicInterior_wall hconv).1 hx).1

/-- A face of one half of a cut cell belongs to the cut complex. -/
theorem mem_cutFamily_of_isFace_half (hc : c ∈ cutCells h Γ) {F : Set E}
    (hF : Convex.IsFace (half h c) F) (hne : F.Nonempty) :
    F ∈ cutFamily h Γ (cutCells h Γ) := by
  have hcP := isPolytope_half hc
  have hFconv : Convex ℝ F := hF.convex hcP.convex
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hFconv
  have hxF := intrinsicInterior_subset hx
  have hxc := (hF.subset hxF).1
  obtain ⟨G, hG, hGc, hxG⟩ := exists_cell_intrinsicInterior Γ hc.1 hxc
  have hGface : Convex.IsFace c G := ((mem_polytopeFaces_iff_cell Γ hc.1).2 ⟨hG, hGc⟩).1
  -- `F` lies in `G`, since it contains a relative interior point of `F`
  have hFG : F ⊆ G := by
    have hext : IsExposed ℝ F (G ∩ F) := IsExposed.inter_of_subset hGface
      (hF.subset.trans half_subset)
    have := IsExposed.eq_of_mem_intrinsicInterior hext ⟨intrinsicInterior_subset hxG, hxF⟩ hx
    exact inter_eq_right.1 this
  -- a convex subset of the half with relative interior point `x` lies in `F`
  have hsub : ∀ S : Set E, S ⊆ half h c → x ∈ intrinsicInterior ℝ S → S ⊆ F := by
    intro S hS hxS
    have hext : IsExposed ℝ S (F ∩ S) := IsExposed.inter_of_subset hF hS
    have := IsExposed.eq_of_mem_intrinsicInterior hext ⟨hxF, intrinsicInterior_subset hxS⟩ hxS
    exact inter_eq_right.1 this
  have hGconv := cell_convex hG
  rcases (hF.subset hxF).2.lt_or_eq with hpos | hzero
  · have hFhalf : F ⊆ half h G := fun y hy => ⟨hFG hy, (hF.subset hy).2⟩
    by_cases hcut : IsCut h G
    · refine .inr ⟨G, ⟨hG, hcut⟩, .inl (hFhalf.antisymm (hsub _ (half_mono hGc) ?_))⟩
      exact (hcut.mem_intrinsicInterior_half hGconv).2 ⟨hxG, hpos⟩
    · refine .inl ⟨?_, fun hc' => ?_⟩
      · have : F = G := hFG.antisymm (hsub _ (fun y hy =>
          ⟨hGc hy, nonneg_of_not_isCut hcut (intrinsicInterior_subset hxG) hpos hy⟩) hxG)
        exact this ▸ hG
      · exact hcut (hc'.2.mono hFG)
  · have hzero : h x = 0 := hzero.symm
    have hFcut : ¬ IsCut h F := fun hF' => by
      obtain ⟨-, y, hy, hy0⟩ := hF'
      exact absurd (hF.subset hy).2 (not_le.2 hy0)
    have hFwall : F ⊆ wall h G := fun y hy =>
      ⟨hFG hy, eq_zero_of_mem_intrinsicInterior hx hzero hFcut hy⟩
    by_cases hcut : IsCut h G
    · refine .inr ⟨G, ⟨hG, hcut⟩, .inr (.inr (hFwall.antisymm (hsub _ ?_ ?_)))⟩
      · exact wall_subset_half.trans (half_mono hGc)
      · exact (hcut.mem_intrinsicInterior_wall hGconv).2 ⟨hxG, hzero⟩
    · refine .inl ⟨?_, fun hc' => hFcut hc'.2⟩
      have : F = G := hFG.antisymm (hsub _ (fun y hy =>
        ⟨hGc hy, (eq_zero_of_mem_intrinsicInterior hxG hzero hcut hy).ge⟩) hxG)
      exact this ▸ hG

omit [FiniteDimensional ℝ E] in
theorem cutFamily_neg {U : Set (Set E)} : cutFamily (-h) Γ U = cutFamily h Γ U := by
  ext d
  simp only [cutFamily, neg_neg, wall_neg, mem_ofPred_eq]
  refine or_congr Iff.rfl (exists_congr fun c => and_congr Iff.rfl ?_)
  tauto

omit [FiniteDimensional ℝ E] in
theorem cutCells_neg : cutCells (-h) Γ = cutCells h Γ := by
  ext c; exact mem_cutCells_neg

theorem isFace_wall (hc : c ∈ cutCells h Γ) : Convex.IsFace (half h c) (wall h c) := by
  rw [(isPolytope_half hc).isFace_iff_isExtreme (isPolytope_wall hc).convex]
  refine ⟨wall_subset_half, fun x hx y hy z hz hxy => ⟨hx.1, ?_⟩⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxy
  have h1 := Convex.combo_affine_apply (f := (h : E →ᵃ[ℝ] ℝ)) (x := x) (y := y) hab
  have h2 : a • h x + b • h y = 0 := by rw [← hz.2]; exact h1.symm
  simp only [smul_eq_mul] at h2
  nlinarith [hx.2, hy.2, mul_nonneg ha.le hx.2, mul_nonneg hb.le hy.2]

variable (h Γ) in
/-- **The cut complex.** All cells that are cut by `h` are divided into two halves and a wall. -/
def cutComplex : GeometricPolyhedralComplex E :=
  geometricOfInterior (cutFamily h Γ (cutCells h Γ))
    (by
      rintro P (⟨hP, -⟩ | ⟨c, hc, rfl | rfl | rfl⟩)
      · exact Γ.nonempty hP
      · exact (nonempty_wall hc).mono wall_subset_half
      · exact (nonempty_wall (mem_cutCells_neg.2 hc)).mono wall_subset_half
      · exact nonempty_wall hc)
    (by
      rintro P (⟨hP, -⟩ | ⟨c, hc, rfl | rfl | rfl⟩)
      · exact Γ.isPolytope hP
      · exact isPolytope_half hc
      · exact isPolytope_half (mem_cutCells_neg.2 hc)
      · exact isPolytope_wall hc)
    (by
      rintro P (⟨hP, hcut⟩ | ⟨c, hc, rfl | rfl | rfl⟩) F hF hne
      · exact .inl ⟨Γ.mem_of_isFace hP hF hne, fun hF' => hcut ⟨hP, hF'.2.mono hF.subset⟩⟩
      · exact mem_cutFamily_of_isFace_half hc hF hne
      · rw [← cutFamily_neg, ← cutCells_neg]
        exact mem_cutFamily_of_isFace_half (mem_cutCells_neg.2 hc) hF hne
      · exact mem_cutFamily_of_isFace_half hc
          (Convex.IsFace.trans (isPolytope_half hc) (isFace_wall hc) hF) hne)
    (by
      intro P hP Q hQ x hx hxQ
      obtain ⟨p, hp, hPp, hint, hP'⟩ := exists_parent Subset.rfl hP
      obtain ⟨q, hq, hQq, -, hQ'⟩ := exists_parent Subset.rfl hQ
      have hpq : p ⊆ q := subset_of_mem_intrinsicInterior_cell Γ hp hq (hint hx) (hQq hxQ)
      have hxp := hint hx
      -- the sign of `h` on `P` is determined by its sign at `x`
      have hpos : 0 < h x → ∀ y ∈ P, 0 ≤ h y := by
        intro h0 y hy
        rcases hP' with ⟨hpU, rfl⟩ | ⟨hpU, rfl | rfl | rfl⟩
        · exact nonneg_of_not_isCut (fun hc => hpU ⟨hp, hc⟩) (intrinsicInterior_subset hx) h0 hy
        · exact hy.2
        · exact absurd (intrinsicInterior_subset hx).2 (by simpa using h0)
        · exact hy.2.ge
      have hneg : h x < 0 → ∀ y ∈ P, h y ≤ 0 := by
        intro h0 y hy
        rcases hP' with ⟨hpU, rfl⟩ | ⟨hpU, rfl | rfl | rfl⟩
        · have := nonneg_of_not_isCut (h := -h) (fun hc => hpU ⟨hp, isCut_neg.1 hc⟩)
            (intrinsicInterior_subset hx) (by simpa using h0) hy
          simpa using this
        · exact absurd (intrinsicInterior_subset hx).2 (by simpa using h0)
        · simpa using hy.2
        · exact hy.2.le
      have hzero : h x = 0 → ∀ y ∈ P, h y = 0 := by
        intro h0 y hy
        rcases hP' with ⟨hpU, rfl⟩ | ⟨hpU, rfl | rfl | rfl⟩
        · exact eq_zero_of_mem_intrinsicInterior hx h0 (fun hc => hpU ⟨hp, hc⟩) hy
        · exact absurd ((hpU.2.mem_intrinsicInterior_half (cell_convex hp)).1 hx).2 (by simp [h0])
        · exact absurd (((isCut_neg.2 hpU.2).mem_intrinsicInterior_half (cell_convex hp)).1 hx).2
            (by simp [h0])
        · exact hy.2
      rcases hQ' with ⟨-, rfl⟩ | ⟨-, rfl | rfl | rfl⟩
      · exact hPp.trans hpq
      · refine fun y hy => ⟨hpq (hPp hy), ?_⟩
        rcases (show 0 ≤ h x from hxQ.2).lt_or_eq with h0 | h0
        · exact hpos h0 y hy
        · exact (hzero h0.symm y hy).ge
      · refine fun y hy => ⟨hpq (hPp hy), ?_⟩
        have hx' : h x ≤ 0 := by simpa using hxQ.2
        rcases hx'.lt_or_eq with h0 | h0
        · simpa using hneg h0 y hy
        · simp [hzero h0 y hy]
      · exact fun y hy => ⟨hpq (hPp hy), hzero hxQ.2 y hy⟩)

@[simp]
theorem cells_cutComplex : (cutComplex h Γ).cells = cutFamily h Γ (cutCells h Γ) := rfl

omit [FiniteDimensional ℝ E] in
theorem finite_cutFamily (hfin : Γ.cells.Finite) {U : Set (Set E)} (hU : U ⊆ cutCells h Γ) :
    (cutFamily h Γ U).Finite := by
  have hUf : U.Finite := hfin.subset fun c hc => (hU hc).1
  refine (hfin.union (((hUf.image (half h)).union (hUf.image (half (-h)))).union
    (hUf.image (wall h)))).subset ?_
  rintro d (⟨hd, -⟩ | ⟨c, hc, rfl | rfl | rfl⟩)
  · exact .inl hd
  · exact .inr (.inl (.inl ⟨c, hc, rfl⟩))
  · exact .inr (.inl (.inr ⟨c, hc, rfl⟩))
  · exact .inr (.inr ⟨c, hc, rfl⟩)

/-- The cut complex has the same union. -/
theorem sUnion_cutComplex : ⋃₀ (cutComplex h Γ).cells = ⋃₀ Γ.cells := by
  apply Subset.antisymm
  · rintro x ⟨d, hd, hx⟩
    obtain ⟨p, hp, hdp, -⟩ := exists_parent Subset.rfl hd
    exact ⟨p, hp, hdp hx⟩
  · rintro x ⟨c, hc, hx⟩
    by_cases hcut : IsCut h c
    · rw [← half_union_half h c] at hx
      rcases hx with hx | hx
      · exact ⟨_, .inr ⟨c, ⟨hc, hcut⟩, .inl rfl⟩, hx⟩
      · exact ⟨_, .inr ⟨c, ⟨hc, hcut⟩, .inr (.inl rfl)⟩, hx⟩
    · exact ⟨c, .inl ⟨hc, fun hc' => hcut hc'.2⟩, hx⟩

/-- No cell of the cut complex is cut by `h`. -/
theorem not_isCut_of_mem_cutComplex (hd : d ∈ (cutComplex h Γ).cells) : ¬ IsCut h d := by
  rcases hd with ⟨hd, hcut⟩ | ⟨c, hc, rfl | rfl | rfl⟩
  · exact fun hd' => hcut ⟨hd, hd'⟩
  · rintro ⟨-, y, hy, hy0⟩
    exact absurd hy.2 (not_le.2 hy0)
  · rintro ⟨⟨y, hy, hy0⟩, -⟩
    exact absurd hy.2 (by simpa using hy0)
  · rintro ⟨⟨y, hy, hy0⟩, -⟩
    exact hy0.ne' hy.2

end TopComb.StellarMoves

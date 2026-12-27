module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.Zones.ZoneTheorem
public import TopComb.Combinatorics.DeletionRecurrence

/-!
# Chapter 6: The zone theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.4, pp. 146–150.

An arrangement in `ℝ^d` is given by affine forms `f_1, …, f_n`, and its hyperplanes are the zero
sets. The set `faces f` consists of the sign vectors of the faces, `faceSet f σ` is the face with
the sign vector `σ`, and `faceDim f σ` is its dimension. The set `regions f` consists of the sign
vectors of the cells, and `σ ≤ₛ τ` says that `σ` is the sign vector of a face of the cell `τ`.

For a set `G`, `zone f G` is the set of the faces that contain a point `x` for which there is a
point `y` of `G` such that no hyperplane meets the open segment from `x` to `y`. The set
`cellsMeeting f G` consists of the cells that have a point in common with `G`. A hyperplane is given
by an affine form `g` that is not constant, and that the hyperplane is in general position with
respect to a simple arrangement is written as `IsGeneralPosition fun o : Option _ => o.elim g f`.
-/

public section

open Finset Module TopComb TopComb.AffineArrangement
open scoped TopComb.SignVector Nat

namespace LecturesOnDiscreteGeometry

variable {n d : ℕ}

private theorem coe_hyperplane (g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    {x | g x = 0} = (hyperplane g : Set (EuclideanSpace ℝ (Fin d))) :=
  Set.ext fun _ => mem_hyperplane.symm

private theorem zone_eq_facesOfCellsMeeting {f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (hF : IsGeneralPosition fun o : Option (Fin n) => o.elim g f) :
    zone f {x | g x = 0} = facesOfCellsMeeting f (hyperplane g) := by
  rw [coe_hyperplane]
  exact hF.zone_eq

/-- **Definition of the zone** (p. 146). Whether a face sees the set `G` does not depend on the
point of the face: if `x` is any point of the face `σ`, then the face belongs to the zone of `G` if
and only if there is a point `y` of `G` such that no hyperplane meets the open segment from `x` to
`y`. If the hyperplanes and the hyperplane `g = 0` are in general position, then a face `σ` belongs
to the zone of `g = 0` if and only if `g = 0` contains a point that lies on the same side as the
face of all hyperplanes that do not contain the face. -/
theorem page_146_zone (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (∀ (G : Set (EuclideanSpace ℝ (Fin d))) (σ : Fin n → SignType), ∀ x ∈ faceSet f σ,
      (σ ∈ zone f G ↔ ∃ y ∈ G, ∀ z ∈ openSegment ℝ x y, ∀ i, f i z ≠ 0)) ∧
    ∀ g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      IsGeneralPosition (fun o : Option (Fin n) => o.elim g f) → ∀ σ ∈ faces f,
        (σ ∈ zone f {x | g x = 0} ↔
          ∃ y, g y = 0 ∧ ∀ i, σ i ≠ 0 → SignType.sign (f i y) = σ i) := by
  refine ⟨fun G σ x hx => mem_zone_iff_of_mem_faceSet hx, fun g hF σ hσ => ?_⟩
  rw [zone_eq_facesOfCellsMeeting hF]
  exact hF.mem_facesOfCellsMeeting_iff.trans (and_iff_right hσ)

/-- **Theorem 6.4.1, the zone theorem** (p. 146). In an arrangement of `n ≥ 1` hyperplanes in `ℝ^d`
the zone of a hyperplane `g = 0` has at most `24 ^ d (d - 1)! n ^ (d - 1)` faces, of all dimensions
together. The arrangement need not be simple, and the hyperplane `g = 0` may belong to it. -/
theorem theorem_6_4_1 (hn : 1 ≤ n) (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (hg : g.linear ≠ 0) :
    {σ ∈ faces f | ∃ x ∈ faceSet f σ, ∃ y, g y = 0 ∧
      ∀ z ∈ openSegment ℝ x y, ∀ i, f i z ≠ 0}.ncard ≤ 24 ^ d * (d - 1)! * n ^ (d - 1) := by
  cases d with
  | zero => exact absurd (LinearMap.ext fun v => by rw [Subsingleton.elim v 0]; simp) hg
  | succ m =>
    have h := ncard_zone_le f hg (m := m) finrank_euclideanSpace_fin (by rwa [Fintype.card_fin])
    rw [← coe_hyperplane, Fintype.card_fin] at h
    exact h

/-- **The cells of the zone** (p. 147). Let the hyperplane `g = 0` in `ℝ^(d+1)` be the image of
`ℝ^d` under the affine map `ψ`. The cells that meet the hyperplane are the cells of the arrangement
in `ℝ^d` that is induced by `ψ`, and there are at most `C(n, 0) + ⋯ + C(n, d)` of them. In general
position they are all cells of the zone. For every arrangement and every hyperplane `g = 0` the zone
has at most twice this number of cells. -/
theorem page_147_cells (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    {g : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ} (hg : g.linear ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hr : Set.range ψ = {x | g x = 0}) :
    cellsMeeting f {x | g x = 0} = regions (fun i => (f i).comp ψ) ∧
    (cellsMeeting f {x | g x = 0}).ncard ≤ ∑ j ∈ range (d + 1), n.choose j ∧
    (IsGeneralPosition (fun o : Option (Fin n) => o.elim g f) →
      zone f {x | g x = 0} ∩ regions f = cellsMeeting f {x | g x = 0}) ∧
    (zone f {x | g x = 0} ∩ regions f).ncard ≤ 2 * ∑ j ∈ range (d + 1), n.choose j := by
  have h1 := ncard_cellsMeeting_le f hg
  have h2 := ncard_cells_zone_le f hg
  rw [← coe_hyperplane, finrank_euclideanSpace_fin, Fintype.card_fin] at h1 h2
  refine ⟨?_, h1, fun hF => ?_, h2⟩
  · rw [← hr]
    exact cellsMeeting_eq_regions_restrict ψ
  · rw [zone_eq_facesOfCellsMeeting hF, facesOfCellsMeeting_inter_regions, coe_hyperplane]

/-- **The zone theorem in the plane** (p. 147). If `n` lines and the line `g = 0` are in general
position, then the zone of `g = 0` has at most `5 n` edges. For arbitrary lines the cells that meet
`g = 0` have at most `5 n` edges, the sum of the numbers of edges of these cells is at most `10 n`,
and the zone of `g = 0` has at most `10 n` edges. -/
theorem page_147_plane (f : Fin n → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    {g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hg : g.linear ≠ 0) :
    (IsGeneralPosition (fun o : Option (Fin n) => o.elim g f) →
      {σ ∈ zone f {x | g x = 0} | faceDim f σ = 1}.ncard ≤ 5 * n) ∧
    {σ ∈ faces f | faceDim f σ = 1 ∧ ∃ τ ∈ cellsMeeting f {x | g x = 0}, σ ≤ₛ τ}.ncard ≤ 5 * n ∧
    {q : (Fin n → SignType) × (Fin n → SignType) | q.1 ∈ cellsMeeting f {x | g x = 0} ∧
      q.2 ∈ faces f ∧ q.2 ≤ₛ q.1 ∧ faceDim f q.2 = 1}.ncard ≤ 10 * n ∧
    {σ ∈ zone f {x | g x = 0} | faceDim f σ = 1}.ncard ≤ 10 * n := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h1 := ncard_edges_facesOfCellsMeeting_le hd f hg subset_rfl
  have h2 := ncard_cell_edge_pairs_le hd f hg subset_rfl
  have h3 := ncard_edges_zone_le hd f hg
  rw [Fintype.card_fin] at h1 h2 h3
  refine ⟨fun hF => ?_, ?_, ?_, ?_⟩
  · rwa [zone_eq_facesOfCellsMeeting hF]
  · refine le_trans (le_of_eq (congrArg Set.ncard (Set.ext fun σ => ?_))) h1
    rw [coe_hyperplane]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  · rwa [coe_hyperplane]
  · rwa [coe_hyperplane]

/-- **Deletion of a random hyperplane** (pp. 148–149). Let `n` hyperplanes in `ℝ^(d+1)` and the
hyperplane `g = 0` be in general position, and let the hyperplane `h` of `f i` be the image of `ℝ^d`
under the injective affine map `ψ`. The number of the `(k + 1)`-faces of the zone of `g = 0` that do
not lie in `h` is at most the number of the `(k + 1)`-faces of the zone after the deletion of `h`,
plus the number of the `k`-faces of the zone of `g = 0` in the arrangement induced in `h`. If the
zone has `N` faces of dimension `k + 1`, then the sum over all `h` of the numbers of those that do
not lie in `h` is `(n - (d - k)) N`. -/
theorem page_149_deletion (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    {g : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ}
    (hF : IsGeneralPosition fun o : Option (Fin n) => o.elim g f) (k : ℕ) :
    (∀ (i : Fin n) (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1))),
      Function.Injective ψ → Set.range ψ = {x | f i x = 0} →
      {σ ∈ zone f {x | g x = 0} | faceDim f σ = k + 1 ∧ σ i ≠ 0}.ncard ≤
        {τ ∈ zone (fun j : {j // j ≠ i} => f j) {x | g x = 0} |
          faceDim (fun j : {j // j ≠ i} => f j) τ = k + 1}.ncard +
        {τ ∈ zone (fun j : {j // j ≠ i} => (f j).comp ψ) {x | g (ψ x) = 0} |
          faceDim (fun j : {j // j ≠ i} => (f j).comp ψ) τ = k}.ncard) ∧
    (k ≤ d → ∑ i, {σ ∈ zone f {x | g x = 0} | faceDim f σ = k + 1 ∧ σ i ≠ 0}.ncard +
      (d - k) * {σ ∈ zone f {x | g x = 0} | faceDim f σ = k + 1}.ncard =
        n * {σ ∈ zone f {x | g x = 0} | faceDim f σ = k + 1}.ncard) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
  constructor
  · intro i ψ hψ hr
    rw [coe_hyperplane] at hr
    have h1 := hF.ncard_faces_not_mem_le (by omega) i hψ hr k
    have h2 := (hF.comp_map_val i).zone_eq
    have h3 := (hF.comp_map_val_restrict (by omega) i hψ hr).zone_eq
    have h4 : {x | g (ψ x) = 0} = (hyperplane (g.comp ψ) : Set (EuclideanSpace ℝ (Fin d))) :=
      coe_hyperplane (g.comp ψ)
    rw [h4, zone_eq_facesOfCellsMeeting hF, coe_hyperplane]
    simp only [← and_assoc]
    refine h1.trans (Nat.add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · exact congrArg (fun A : Set ({j // j ≠ i} → SignType) =>
        {τ ∈ A | faceDim (fun j : {j // j ≠ i} => f j) τ = k + 1}.ncard) h2.symm
    · exact congrArg (fun A : Set ({j // j ≠ i} → SignType) =>
        {τ ∈ A | faceDim (fun j : {j // j ≠ i} => (f j).comp ψ) τ = k}.ncard) h3.symm
  · intro hk
    have h1 := hF.comp_some.sum_ncard_faces_not_mem (k := k + 1) (e := d - k) (by omega)
      (A := {σ ∈ zone f {x | g x = 0} | faceDim f σ = k + 1}) fun σ hσ => ⟨hσ.1.1, hσ.2⟩
    rw [Fintype.card_fin] at h1
    simp only [← and_assoc]
    exact h1

/-- **The recurrence** (p. 149). If `k ≤ d - 2` and `(n - k) / n * F n ≤ F (n - 1) + C n ^ (d - 2)`
for all `n > k`, then `F n ≤ C' n ^ (d - 1)` for all `n ≥ 1`, with a constant `C'`. -/
theorem page_149_recurrence {k : ℕ} (hk : k + 2 ≤ d) {F : ℕ → ℝ} {C : ℝ}
    (h : ∀ n : ℕ, k < n → ((n : ℝ) - k) / n * F n ≤ F (n - 1) + C * n ^ (d - 2)) :
    ∃ C', ∀ n : ℕ, 1 ≤ n → F n ≤ C' * n ^ (d - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
  refine exists_le_mul_pow_of_deletion_recurrence (k := k) (p := e) (by omega) (abs_nonneg C)
    fun m hm => (h m hm).trans ?_
  have h1 : C * (m : ℝ) ^ e ≤ |C| * (m : ℝ) ^ e :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  rw [show e + 2 - 2 = e by omega]
  linarith

/-- **Vertices and edges** (p. 150). Let `n` hyperplanes in `ℝ^d` and the hyperplane `g = 0` be in
general position. For `d ≥ 3` the zone of `g = 0` has at most twice as many vertices as `2`-faces.
For `n ≥ d` it has at most `2 d` times as many edges as vertices, and at most `3 ^ d` times as many
faces of all dimensions as vertices. -/
theorem page_150_vertices (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    {g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (hF : IsGeneralPosition fun o : Option (Fin n) => o.elim g f) :
    (3 ≤ d → {σ ∈ zone f {x | g x = 0} | faceDim f σ = 0}.ncard ≤
      2 * {σ ∈ zone f {x | g x = 0} | faceDim f σ = 2}.ncard) ∧
    (d ≤ n → {σ ∈ zone f {x | g x = 0} | faceDim f σ = 1}.ncard ≤
      2 * d * {σ ∈ zone f {x | g x = 0} | faceDim f σ = 0}.ncard) ∧
    (d ≤ n → (zone f {x | g x = 0}).ncard ≤
      3 ^ d * {σ ∈ zone f {x | g x = 0} | faceDim f σ = 0}.ncard) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hf : IsGeneralPosition f := hF.comp_some
  rw [zone_eq_facesOfCellsMeeting hF]
  refine ⟨fun h => hf.ncard_vertices_facesOfCellsMeeting_le _ (by omega), fun h => ?_, fun h => ?_⟩
  · have h1 := hf.ncard_edges_facesOfCellsMeeting_le_mul (by simpa using h) (hyperplane g)
    rwa [hd] at h1
  · have h1 := hf.ncard_facesOfCellsMeeting_le_mul (by simpa using h) (hyperplane g)
    rwa [hd] at h1

end LecturesOnDiscreteGeometry

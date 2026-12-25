/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under the Apache License 2.0. See LICENSE and NOTICE in
lib/Vendor/TopCombDG.

Sources: DifferentialGeometry/Topology/PiecewiseLinear/PLSimplicialApproximationTopology.lean
and DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedDoubleTriangulation.lean,
revision 260d78bde1734eea2c25ed8b015c254d680f481f.
The proof there for one affine involution is changed to a proof for a finite linear group, and the
statement on vertices in a common simplex is added.
-/
module

public import TopComb.PLMfd.EquivariantTriangulation
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# Invariant triangulations of polyhedra with a finite linear group action

* `IsCompactPolyhedron.exists_invariant_triangulation`: a compact polyhedron that is invariant under
  a finite group of linear maps has a finite triangulation that is invariant under the group, such
  that every member of a given finite family of compact subpolyhedra is a subcomplex, and a vertex
  and its image under an element of the group lie in a common simplex only if they are equal.

The triangulation is a derived subdivision of the cells of a hyperplane arrangement that is
invariant under the group. The points chosen in the cells are averaged over the group. This is the
proof for one affine involution (`IsCompactPolyhedron.exists_fine_affineInvolution`) with the
group in place of the involution.
-/

open Set Geometry
open TopCombDG.Topology.PiecewiseLinear

namespace TopComb.EquivariantTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite union of polyhedra cut out by affine inequalities is a union of cells of an
arrangement; the same arrangement serves for a finite family. -/
theorem exists_isCellClosed {J : Type*} [Finite J] {C : J → Set E}
    (hC : ∀ j, IsPolyhedron (C j)) :
    ∃ (ι : Type) (_ : Finite ι) (l : ι → E →ᵃ[ℝ] ℝ), ∀ j, IsCellClosed l (C j) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  choose κ hκ D hD hCD using fun j : Fin n => hC (e.symm j)
  have : ∀ j, Finite (κ j) := hκ
  choose η hη L c hD' using fun p : (Σ j, κ j) => (hD p.1 p.2).2
  have : ∀ p, Finite (η p) := hη
  let l : (Σ p, η p) → E →ᵃ[ℝ] ℝ := fun q =>
    (L q.1 q.2).toAffineMap - AffineMap.const ℝ E (c q.1 q.2)
  refine ⟨Σ p, η p, inferInstance, l, fun j x hx y hy => ?_⟩
  have heq := hCD (e j)
  rw [e.symm_apply_apply] at heq
  rw [heq] at hx ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, ?_⟩
  rw [hD' ⟨e j, i⟩] at hi ⊢
  intro k
  have h1 : l ⟨⟨e j, i⟩, k⟩ x ≤ 0 := sub_nonpos.2 (hi k)
  have h2 := (mem_closedCell_iff_forall l).1 hy ⟨⟨e j, i⟩, k⟩
  have h3 : l ⟨⟨e j, i⟩, k⟩ y ≤ 0 := by
    rcases h1.lt_or_eq with h | h
    · exact h2.2.2 (sign_eq_neg_one_iff.2 h)
    · exact (h2.1 (sign_eq_zero_iff.2 h)).le
  exact sub_nonpos.1 h3

variable {G : Type*} [Group G]

/-- The action of the group on the sign vectors of an invariant arrangement. -/
def signShift {ι : Type*} (g : G) (σ : ι × G → SignType) : ι × G → SignType :=
  fun i => σ (i.1, i.2 * g)

theorem signShift_mul {ι : Type*} (g h : G) (σ : ι × G → SignType) :
    signShift (g * h) σ = signShift g (signShift h σ) := by
  funext i
  simp [signShift, mul_assoc]

theorem signShift_one {ι : Type*} (σ : ι × G → SignType) : signShift (1 : G) σ = σ := by
  funext i
  simp [signShift]

theorem signShift_mono {ι : Type*} (g : G) {σ τ : ι × G → SignType} (h : SignLE σ τ) :
    SignLE (signShift g σ) (signShift g τ) := fun i => h (i.1, i.2 * g)

/-- A sign vector that is comparable to its image under an element of finite order is fixed by this
element. -/
theorem signShift_eq_of_signLE {ι : Type*} [Finite G] {g : G} {σ : ι × G → SignType}
    (h : SignLE σ (signShift g σ)) : signShift g σ = σ := by
  have hpow : ∀ n : ℕ, SignLE (signShift g σ) (signShift (g ^ (n + 1)) σ) := by
    intro n
    induction n with
    | zero => simpa using SignLE.refl _
    | succ n ih =>
      rw [pow_succ' g (n + 1), signShift_mul]
      exact h.trans (signShift_mono g (h.trans ih)) |> fun h' =>
        (signShift_mono g h).trans (signShift_mono g ih)
  have hn := hpow (orderOf g - 1)
  rw [Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, signShift_one] at hn
  exact hn.antisymm h

variable [Fintype G] [FiniteDimensional ℝ E]

/-- **Invariant triangulations.** Let a finite group act linearly on a finite-dimensional space, and
let `P` be an invariant compact polyhedron and `C` a finite family of compact subpolyhedra. There is
a finite simplicial complex with space `P` that is invariant under the group and has the members of
the family as subcomplexes; if a vertex and its image under a group element belong to one simplex,
they are equal. -/
theorem _root_.TopComb.IsCompactPolyhedron.exists_invariant_triangulation [DecidableEq E]
    {P : Set E} (hP : IsCompactPolyhedron P) (ρ : Representation ℝ G E)
    (hρ : ∀ g, ∀ x ∈ P, ρ g x ∈ P) {J : Type*} [Finite J] {C : J → Set E}
    (hC : ∀ j, IsCompactPolyhedron (C j)) (hCP : ∀ j, C j ⊆ P) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K P ∧
      (∀ j, (subcomplexIn K (C j)).space = C j) ∧
      (∀ g, ∀ s ∈ K.faces, s.image (ρ g) ∈ K.faces) ∧
      ∀ g, ∀ s ∈ K.faces, ∀ v ∈ s, ρ g v ∈ s → ρ g v = v := by
  classical
  have hP' := (DGBridge.polyhedron_iff P).2 hP
  obtain ⟨ι, hι, l, hl⟩ := exists_isCellClosed (C := fun j : Option J => j.elim P C) (by
    rintro (_ | j)
    · exact hP'
    · exact (DGBridge.polyhedron_iff _).2 (hC j))
  -- the arrangement of the translates
  let m : ι × G → E →ᵃ[ℝ] ℝ := fun i => (l i.1).comp (ρ i.2).toAffineMap
  have hsign : ∀ g x, signVec m (ρ g x) = signShift g (signVec m x) := by
    intro g x
    funext i
    refine congrArg SignType.sign ?_
    change l i.1 (ρ i.2 (ρ g x)) = l i.1 (ρ (i.2 * g) x)
    rw [map_mul]
    rfl
  have hrefine : ∀ {Q : Set E}, IsCellClosed l Q → IsCellClosed m Q := by
    intro Q hQ x hx y hy
    refine hQ x hx fun i => ?_
    have h1 : ∀ z, signVec m z (i, 1) = signVec l z i := fun z => by
      refine congrArg SignType.sign ?_
      change l i (ρ 1 z) = l i z
      rw [map_one]
      rfl
    have := hy (i, 1)
    rwa [h1, h1] at this
  have hPm : IsCellClosed m P := hrefine (hl none)
  have hcell : ∀ g {σ}, σ ∈ cellsOf m P → signShift g σ ∈ cellsOf m P := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hρ g x hx, hsign g x⟩
  -- the averaged centres
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  let p : (ι × G → SignType) → E := fun σ =>
    ∑ g : G, (Fintype.card G : ℝ)⁻¹ • ρ g⁻¹ (cellPt m P (signShift g σ))
  have hopen : ∀ σ ∈ cellsOf m P, ∀ g : G,
      ρ g⁻¹ (cellPt m P (signShift g σ)) ∈ openCell m σ := by
    intro σ hσ g
    have h1 : signVec m (cellPt m P (signShift g σ)) = signShift g σ :=
      (cellPt_spec m P (hcell g hσ)).2
    change signVec m _ = σ
    rw [hsign, h1, ← signShift_mul, inv_mul_cancel, signShift_one]
  have hconv : ∀ σ : ι × G → SignType, Convex ℝ (openCell m σ) := by
    intro σ x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [hab, zero_smul, one_smul, zero_add]
      exact hy
    · exact combo_mem_openCell m hx (openCell_subset_closedCell m σ hy) ha hb hab
  have hp : ∀ σ ∈ cellsOf m P, p σ ∈ P ∧ p σ ∈ openCell m σ := by
    intro σ hσ
    have h1 : p σ ∈ openCell m σ := (hconv σ).sum_mem (fun _ _ => by positivity)
      (by simp [hcard.ne']) fun g _ => hopen σ hσ g
    exact ⟨closedCell_subset_of_isCellClosed m P hPm hσ (openCell_subset_closedCell m σ h1), h1⟩
  have hρp : ∀ h σ, ρ h (p σ) = p (signShift h σ) := by
    intro h σ
    simp only [p, map_sum, map_smul]
    refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun g => ?_
    rw [Equiv.coe_mulRight, ← signShift_mul, inv_mul_cancel_right, mul_inv_rev, inv_inv, map_mul]
    rfl
  let c : CellCenters m P := ⟨p, hp⟩
  have hD := fun j => c.eq_biUnion_derived_faces m P hPm hP.isCompact
    (hrefine (hl (some j))) (hCP j)
  refine ⟨c.derived m P, ⟨c.finite_derived_faces m P, c.space_derived m P hPm hP.isCompact⟩,
    fun j => ?_, fun g s hs => ?_, fun g s hs v hv hgv => ?_⟩
  · rw [← DGBridge.restrict_eq]
    exact restrict_space_of_eq_biUnion _ (C j) (hD j)
  · obtain ⟨d, hd, hne, rfl⟩ := (CellCenters.mem_derived_faces_iff m P c).1 hs
    refine (CellCenters.mem_derived_faces_iff m P c).2 ⟨d.image (signShift g), ⟨?_, ?_⟩,
      hne.image _, ?_⟩
    · intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
      exact hcell g (hd.mem_cells hσ)
    · intro τ hτ τ' hτ'
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hτ'
      exact (hd.le_or_le hσ hσ').imp (signShift_mono g) (signShift_mono g)
    · rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun σ _ => hρp g σ
  · obtain ⟨d, hd, -, rfl⟩ := (CellCenters.mem_derived_faces_iff m P c).1 hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨τ, hτ, hτσ⟩ := Finset.mem_image.1 hgv
    have h1 : τ = signShift g σ := by
      refine CellCenters.injOn c (hd.mem_cells hτ) (hcell g (hd.mem_cells hσ)) ?_
      rw [hτσ]
      exact hρp g σ
    have h2 : signShift g σ = σ := by
      rw [h1] at hτ
      rcases hd.le_or_le hσ hτ with h | h
      · exact signShift_eq_of_signLE h
      · have h3 : signShift g⁻¹ (signShift g σ) = σ := by
          rw [← signShift_mul, inv_mul_cancel, signShift_one]
        have h4 := signShift_eq_of_signLE (g := g⁻¹) (σ := signShift g σ) (by rwa [h3])
        rw [h3] at h4
        exact h4.symm
    exact (hρp g σ).trans (congrArg p h2)

end TopComb.EquivariantTriangulation

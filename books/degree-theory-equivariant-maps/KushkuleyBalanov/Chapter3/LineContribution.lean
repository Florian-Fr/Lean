module

public import KushkuleyBalanov.Chapter3.NormalContribution
public import TopComb.Index.EquivHopf.LineIndex

/-!
# Chapter 3. A moving normal line

A constant equivariant map to the moving sphere would give a fixed unit
vector perpendicular to the fixed space. Thus in rank one the normal cone
is an equivariant linear isometry. Its degree is a common sign for all
fixed-zero contributions in the cylinder construction of Lemma 3.8.
-/

@[expose] public section

noncomputable section

open Metric Set Module Submodule TopComb.EquivHopf TauCeti
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

section Direction

variable (u : C(sphere (0 : ↥(sphereFixedSpace ρ)ᗮ) 1,
    sphere (0 : ↥(sphereFixedSpace μ)ᗮ) 1))

omit [FiniteDimensional ℝ V] in
/-- An equivariant direction map into the moving sphere is nonconstant
as soon as its domain is nonempty. -/
theorem normalDirection_nonconstant
    (hu : ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val → μ g (u x).val.val = (u y).val.val)
    (h : 0 < finrank ℝ ↥Pᗮ) : ∃ x y, u x ≠ u y := by
  have : Nontrivial ↥Pᗮ := finrank_pos_iff.mp h
  obtain ⟨x⟩ : Nonempty D := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  by_contra! hc
  have hfix : (u x).val.val ∈ Q := by
    intro g
    let y := orthogonalSphereMap (normalRepresentation ρ) g x
    exact (hu g x y rfl).trans (congrArg (fun w : T => w.val.val) (hc y x))
  have hzero := Submodule.disjoint_def.mp (orthogonal_disjoint Q) _ hfix (u x).val.property
  exact ne_zero_of_mem_sphere one_ne_zero (u x) (Subtype.ext hzero)

/-- In normal rank one the cone intertwines the two linear actions and
is a linear isometry. -/
theorem normalLine_isometry
    (hu : ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val → μ g (u x).val.val = (u y).val.val)
    (ht : finrank ℝ ↥Pᗮ = 1) (hb : finrank ℝ ↥Qᗮ = 1) :
    ∃ e : ↥Pᗮ ≃ₗᵢ[ℝ] ↥Qᗮ, (∀ z, normalCone u z = e z) ∧
      ∀ g z, e (normalRepresentation ρ g z) = normalRepresentation μ g (e z) := by
  obtain ⟨x, y, hxy⟩ := normalDirection_nonconstant ρ μ u hu (by rw [ht]; exact Nat.zero_lt_one)
  obtain ⟨e, he⟩ := normalCone_eq_linearIsometry_of_nonconstant u ht hb ⟨x, y, hxy⟩
  refine ⟨e, he, fun g z => ?_⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' x.val
    (ne_zero_of_mem_sphere one_ne_zero x)).mp ht z
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  let w := orthogonalSphereMap (normalRepresentation ρ) g x
  change e w.val = _
  rw [← he, ← he, normalCone_coe, normalCone_coe]
  exact Subtype.ext (hu g x w rfl).symm

end Direction

attribute [local instance] prodModel

variable {m : ℕ} [Fact (finrank ℝ (sphereFixedSpace ρ) = m + 1)]
  [ChartedSpace ((EuclideanSpace ℝ (Fin m) × ℝ) × ↥(sphereFixedSpace ρ)ᗮ)
    (sphere (0 : E) 1 × ℝ)]
  [ChartedSpace (sphereFixedSpace μ × ↥(sphereFixedSpace μ)ᗮ) V]

local notation "L" => EuclideanSpace ℝ (Fin m) × ℝ
local notation "d" => finrank ℝ Q
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1

/-- In normal rank one each fixed zero has ambient index ±1. The degree
of a single equivariant normal isometry relates the ambient and fixed
indices, both pointwise and in the sum over any finite set of fixed zeros. -/
theorem HasNormalGerms.lineContribution
    {f : C(B × I, Q)} {hb : ∀ p, ‖f p‖ ≤ 1} {F : C(S × I, V)}
    (hg : HasNormalGerms ρ μ f hb F)
    (hr : RegularCylinderOff (EuclideanSpace ℝ (Fin m)) ∅ f)
    (hends : ∀ x, f (x, 0) ≠ 0 ∧ f (x, 1) ≠ 0) (hne : ∃ x, f x = 0)
    (hs : m + 1 = d) (ht : finrank ℝ ↥Pᗮ = 1) (hv : finrank ℝ ↥Qᗮ = 1)
    (s : HomologicalOrientation (B × ℝ) L d) (a : HomologicalOrientation Q Q d)
    (t : HomologicalOrientation ↥Pᗮ ↥Pᗮ 1) (b : HomologicalOrientation ↥Qᗮ ↥Qᗮ 1)
    (O : HomologicalOrientation (S × ℝ) (L × ↥Pᗮ) (d + 1))
    (Z : HomologicalOrientation V (Q × ↥Qᗮ) (d + 1))
    (hw : ∀ y, CupOriented rfl (s y) (t 0)
      ((O.comap (isOpenEmbedding_openCylinderChart ρ)) (y, 0)))
    (hz : CupOriented rfl (a 0) (b 0)
      ((Z.comap (splitNormalTarget μ).symm.toHomeomorph.isOpenEmbedding) (0, 0))) :
    let i := fun x : B × I => O.localIndex Z (F.comp (cylinderClamp S))
      (cylinderIncl S (fixedSphereIncl ρ x.1, x.2))
    let j := fun x : B × I => s.localIndex a (f.comp (cylinderClamp B)) (cylinderIncl B x)
    ∃ e : ↥Pᗮ ≃ₗᵢ[ℝ] ↥Qᗮ,
      (∀ g z, e (normalRepresentation ρ g z) = normalRepresentation μ g (e z)) ∧
      let ε := t.degree b ht e.toHomeomorph
      (ε = 1 ∨ ε = -1) ∧
      (∀ x, f x = 0 → (i x = 1 ∨ i x = -1) ∧ i x = j x * ε) ∧
      ∀ A : Finset (B × I), (∀ x ∈ A, f x = 0) → ∑ x ∈ A, i x = (∑ x ∈ A, j x) * ε := by
  intro i j
  obtain ⟨u, hu, hi, hsum⟩ := HasNormalGerms.coneContribution ρ μ hg hr hends hne hs
    ht hv s t a b O Z hw hz
  obtain ⟨e, he, heq⟩ := normalLine_isometry ρ μ u hu ht hv
  have hmap : normalCone u = (e.toHomeomorph : C(↥Pᗮ, ↥Qᗮ)) := ContinuousMap.ext he
  have hdeg : t.degree b ht e.toHomeomorph = t.localIndex b (normalCone u) 0 := by
    rw [localIndex_normalCone_eq_degree u t b ht hv, hmap]
  have hsign := localIndex_normalCone_of_nonconstant u t b ht hv
    (normalDirection_nonconstant ρ μ u hu (ht.symm ▸ Nat.zero_lt_one))
  refine ⟨e, heq, ?_⟩
  dsimp only
  rw [hdeg]
  refine ⟨hsign, ?_, hsum⟩
  intro x hx
  obtain ⟨hj, h⟩ := hi x hx
  refine ⟨?_, h⟩
  change j x = 1 ∨ j x = -1 at hj
  change i x = j x * _ at h
  rw [h]
  rcases hsign with hε | hε <;> rcases hj with hj | hj <;> simp [hj, hε]

end KushkuleyBalanov

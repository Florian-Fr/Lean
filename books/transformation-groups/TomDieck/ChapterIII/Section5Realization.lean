module

public import TopComb.GroupTheory.PlaneSeparation

/-!
# Chapter III, Section 5. Realization of Borel–Smith functions

T. tom Dieck, *Transformation Groups*, pp. 211–218. The dimension map for a
complex representation is multiplied by two to count real dimensions.
We give the realization statements with their converses. Monotonicity is
the condition in `definition_III_5_1_monotone`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.BorelSmith Subgroup CategoryTheory TauCeti
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

/-- **Theorem (5.4)**. All Borel–Smith functions of a finite nilpotent group are
dimension functions of virtual real representations, integrally. -/
theorem theorem_III_5_4 [Group.IsNilpotent G] : functions G = dimensions ℝ G :=
  functions_eq_dimensions

variable {p : ℕ} [Fact p.Prime]

/-- **Proposition (5.12)**. On a normal elementary abelian plane choose a line
with nonzero fixed space. Its stabilizer is the centralizer of the plane, of
index p. The action on that fixed space is simple and induces V. -/
theorem proposition_III_5_12 [Group.IsNilpotent G] {N : Subgroup G} [N.Normal]
    (e : N ≃* Plane p) (V : FDRep ℝ G) [Simple V] (hf : Function.Injective V.ρ) :
    ∃ L : PlaneLine N p, normalizer (L.val : Set G) = centralizer (N : Set G) ∧
      (centralizer (N : Set G)).index = p ∧ Simple (fixedRep V L.val) ∧
      Nonempty (indFDRep (fixedRep V L.val) ≅ V) ∧
      ∀ M : PlaneLine N p, table V M.val ≠ 0 → L.val.IsConjugate M.val :=
  induced_centralizer e V hf

/-- **Proposition (5.12)**, separation. Each vector has a unique decomposition
as a sum of vectors fixed by the individual lines of N. -/
theorem proposition_III_5_12_sum {N : Subgroup G} [N.Normal] (e : N ≃* Plane p)
    (V : FDRep ℝ G) [Simple V] (hf : Function.Injective V.ρ) :
    ∀ v : V, ∃! w : ∀ L : PlaneLine N p, Representation.invariants (V.ρ.comp L.val.subtype),
      ∑ L, (w L).val = v := by
  have h := bijective_lineSum V hf e
  intro v
  obtain ⟨w, hw⟩ := h.2 v
  exact ⟨w, hw, fun w' hw' => h.1 (hw'.trans hw.symm)⟩

/-- **Theorem (5.13)**. Monotonicity characterizes actual real dimensions
among Borel–Smith functions of a finite p-group. -/
theorem theorem_III_5_13 (hG : IsPGroup p G) (f : Subgroup G → ℤ) :
    (∃ V : FDRep ℝ G, dim ℝ G (SplitK0.of V) = f) ↔
      IsBorelSmith f ∧ BorelSmith.IsMonotone f :=
  effective_iff_monotone_pgroup hG f

/-- **Theorem (5.14)(i)**. Complex realization by a difference of two
representations for a finite nilpotent group. -/
theorem theorem_III_5_14_i [Group.IsNilpotent G] (f : Subgroup G → ℤ) :
    (∃ V W : FDRep ℂ G, (2 : ℤ) • (table V - table W) = f) ↔
      IsBorelSmith f ∧ ∀ H, 2 ∣ f H := by
  rw [← virtual_complex_iff]
  constructor
  · rintro ⟨V, W, h⟩
    exact ⟨SplitK0.of V - SplitK0.of W, by rw [map_sub]; exact h⟩
  · rintro ⟨x, h⟩
    obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
    rw [map_sub] at h
    exact ⟨V, W, h⟩

/-- **Theorem (5.14)(ii)**. Complex realization by an actual representation
for a finite p-group. -/
theorem theorem_III_5_14_ii (hG : IsPGroup p G) (f : Subgroup G → ℤ) :
    (∃ V : FDRep ℂ G, (2 : ℤ) • table V = f) ↔
      IsBorelSmith f ∧ (∀ H, 2 ∣ f H) ∧ BorelSmith.IsMonotone f :=
  effective_complex_iff_pgroup hG f

/-- **Exercise (5.17).1** in the noncyclic cases of (5.11). A common Galois
substitution takes every character value of one faithful irreducible real
representation to the corresponding value of the other. -/
theorem exercise_III_5_17_1 (hG : IsPGroup 2 G) (hn : ¬ NormalPlane.HasNormalPlane 2 G)
    (hc : ¬ IsCyclic G) (V W : FDRep ℝ G) [Simple V] [Simple W]
    (hv : Function.Injective V.ρ) (hw : Function.Injective W.ρ) :
    ∃ (n : ℕ) (h : (Nat.card G).Coprime n), ∀ g : G, ∃ z : Cyclotomic (Nat.card G),
      Cyclotomic.complexEmbedding z = algebraMap ℝ ℂ (V.character g) ∧
      Cyclotomic.complexEmbedding (Cyclotomic.powRingHom h z) =
        algebraMap ℝ ℂ (W.character g) :=
  cyclotomic_of_table_eq V W (faithful_real_table hG hn hc V W hv hw)

end TomDieck

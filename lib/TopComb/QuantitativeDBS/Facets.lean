module

public import TopComb.QuantitativeDBS.Body
public import TopComb.Polytopes.FacetRepresentation

/-! # Facet witnesses and the interior lattice point -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}
open Filter Topology Polytopes

theorem zero_grid (n : ℕ) : (0 : Fin n → ℝ) ∈ lattice n :=
  ⟨0,by ext; simp [grid]⟩

theorem zero_interior (n : ℕ) : 0 ∈ interior (body n) := by
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), ∀ a, test a x ≤ 0
  refine eventually_all.mpr fun a => ?_
  exact ((test a).continuous.continuousAt.eventually (gt_mem_nhds (test_zero a))).mono
    fun _ h => le_of_lt h

theorem interior_grid (n : ℕ) : points (interior (body n)) = {0} := by
  ext x
  refine ⟨fun hx => ?_,fun hx => (show x = 0 from hx).symm ▸
    (show (0 : Fin n → ℝ) ∈ points (interior (body n)) from ⟨zero_grid n,zero_interior n⟩)⟩
  rcases body_points ⟨hx.1,interior_subset hx.2⟩ with h|⟨a,rfl⟩
  · exact h
  have hz := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
    (g := -(test a).toAffineMap) (C := body n) (fun z hz => by simpa using hz a)
    (interior_subset_intrinsicInterior hx.2) (by simpa using test_tight a)
    (interior_subset (zero_interior n))
  exact ((test_zero a).ne (by simpa using hz)).elim

theorem body_eq (n : ℕ) : body n = {x | x ∈ (⊤ : AffineSubspace ℝ (Fin n → ℝ)) ∧
    ∀ a : Label n, test a x ≤ 0} := by ext; simp [body]

theorem near_witness (a : Label n) :
    ∀ᶠ y in 𝓝 (witness a), ∀ b, b ≠ a → test b y < 0 := by
  apply eventually_all.mpr
  intro b
  by_cases h : b = a
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  exact ((test b).continuous.continuousAt.eventually (gt_mem_nhds
    (test_strict a b h))).mono fun _ he _ => he

theorem delete_row (a : Label n) :
    witness a ∈ points (interior {x | ∀ b, b ≠ a → test b x ≤ 0}) ∧
    witness a ∉ interior (body n) := by
  refine ⟨⟨witness_mem a,mem_interior_iff_mem_nhds.mpr ?_⟩,?_⟩
  · exact (near_witness a).mono fun _ h b hb => (h b hb).le
  · intro h
    have h' : witness a ∈ points (interior (body n)) := ⟨witness_mem a,h⟩
    rw [interior_grid] at h'
    exact witness_nonzero a h'

theorem unique_on_facet {F : Set (Fin n → ℝ)} (hf : Convex.IsFacet (body n) F) :
    ∃! x, x ∈ points (intrinsicInterior ℝ F) := by
  obtain ⟨a,rfl⟩ := exists_inequality_of_isFacet (body_eq n) hf
  refine ⟨witness a,⟨witness_mem a,?_⟩,?_⟩
  · refine TauCeti.mem_intrinsicInterior_iff_eventually.mpr
      ⟨subset_affineSpan ℝ _ ⟨witness_body a,test_tight a⟩,?_⟩
    filter_upwards [near_witness a] with y hy
    intro ha
    have he := eq_zero_of_mem_affineSpan (test a)
      (S := {x ∈ body n | test a x = 0}) (fun _ hz => hz.2) ha
    refine ⟨fun b => ?_,he⟩
    by_cases h : b = a
    · rw [h,he]
    exact (hy b h).le
  · rintro x ⟨hx,hi⟩
    obtain ⟨hp,he⟩ := intrinsicInterior_subset hi
    rcases body_points ⟨hx,hp⟩ with rfl|⟨b,rfl⟩
    · exact ((test_zero a).ne he).elim
    by_cases h : a = b
    · rw [h]
    exact ((test_strict b a h).ne he).elim

/-- The polytope of Theorem 2, with one interior lattice point and one
lattice point in the relative interior of every facet. -/
theorem sharp_body (n : ℕ) : Convex.IsPolytope (body n) ∧
    points (interior (body n)) = {0} ∧
    {F | Convex.IsFacet (body n) F}.ncard = 2 * (2^n - 1) ∧
    ∀ F, Convex.IsFacet (body n) F → ∃! x, x ∈ points (intrinsicInterior ℝ F) := by
  refine ⟨isPolytope_iff_isConvexPolyhedron_and_isBounded.mpr
    ⟨TauCeti.isConvexPolyhedron_setOf_forall test,body_bounded n⟩,
    interior_grid n,?_,fun _ => unique_on_facet⟩
  rw [ncard_facets_of_strict (body_eq n) ⟨0,by simp,test_zero⟩
    (fun a => ⟨witness a,by simp,test_tight a,test_strict a⟩),Nat.card_eq_fintype_card,labels]

end TopComb.QuantitativeDBS

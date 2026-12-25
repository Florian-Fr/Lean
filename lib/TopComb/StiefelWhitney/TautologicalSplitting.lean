module

public import TopComb.StiefelWhitney.SphereBundle

/-!
# The splitting of a bundle over its projective bundle

Let `E` be a vector bundle over `X`, given as a family of projections, with projective bundle
`π : P(E) → X`. The tautological line bundle `L` is a subbundle of `π^*E`, so that `π^*E ≅ E' ⊕ L`
for the orthogonal complement `E'` of `L` in `π^*E`.

* `ProjectionBundle.diffSumMap`: for a subbundle `F` of `E` the isomorphism `(E - F) ⊕ F ≅ E`, and
  `ProjectionBundle.finrank_fiber_diff_add`, `ProjectionBundle.HasRank.diff`: the ranks;
* `ProjectionBundle.tautCompl`, `ProjectionBundle.tautSplitMap`: the bundle `E'` over `P(E)` and the
  fibrewise isomorphism `E' ⊕ L → E` over `π`;
* `ProjectionBundle.HasRank.finite_cohomology_projective`: if the groups `Hⁱ(X; 𝔽₂)` are finite
  dimensional, then so are the groups `Hⁱ(P(E); 𝔽₂)`.

As `π^*` is injective in mod-2 cohomology (`ProjectionBundle.HasRank.pull_toBase_injective`), this
is the induction step of the splitting principle. See A. Hatcher, *Vector Bundles and K-Theory*,
Section 3.1.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull)

namespace TopComb.ProjectionBundle

section Diff

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A bundle is the direct sum of a subbundle and its orthogonal complement, by
`(v, w) ↦ v + w`. -/
def diffSumMap {E F : ProjectionBundle X V} (h : ∀ x, F.fiber x ≤ E.fiber x) :
    FiberMap (.id X) ((E.diff F h).sum F) E where
  op := .const X (WithLp.fstL 2 ℝ V V + WithLp.sndL 2 ℝ V V)
  mem x v hv := by
    obtain ⟨h1, h2⟩ := (mem_fiber_sum _).1 hv
    exact (E.fiber x).add_mem (mem_fiber_diff.1 h1).1 (h x h2)
  inj x v hv h0 := by
    obtain ⟨h1, h2⟩ := (mem_fiber_sum _).1 hv
    have h3 : v.fst + v.snd = 0 := h0
    have h4 := congrArg (F.pr x) h3
    rw [map_add, map_zero, (mem_fiber_diff.1 h1).2, F.mem_fiber.1 h2, zero_add] at h4
    rw [h4, add_zero] at h3
    exact WithLp.ofLp_injective 2 (Prod.ext h3 h4)

/-- The dimensions of the fibres of a subbundle and of its complement. -/
theorem finrank_fiber_diff_add [FiniteDimensional ℝ V] {E F : ProjectionBundle X V}
    (h : ∀ x, F.fiber x ≤ E.fiber x) (x : X) :
    finrank ℝ ((E.diff F h).fiber x) + finrank ℝ (F.fiber x) = finrank ℝ (E.fiber x) := by
  have h1 : Function.Surjective ((diffSumMap h).fiberMap x) := by
    rintro ⟨v, hv⟩
    refine ⟨⟨WithLp.toLp 2 (v - F.pr x v, F.pr x v), (mem_fiber_sum _).2
      ⟨mem_fiber_diff.2 ⟨(E.fiber x).sub_mem hv (h x (F.pr_mem x v)), ?_⟩, F.pr_mem x v⟩⟩,
      Subtype.ext (sub_add_cancel v (F.pr x v))⟩
    rw [WithLp.toLp_fst, map_sub, F.idem, sub_self]
  rw [← finrank_prod, ← (fiberSumEquiv _ _ x).finrank_eq]
  exact (LinearEquiv.ofBijective _ ⟨(diffSumMap h).fiberMap_injective x, h1⟩).finrank_eq

/-- The rank of the orthogonal complement of a subbundle. -/
theorem HasRank.diff [FiniteDimensional ℝ V] {E F : ProjectionBundle X V} {r s : ℕ}
    (hE : E.HasRank (r + s)) (hF : F.HasRank s) (h : ∀ x, F.fiber x ≤ E.fiber x) :
    (E.diff F h).HasRank r := fun x => by
  have h1 := finrank_fiber_diff_add h x
  rw [hE x, hF x] at h1
  exact Nat.add_right_cancel h1

end Diff

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (E : ProjectionBundle X V)

theorem hasRank_tautLine : E.tautLine.HasRank 1 := hasRank_lineBundle _ _ _ _

/-- The tautological line bundle is a subbundle of the pullback of `E` to `P(E)`. -/
theorem fiber_tautLine_le (y : E.Projective) :
    E.tautLine.fiber y ≤ (E.pullback E.toBase).fiber y := by
  obtain ⟨z, rfl⟩ := E.line_surjective y
  rw [fiber_tautLine, fiber_pullback, toBase_line, Submodule.span_singleton_le_iff_mem]
  exact z.vec_mem

/-- The orthogonal complement of the tautological line bundle in the pullback of `E` to `P(E)`. -/
def tautCompl : ProjectionBundle E.Projective V :=
  (E.pullback E.toBase).diff E.tautLine E.fiber_tautLine_le

/-- **The splitting of `E` over `P(E)`**: a map `E' ⊕ L → E` over `π : P(E) → X`, bijective on the
fibres, where `L` is the tautological line bundle and `E'` its complement in `π^*E`. -/
def tautSplitMap : FiberMap E.toBase (E.tautCompl.sum E.tautLine) E where
  op := (diffSumMap E.fiber_tautLine_le).op
  mem := (diffSumMap E.fiber_tautLine_le).mem
  inj := (diffSumMap E.fiber_tautLine_le).inj

variable {E} [FiniteDimensional ℝ V]

theorem HasRank.tautCompl {r : ℕ} (hr : E.HasRank (r + 1)) : E.tautCompl.HasRank r :=
  (hr.pullback E.toBase).diff E.hasRank_tautLine E.fiber_tautLine_le

/-- The cohomology groups of the projective bundle are finite dimensional if those of the base
are. -/
theorem HasRank.finite_cohomology_projective {r : ℕ} (hr : E.HasRank r)
    (hX : ∀ i, Module.Finite F (H X i)) (n : ℕ) : Module.Finite F (H E.Projective n) :=
  Module.Finite.of_surjective (E.lhSum r n) (hr.bijective_lhSum n).2

end TopComb.ProjectionBundle

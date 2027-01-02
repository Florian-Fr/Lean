import SphericalRips.RipsMarkedAttach
import SphericalRips.RipsS2TypesFirst

/-!
# The hypotheses of Lemma `lem:attach` from the recognition of congruent copies

Manuscript, proofs of Propositions `prop:circle`, `prop:third` and `prop:fourth`: *a set fails the
condition exactly when it contains a copy of the rigid configuration `X`*, and *the
orientation-preserving symmetries of `X` form `G⁺_X`; since `X` has a symmetry of determinant
`-1`, the copies of `X` form one orbit of the rotation group*. This module turns these facts into
the hypotheses `AttData` and `AttCond` of Lemma `lem:attach`:

* `fullPosSpan_of_pairCovering`: a pair-covering configuration with two distinct points has full
  positive span, hence balancing weights that are all positive (`attData_of`);
* `isCopyOf_rot`: every rotated copy of an injective configuration is a congruent copy;
* `attCond_of_copy`: if `X` is rigid, has a symmetry of determinant `-1`, and a band tuple fails
  `C` exactly when its set of points contains a congruent copy of `X`, then `AttCond C X α`.
-/

noncomputable section

open Finset Topology
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}
  {C : Finset (Eu m) → Prop}

omit [DecidableEq ι] in
/-- A pair-covering configuration with two distinct points has full positive span. -/
theorem fullPosSpan_of_pairCovering (h : PairCovering (univ.image X)) {i j : ι}
    (hij : X i ≠ X j) : FullPosSpan X := by
  obtain ⟨B, hB, hpb, -, -⟩ := h (X i) (mem_image_of_mem _ (mem_univ i)) (X j)
    (mem_image_of_mem _ (mem_univ j)) hij
  obtain ⟨ε, hε, hball⟩ := hpb.exists_ball
  have hsub : (id '' (B : Set (Eu m))) ⊆ Set.range X := by
    rintro v ⟨w, hw, rfl⟩
    obtain ⟨k, -, rfl⟩ := mem_image.mp (hB hw)
    exact ⟨k, rfl⟩
  exact mem_interior.mpr ⟨Metric.ball 0 ε, hball.trans (convexHull_mono hsub), Metric.isOpen_ball,
    Metric.mem_ball_self hε⟩

/-- **The standing data of Lemma `lem:attach`** from full positive span. -/
theorem attData_of (hinj : Function.Injective X) (hunit : IsUnit X) (hpair : PairBound X α)
    (h0 : 0 ≤ α) (hF : FullPosSpan X) : AttData m α X :=
  ⟨hinj, hunit, hpair, h0, hF.exists_isBal_pos⟩

omit [DecidableEq ι] in
/-- A rotated copy of an injective configuration is a congruent copy. -/
theorem isCopyOf_rot (hinj : Function.Injective X) (g : SOg m) :
    IsCopyOf X (univ.image fun e => rot m g (X e)) := by
  classical
  refine ⟨Equiv.ofBijective (fun e => ⟨rot m g (X e), mem_image_of_mem _ (mem_univ e)⟩)
    ⟨fun a b h => hinj ((rot m g).injective (congrArg Subtype.val h)), fun v => ?_⟩,
    (rot m g : Eu m ≃ₗᵢ[ℝ] Eu m), fun e => rfl⟩
  obtain ⟨e, -, he⟩ := mem_image.mp v.2
  exact ⟨e, Subtype.ext he⟩

omit [DecidableEq ι] in
/-- **The hypotheses of Lemma `lem:attach` from the recognition of copies.** -/
theorem attCond_of_copy (hinj : Function.Injective X) (hrig : Rigid X α) {s : OrthEu m}
    (hs : s ∈ symmGroup X) (hdet : isoDet m s = -1)
    (hiff : ∀ {N : ℕ} (x : Fin N → Eu m), x ∈ bandTup m (Fin N) α →
      (¬ C (univ.image x) ↔ ∃ T ⊆ univ.image x, IsCopyOf X T)) : AttCond C X α := by
  classical
  refine ⟨hrig, fun {N} x hx _ => ?_⟩
  rw [hiff x hx]
  constructor
  · rintro ⟨T, hT, e, L, hL⟩
    obtain ⟨g, hg⟩ := exists_rot_copy hs hdet L
    refine ⟨g, fun k => ?_⟩
    have h1 : rot m g (X k) ∈ Set.range fun k => L (X k) := by rw [← hg]; exact ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := h1
    have h2 : (e k' : Eu m) ∈ univ.image x := hT (e k').2
    obtain ⟨i, -, hi⟩ := mem_image.mp h2
    exact ⟨i, by rw [hi, ← hL k']; exact hk'⟩
  · rintro ⟨g, hg⟩
    refine ⟨_, fun v hv => ?_, isCopyOf_rot hinj g⟩
    obtain ⟨k, -, rfl⟩ := mem_image.mp hv
    obtain ⟨i, hi⟩ := hg k
    exact mem_image.mpr ⟨i, mem_univ i, hi⟩

end SphericalRips.Attach

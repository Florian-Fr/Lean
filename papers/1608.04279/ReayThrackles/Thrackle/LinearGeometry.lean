module

public import ReayThrackles.Thrackle.LinearBasic
public import ReayThrackles.Thrackle.PlanarAlgebra
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

/-!
# Geometry of simplices meeting along a ridge

This module develops the affine dimension and convex separation arguments used for linear
thrackles in the proof of Theorem 5.1 of arXiv:1608.04279.
-/

noncomputable section

open Finset Module Set Filter
open scoped Topology

namespace ReayThrackles
namespace LinThrackle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]

/-- If two convex sets meet only in the affine span of a common convex set, their transverse
directions cannot be positive multiples. This is the local disjointness argument in the proof
of Theorem 5.1 of arXiv:1608.04279. -/
lemma not_pos_smul_of_convex_inter_zero {A B C : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C) (hCne : C.Nonempty)
    (hCA : C ⊆ A) (hCB : C ⊆ B) (q : E →ᵃ[ℝ] F)
    (hq : ∀ x, q x = 0 ↔ x ∈ affineSpan ℝ C)
    (hAB : ∀ x ∈ A ∩ B, q x = 0) {a b : E} (ha : a ∈ A) (hb : b ∈ B)
    (hqa : q a ≠ 0) {t : ℝ} (ht : 0 < t) : q a ≠ t • q b := by
  intro hab
  obtain ⟨x, hx⟩ := hCne.intrinsicInterior hC
  obtain ⟨xS, hxS, rfl⟩ := mem_intrinsicInterior.mp hx
  have hxC : (xS : E) ∈ C :=
    show xS ∈ ((↑) ⁻¹' C : Set (affineSpan ℝ C)) from interior_subset hxS
  have hqx : q (xS : E) = 0 := (hq _).mpr xS.property
  let v : E := (a - (xS : E)) - t • (b - (xS : E))
  have hqv : q.linear v = 0 := by
    change q.linear ((a -ᵥ (xS : E)) - t • (b -ᵥ (xS : E))) = 0
    rw [map_sub, map_smul, q.linear_apply_vsub, q.linear_apply_vsub]
    simpa [hqx, vsub_eq_sub] using sub_eq_zero.mpr hab
  let y (s : ℝ) : affineSpan ℝ C := ⟨s • v + (xS : E), (hq _).mp (by
    change q (s • v +ᵥ (xS : E)) = 0
    rw [q.map_vadd, map_smul, hqv, hqx, smul_zero, zero_vadd])⟩
  have hy : Continuous y :=
    (continuous_id.smul continuous_const |>.add continuous_const).subtype_mk _
  have hy0 : y 0 = xS := by ext; simp [y]
  have hevent : ∀ᶠ s in 𝓝[>] (0 : ℝ), y s ∈
      interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := by
    apply (hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    exact isOpen_interior.mem_nhds (hy0.symm ▸ hxS)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨s, hsC, hs0, hs1⟩ := (hevent.and hsmall).exists
  have hyC : (y s : E) ∈ C :=
    show y s ∈ ((↑) ⁻¹' C : Set (affineSpan ℝ C)) from interior_subset hsC
  have hden : 0 < 1 + t * s := by positivity
  let α : ℝ := s / (1 + t * s)
  let β : ℝ := t * s / (1 + t * s)
  have hα : 0 < α := div_pos hs0 hden
  have hα1 : α ≤ 1 := by
    rw [div_le_one hden]
    nlinarith [mul_pos ht hs0]
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by
    rw [div_le_one hden]
    linarith
  let z : E := (1 - α) • (xS : E) + α • a
  have hzA : z ∈ A := hA (hCA hxC) ha (sub_nonneg.mpr hα1) hα.le (by ring)
  have hzeq : z = (1 - β) • (y s : E) + β • b := by
    have h1 : (1 - β) * s = α := by dsimp [α, β]; field_simp; ring
    have h2 : β = α * t := by dsimp [α, β]; ring
    dsimp only [z, y]
    rw [smul_add, smul_smul, h1, h2]
    dsimp only [v]
    module
  have hzB : z ∈ B := hzeq ▸ hB (hCB hyC) hb
    (sub_nonneg.mpr hβ1) hβ (by ring)
  have hqz : q z = α • q a := by
    dsimp only [z]
    rw [← AffineMap.lineMap_apply_module]
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hqx, smul_zero, zero_add]
  have hz0 := hAB z ⟨hzA, hzB⟩
  rw [hqz] at hz0
  exact (smul_ne_zero hα.ne' hqa) hz0

omit [AddCommGroup F] [Module ℝ F] in
/-- A codimension-two affine subspace is the zero fiber of an affine map to the plane. -/
lemma exists_plane_quotient (S : AffineSubspace ℝ E) (hS : (S : Set E).Nonempty)
    (hdim : finrank ℝ S.direction + 2 = finrank ℝ E) :
    ∃ q : E →ᵃ[ℝ] PlanarPoint, ∀ x, q x = 0 ↔ x ∈ S := by
  obtain ⟨o, ho⟩ := hS
  have hrank : finrank ℝ (E ⧸ S.direction) = finrank ℝ PlanarPoint := by
    rw [finrank_euclideanSpace_fin]
    have := S.direction.finrank_quotient_add_finrank
    omega
  let e : (E ⧸ S.direction) ≃ₗ[ℝ] PlanarPoint :=
    LinearEquiv.ofFinrankEq _ _ hrank
  let q : E →ᵃ[ℝ] PlanarPoint :=
    e.toLinearMap.toAffineMap.comp
      (S.direction.mkQ.toAffineMap.comp (AffineEquiv.vaddConst ℝ o).symm.toAffineMap)
  refine ⟨q, fun x => ?_⟩
  change e (S.direction.mkQ (x -ᵥ o)) = 0 ↔ x ∈ S
  rw [e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    simpa using S.vadd_mem_of_mem_direction hx ho
  · exact fun hx => S.vsub_mem_direction hx ho

omit [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] in
/-- A simplex with one vertex off a zero hyperplane meets that hyperplane in its opposite face. -/
lemma convexHull_insert_zero_slice {S : Set E} (hS : S.Nonempty)
    (f : E →ᵃ[ℝ] ℝ) (hS0 : ∀ x ∈ S, f x = 0) {a x : E} (ha : f a ≠ 0)
    (hx : x ∈ convexHull ℝ (insert a S)) (hx0 : f x = 0) :
    x ∈ convexHull ℝ S := by
  have hzero : ∀ y ∈ convexHull ℝ S, f y = 0 := by
    intro y hy
    have hsub : convexHull ℝ S ⊆ f ⁻¹' ({0} : Set ℝ) :=
      convexHull_min (fun z hz => hS0 z hz)
        ((convex_singleton (0 : ℝ)).affine_preimage f)
    exact hsub hy
  rw [convexHull_insert hS, convexJoin_singleton_left] at hx
  obtain ⟨y, hxy⟩ := mem_iUnion.mp hx
  obtain ⟨hy, hxy⟩ := mem_iUnion.mp hxy
  rw [segment_eq_image_lineMap] at hxy
  obtain ⟨t, ht, rfl⟩ := hxy
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hzero y hy, mul_zero,
    add_zero] at hx0
  have ht1 : t = 1 := by
    have := (mul_eq_zero.mp hx0).resolve_right ha
    linarith
  simpa [ht1] using hy

omit [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] in
lemma convexHull_nonneg {S : Set E} (f : E →ᵃ[ℝ] ℝ)
    (hS : ∀ x ∈ S, 0 ≤ f x) {x : E} (hx : x ∈ convexHull ℝ S) : 0 ≤ f x :=
  convexHull_min (fun y hy => hS y hy) ((convex_Ici (0 : ℝ)).affine_preimage f) hx

omit [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] in
lemma convexHull_nonpos {S : Set E} (f : E →ᵃ[ℝ] ℝ)
    (hS : ∀ x ∈ S, f x ≤ 0) {x : E} (hx : x ∈ convexHull ℝ S) : f x ≤ 0 :=
  convexHull_min (fun y hy => hS y hy) ((convex_Iic (0 : ℝ)).affine_preimage f) hx

end LinThrackle

namespace LinThrackle

variable {V : Type*} [DecidableEq V] {d : ℕ} (K : LinThrackle V d)

lemma hull_mono {σ τ : Finset V} (h : σ ⊆ τ) : K.hull σ ⊆ K.hull τ :=
  convexHull_mono (Set.image_mono h)

lemma face_indep {σ τ : Finset V} (hσ : σ ∈ K.facets) (hτσ : τ ⊆ σ) :
    AffineIndepOn ℝ K.p (τ : Set V) := by
  exact AffineIndepOn.mono (K.embed σ hσ) (show (τ : Set V) ⊆ σ from hτσ)

omit [DecidableEq V] in
lemma face_nonempty {τ : Finset V} (hd : 2 ≤ d) (hc : τ.card = d - 1) :
    τ.Nonempty := Finset.card_pos.mp (by omega)

lemma finrank_face {σ τ : Finset V} (hσ : σ ∈ K.facets) (hτσ : τ ⊆ σ)
    (hτ : τ.Nonempty) : finrank ℝ (vectorSpan ℝ (K.p '' (τ : Set V))) = τ.card - 1 := by
  simpa using (K.face_indep hσ hτσ).finrank_vectorSpan_image τ.finite_toSet hτ

/-- The affine span of the intersection of adjacent facets is the span of their common ridge. -/
lemma affineSpan_inter_eq_ridge {σ γ τ : Finset V} (hd : 2 ≤ d)
    (hσ : σ ∈ K.facets) (hγ : γ ∈ K.facets) (hσγ : σ ≠ γ)
    (hτσ : τ ⊆ σ) (hτγ : τ ⊆ γ) (hτcard : τ.card = d - 1) :
    affineSpan ℝ (K.hull σ ∩ K.hull γ) = affineSpan ℝ (K.p '' (τ : Set V)) := by
  have hτne := face_nonempty hd hτcard
  have hsub : K.p '' (τ : Set V) ⊆ K.hull σ ∩ K.hull γ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨v, hτσ hv, rfl⟩,
      subset_convexHull ℝ _ ⟨v, hτγ hv, rfl⟩⟩
  have hle := affineSpan_mono ℝ hsub
  have hdim := (K.meet σ hσ γ hγ hσγ).2
  have hdimτ := K.finrank_face hσ hτσ hτne
  apply Eq.symm
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _
    ((hτne.to_set.image K.p).affineSpan ℝ) hle
  apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
  rw [direction_affineSpan, direction_affineSpan]
  change finrank ℝ (vectorSpan ℝ (K.p '' (τ : Set V))) =
    finrank ℝ (vectorSpan ℝ (K.hull σ ∩ K.hull γ))
  change finrank ℝ (vectorSpan ℝ (K.hull σ ∩ K.hull γ)) = d - 2 at hdim
  omega

lemma inter_subset_affineSpan_ridge {σ γ τ : Finset V} (hd : 2 ≤ d)
    (hσ : σ ∈ K.facets) (hγ : γ ∈ K.facets) (hσγ : σ ≠ γ)
    (hτσ : τ ⊆ σ) (hτγ : τ ⊆ γ) (hτcard : τ.card = d - 1) :
    K.hull σ ∩ K.hull γ ⊆ affineSpan ℝ (K.p '' (τ : Set V)) := by
  rw [← K.affineSpan_inter_eq_ridge hd hσ hγ hσγ hτσ hτγ hτcard]
  exact subset_affineSpan ℝ _

/-- Removing a ridge from a simplex leaves one vertex, whose image is outside the ridge span. -/
lemma exists_apex {σ τ : Finset V} (hd : 2 ≤ d) (hσ : σ ∈ K.facets)
    (hτσ : τ ⊆ σ) (hτcard : τ.card = d - 1) :
    ∃ a ∉ τ, σ = insert a τ ∧ K.p a ∉ affineSpan ℝ (K.p '' (τ : Set V)) := by
  obtain ⟨a, ha, hea⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hτσ, by rw [K.card_facet σ hσ, hτcard]; omega⟩
  have hi : AffineIndepOn ℝ K.p (Set.insert a (τ : Set V)) := by
    have hi' : AffineIndepOn ℝ K.p (σ : Set V) := K.embed σ hσ
    rwa [← hea, Finset.coe_insert] at hi'
  exact ⟨a, ha, hea.symm, ((affineIndepOn_insert ℝ ha).mp hi).2⟩

lemma affineSpan_faces_inf {σ ρ τ : Finset V} (hσ : σ ∈ K.facets)
    (hρσ : ρ ⊆ σ) (hτσ : τ ⊆ σ) :
    affineSpan ℝ (K.p '' (ρ : Set V)) ⊓ affineSpan ℝ (K.p '' (τ : Set V)) =
      affineSpan ℝ (K.p '' ((ρ ∩ τ : Finset V) : Set V)) := by
  let pσ : ↥(σ : Set V) → EuclideanSpace ℝ (Fin d) := fun v => K.p v
  have heq (s : Set V) (hs : s ⊆ σ) :
      pσ '' ((↑) ⁻¹' s) = K.p '' s := by
    change (K.p ∘ ((↑) : ↥(σ : Set V) → V)) '' ((↑) ⁻¹' s) = _
    rw [Set.image_comp, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.mpr hs]
  have h := (K.embed σ hσ).inf_affineSpan_eq_affineSpan_inter
    (((↑) : ↥(σ : Set V) → V) ⁻¹' (ρ : Set V)) ((↑) ⁻¹' (τ : Set V))
  change affineSpan ℝ (pσ '' _) ⊓ affineSpan ℝ (pσ '' _) = affineSpan ℝ (pσ '' _) at h
  rw [heq _ hρσ, heq _ hτσ, ← Set.preimage_inter,
    heq _ (Set.inter_subset_left.trans hρσ)] at h
  simpa only [Finset.coe_inter] using h

/-- A prescribed ridge-dimensional intersection cannot lie in the spans of two different
ridges of one simplex. -/
lemma not_inter_subset_two_ridge_spans {σ ρ τ A B : Finset V} (hd : 2 ≤ d)
    (hσ : σ ∈ K.facets) (hρσ : ρ ⊆ σ) (hτσ : τ ⊆ σ)
    (hρcard : ρ.card = d - 1) (hτcard : τ.card = d - 1) (hρτ : ρ ≠ τ)
    (hA : A ∈ K.facets) (hB : B ∈ K.facets) (hAB : A ≠ B) :
    ¬K.hull A ∩ K.hull B ⊆
      (affineSpan ℝ (K.p '' (ρ : Set V)) ⊓ affineSpan ℝ (K.p '' (τ : Set V)) :
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) := by
  intro hsub
  rw [K.affineSpan_faces_inf hσ hρσ hτσ] at hsub
  obtain ⟨x, hx⟩ := (K.meet A hA B hB hAB).1
  have hne : (ρ ∩ τ).Nonempty := by
    obtain ⟨_, v, hv, _⟩ :=
      (affineSpan_nonempty ℝ).mp (show
        (affineSpan ℝ (K.p '' ((ρ ∩ τ : Finset V) : Set V)) : Set _).Nonempty from
          ⟨x, hsub hx⟩)
    exact ⟨v, hv⟩
  have hsp := affineSpan_le.mpr hsub
  have hdimle := Submodule.finrank_mono (AffineSubspace.direction_le hsp)
  rw [direction_affineSpan, direction_affineSpan] at hdimle
  have hdim := (K.meet A hA B hB hAB).2
  change finrank ℝ (vectorSpan ℝ (K.hull A ∩ K.hull B)) = d - 2 at hdim
  rw [hdim, K.finrank_face hσ (inter_subset_left.trans hρσ) hne] at hdimle
  have hlt : (ρ ∩ τ).card < ρ.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
    intro heq
    have hρτsub : ρ ⊆ τ := by
      rw [← heq]
      exact inter_subset_right
    exact hρτ (eq_of_subset_of_card_le hρτsub (by omega))
  have hpos := Finset.card_pos.mpr hne
  omega

end LinThrackle
end ReayThrackles

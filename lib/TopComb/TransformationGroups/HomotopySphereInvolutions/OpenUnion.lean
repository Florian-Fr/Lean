module

public import TopComb.Connectivity.Glue
public import TopComb.TransformationGroups.HomotopySphereInvolutions.PointRemoval

/-!
# Topology of unions of two open sets and of complements of lines

* `TopComb.simplyConnectedSpace_of_openEmbeddings`,
  `TopComb.relHomologyVanishes_of_openEmbeddings`: a union of two simply connected open sets with
  path connected intersection; the relative homology of a union of two open sets;
* `TopComb.simplyConnectedSpace_compl_line`, `TopComb.relHomologyVanishes_compl_line`: the
  complement of a properly embedded line in a product `M × ℝ`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module DifferentialGeometry.Topology CategoryTheory Limits

namespace TopComb

section Union

variable {X₁ X₂ X₃ W : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
  [TopologicalSpace W] {i₁ : X₁ → W} {i₂ : X₂ → W} {i₃ : X₃ → W}

/-- **Unions of two simply connected open sets** with path connected intersection. -/
theorem simplyConnectedSpace_of_openEmbeddings (h₁ : IsOpenEmbedding i₁) (h₂ : IsOpenEmbedding i₂)
    (h₃ : IsOpenEmbedding i₃) (hc : range i₁ ∪ range i₂ = univ)
    (hr : range i₃ = range i₁ ∩ range i₂) [SimplyConnectedSpace X₁] [SimplyConnectedSpace X₂]
    [PathConnectedSpace X₃] : SimplyConnectedSpace W := by
  have := h₁.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have := h₂.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  refine TauCeti.simplyConnectedSpace_of_interior_union (A := range i₁) (B := range i₂)
    (by rw [h₁.isOpen_range.interior_eq, h₂.isOpen_range.interior_eq, hc]) ?_
  rw [← hr]
  exact isPathConnected_range h₃.continuous

theorem relHomologyVanishes_range {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    {i : X → W} (hi : IsOpenEmbedding i) {S : Set W} (h : relHomologyVanishes X (i ⁻¹' S)) :
    relHomologyVanishes ↥(range i) (Subtype.val ⁻¹' S) :=
  SemifreeDisks.relHomologyVanishes_of_homeomorph hi.isEmbedding.toHomeomorph.symm (fun x => by
    conv_lhs => rw [← hi.isEmbedding.toHomeomorph.apply_symm_apply x]
    rfl) h

/-- **The homology of a union of two open sets relative to an open set** vanishes if it does so for
the two sets and for their intersection. -/
theorem relHomologyVanishes_of_openEmbeddings (h₁ : IsOpenEmbedding i₁) (h₂ : IsOpenEmbedding i₂)
    (h₃ : IsOpenEmbedding i₃) (hc : range i₁ ∪ range i₂ = univ)
    (hr : range i₃ = range i₁ ∩ range i₂) {S : Set W} (hS : IsOpen S)
    (v₁ : relHomologyVanishes X₁ (i₁ ⁻¹' S)) (v₂ : relHomologyVanishes X₂ (i₂ ⁻¹' S))
    (v₃ : relHomologyVanishes X₃ (i₃ ⁻¹' S)) : relHomologyVanishes W S := by
  set A := range i₁
  set B := range i₂
  have hCA : S ∩ A ⊆ A := inter_subset_right
  have hDB : S ∩ B ⊆ B := inter_subset_right
  have h1 := (SemifreeDisks.relHomologyVanishes_iff_ofInclusion hCA).1 (by
    convert relHomologyVanishes_range h₁ v₁ using 1
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩)
  have h2 := (SemifreeDisks.relHomologyVanishes_iff_ofInclusion hDB).1 (by
    convert relHomologyVanishes_range h₂ v₂ using 1
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩)
  have h3 := (SemifreeDisks.relHomologyVanishes_iff_ofInclusion (inter_subset_inter hCA hDB)).1
    (by
      convert (relHomologyVanishes_range h₃ v₃).congr hr (A' := S) rfl using 1
      ext x
      exact ⟨fun h => h.1.1, fun h => ⟨⟨h, x.2.1⟩, h, x.2.2⟩⟩)
  have h4 := (SemifreeDisks.relHomologyVanishes_iff_ofInclusion (union_subset_union hCA hDB)).2
    fun n => TopCat.isZero_singularHomology_ofInclusion_union (X := TopCat.of W)
      (ModuleCat.of ℤ ℤ) hCA hDB (h₁.isOpen_range.preimage continuous_subtype_val)
      (h₂.isOpen_range.preimage continuous_subtype_val)
      ((hS.inter h₁.isOpen_range).preimage continuous_subtype_val)
      ((hS.inter h₂.isOpen_range).preimage continuous_subtype_val) (h1 n) (h2 n) fun m _ => h3 m
  refine SemifreeDisks.relHomologyVanishes_of_homeomorph
    ((Homeomorph.setCongr hc).trans (Homeomorph.Set.univ W)).symm (fun x => ?_) h4
  have hx : x ∈ A ∪ B := hc ▸ mem_univ x
  exact ⟨fun h => hx.imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim (·.1) (·.1)⟩

end Union

/-- **Products with the line** relative to a lower part. -/
theorem relHomologyVanishes_prod_line (X : Type) [TopologicalSpace X] (a : ℝ) :
    relHomologyVanishes (X × ℝ) {p | p.2 < a} := by
  let r : unitInterval × (X × ℝ) → X × ℝ :=
    fun q => (q.2.1, q.2.2 - (1 - (q.1 : ℝ)) * max 0 (q.2.2 - (a - 1)))
  have hr : Continuous r := by fun_prop
  have hr₀ : ∀ p, (r (0, p)).2 < a := fun p => by
    change p.2 - (1 - ((0 : unitInterval) : ℝ)) * max 0 (p.2 - (a - 1)) < a
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, one_mul]
    linarith [le_max_right 0 (p.2 - (a - 1))]
  have hr₁ : ∀ p, r (1, p) = p := fun p => by simp [r]
  have hrA : ∀ s p, p.2 < a → (r (s, p)).2 < a := fun s p hp => by
    have := mul_nonneg (sub_nonneg.2 s.2.2) (le_max_left 0 (p.2 - (a - 1)))
    change p.2 - (1 - (s : ℝ)) * max 0 (p.2 - (a - 1)) < a
    linarith
  have h : isHomotopyEquivInclusion {p : X × ℝ | p.2 < a} (univ : Set (X × ℝ)) := by
    let e : ContinuousMap.HomotopyEquiv {p : X × ℝ | p.2 < a} (X × ℝ) :=
      { toFun := ⟨Subtype.val, continuous_subtype_val⟩
        invFun := ⟨fun p => ⟨r (0, p), hr₀ p⟩, by fun_prop⟩
        left_inv := ⟨⟨⟨fun q => ⟨r (q.1, q.2.1), hrA _ _ q.2.2⟩, by fun_prop⟩, fun _ => rfl,
          fun p => Subtype.ext (hr₁ p.1)⟩⟩
        right_inv := ⟨⟨⟨r, hr⟩, fun _ => rfl, hr₁⟩⟩ }
    exact ⟨e.trans (Homeomorph.Set.univ _).symm.toHomotopyEquiv, fun _ => rfl⟩
  exact SemifreeDisks.relHomologyVanishes_of_homeomorph (Homeomorph.Set.univ _).symm
    (fun _ => Iff.rfl) h.relHomologyVanishes

section Line

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {θ : Euc m × ℝ → Y}

/-- The line `θ(0 × ℝ)`. -/
def axisLine (θ : Euc m × ℝ → Y) : Set Y := θ '' {p | p.1 = 0}

/-- The product of the punctured space with the line, in the range of a tube. -/
theorem isOpenEmbedding_punctured (hθ : IsOpenEmbedding θ) :
    IsOpenEmbedding (fun p : ({0}ᶜ : Set (Euc m)) × ℝ => θ (p.1, p.2)) :=
  hθ.comp ((isOpen_compl_singleton.isOpenEmbedding_subtypeVal).prodMap .id)

theorem range_punctured (hθ : IsOpenEmbedding θ) :
    range (fun p : ({0}ᶜ : Set (Euc m)) × ℝ => θ (p.1, p.2)) = (axisLine θ)ᶜ ∩ range θ := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun ⟨q, hq, h⟩ => p.1.2 ((congrArg Prod.fst (hθ.injective h)).symm.trans hq), ⟨_, rfl⟩⟩
  · rintro ⟨h, ⟨p, rfl⟩⟩
    exact ⟨(⟨p.1, fun h0 => h ⟨p, h0, rfl⟩⟩, p.2), rfl⟩

/-- **Removing a properly embedded line** from a simply connected manifold of dimension at least
`4`. -/
theorem simplyConnectedSpace_compl_line (hθ : IsOpenEmbedding θ) (hm : 3 ≤ m)
    (hc : IsClosed (axisLine θ)) [SimplyConnectedSpace Y] :
    SimplyConnectedSpace ((axisLine θ)ᶜ : Set Y) := by
  have := FrProd.simplyConnectedSpace_punct (Euc m)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have : SimplyConnectedSpace (Euc m) := inferInstance
  let e : range θ ≃ₜ ℝ × Euc m :=
    hθ.isEmbedding.toHomeomorph.symm.trans (Homeomorph.prodComm _ _)
  let e' : ↥((axisLine θ)ᶜ ∩ range θ) ≃ₜ ℝ × ({0}ᶜ : Set (Euc m)) :=
    ((Homeomorph.setCongr (range_punctured hθ).symm).trans
      (isOpenEmbedding_punctured hθ).isEmbedding.toHomeomorph.symm).trans (Homeomorph.prodComm _ _)
  obtain ⟨h1, h2⟩ := SemifreeDisks.fullyFaithful_of_fst e e' fun x => by
    obtain ⟨p, hp⟩ := e'.symm.surjective x
    subst hp
    rw [e'.apply_symm_apply]
    have h3 : e.symm (p.1, p.2.1) = ⟨e'.symm p, (e'.symm p).2.2⟩ := Subtype.ext rfl
    exact (congrArg Prod.fst (e.symm_apply_eq.1 h3)).symm
  obtain ⟨v, hv⟩ : ∃ v : Euc m, v ≠ 0 := by
    have : Nontrivial (Euc m) :=
      nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    exact exists_ne 0
  have hn : ∀ t, θ (v, t) ∈ (axisLine θ)ᶜ := fun t ⟨q, hq, h⟩ =>
    hv ((congrArg Prod.fst (hθ.injective h)).symm.trans hq)
  have hpc : PathConnectedSpace (range θ) :=
    hθ.isEmbedding.toHomeomorph.surjective.pathConnectedSpace
    hθ.isEmbedding.toHomeomorph.continuous
  refine SemifreeDisks.simplyConnectedSpace_of_interior_cover (B := range θ) ?_ ⟨_, hn 0⟩
    fun x => ⟨⟨θ (v, 0), hn 0, ⟨_, rfl⟩⟩, PathConnectedSpace.joined _ _⟩
  rw [hc.isOpen_compl.interior_eq, hθ.isOpen_range.interior_eq]
  exact eq_univ_of_forall fun y => (em (y ∈ axisLine θ)).elim
    (fun ⟨p, _, h⟩ => Or.inr ⟨p, h⟩) Or.inl

/-- **Removing a properly embedded line** from a pair with vanishing homology, if the pair is a
product near the line. -/
theorem relHomologyVanishes_compl_line (hθ : IsOpenEmbedding θ) (hc : IsClosed (axisLine θ))
    {S : Set Y} {a : ℝ} (hS : ∀ p, θ p ∈ S ↔ p.2 < a) (h : relHomologyVanishes Y S) :
    relHomologyVanishes ↥((axisLine θ)ᶜ : Set Y) (Subtype.val ⁻¹' S) := by
  refine SemifreeDisks.relHomologyVanishes_compl hc hθ.isOpen_range (image_subset_range _ _) h ?_
  have h1 := relHomologyVanishes_range (isOpenEmbedding_punctured hθ) (S := S) (by
    convert relHomologyVanishes_prod_line ({0}ᶜ : Set (Euc m)) a using 1
    ext p
    exact hS _)
  exact h1.congr (range_punctured hθ) rfl

end Line

end TopComb

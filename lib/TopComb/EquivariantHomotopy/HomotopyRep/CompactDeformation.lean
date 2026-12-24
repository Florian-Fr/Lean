module

public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.OpenCell
public import TopComb.GCW.RelSubcomplex
public import TopComb.GCW.WhiteheadSets

/-!
# Deformations with locally compact image

Let `G` be a compact group and `X` a finite-dimensional G-complex. The identity of `X` is
G-homotopic to a G-map which carries a neighbourhood of every point into a compact set. The
argument is by induction over the skeleta, using that they are G-cofibrations. For a complex
which is not locally finite the identity does not have this property.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace TopComb

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

/-- Every point has a neighbourhood with image in a compact set. -/
def IsLocallyCompactMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∃ L, IsCompact L ∧ MapsTo f U L

section Retraction

variable [ContinuousSMul G X]

/-- A G-cofibration `A ⊆ X` has a neighbourhood which a G-deformation of `X` carries into `A`,
keeping `A` fixed. -/
theorem IsGCofibration.exists_deformation {A : Set X} (hA : IsGCofibration G A) :
    ∃ (ρ : GMap G X X) (N : Set X), IsGHomotopic G (ContinuousMap.id X) ρ.1 ∧ IsOpen N ∧ A ⊆ N ∧
      MapsTo ρ.1 N A ∧ ∀ a ∈ A, ρ.1 a = a := by
  classical
  obtain ⟨-, hG, hE⟩ := hA
  let Z := {z : I × X // z.1 = 0 ∨ z.2 ∈ A}
  let act : MulAction G Z :=
    { smul := fun g z => ⟨(z.1.1, g • z.1.2), z.2.imp id fun h => hG g _ h⟩
      one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul _ _))
      mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (mul_smul _ _ _)) }
  have : ContinuousSMul G Z := ⟨Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_snd).fst.prodMk
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd).snd)) _⟩
  let f : C(X, Z) := ⟨fun x => ⟨(0, x), .inl rfl⟩, by fun_prop⟩
  let φ : I × X → Z := fun p => if h : p.2 ∈ A then ⟨p, .inr h⟩ else f p.2
  have hφ : ∀ t, ∀ a, (h : a ∈ A) → φ (t, a) = ⟨(t, a), .inr h⟩ := fun t a h => dite_eq_left h
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := hE Z f φ (fun _ _ => rfl) (by
      rw [IsEmbedding.subtypeVal.continuousOn_iff]
      exact continuousOn_id.congr fun p hp => by
        change (φ (p.1, p.2)).1 = p
        rw [hφ _ _ hp.2])
    (fun g t a ha => by
      rw [hφ _ _ ha, hφ _ _ (hG g a ha)]
      rfl) (fun a ha => by
      rw [hφ _ _ ha]
      rfl)
  let π : C(Z, I × X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨⟨⟨fun x => (π (Φ (1, x))).2, by fun_prop⟩, fun g x => by
      change (π (Φ (1, g • x))).2 = _
      rw [hΦG]
      rfl⟩, {x | (π (Φ (1, x))).1 ≠ 0},
    ⟨⟨fun p => (π (Φ p)).2, by fun_prop⟩, fun g t x => ?_, fun x => ?_, fun _ => rfl⟩,
    isOpen_ne_fun (by fun_prop) continuous_const, fun a ha => ?_,
    fun x hx => (Φ (1, x)).2.resolve_left hx, fun a ha => ?_⟩
  · change (π (Φ (t, g • x))).2 = _
    rw [hΦG]
    rfl
  · change (π (Φ (0, x))).2 = x
    rw [hΦ0]
    rfl
  · change (π (Φ (1, a))).1 ≠ 0
    rw [hΦA 1 a ha, hφ _ _ ha]
    exact one_ne_zero
  · change (π (Φ (1, a))).2 = a
    rw [hΦA 1 a ha, hφ _ _ ha]
    rfl

end Retraction

/-- **Deformation to a map with locally compact image.** -/
theorem RelGCWComplex.exists_locallyCompactMap [CompactSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G X] (K : GCWComplex G (univ : Set X)) {n : ℕ} (hn : K.skeletonLT n = univ) :
    ∃ f : GMap G X X, IsGHomotopic G (ContinuousMap.id X) f.1 ∧ IsLocallyCompactMap f.1 := by
  have key : ∀ m, ∃ f : GMap G X X, IsGHomotopic G (ContinuousMap.id X) f.1 ∧
      ∀ x ∈ K.skeletonLT m, ∃ U ∈ 𝓝 x, ∃ L, IsCompact L ∧ MapsTo f.1 U L := by
    intro m
    induction m with
    | zero =>
      refine ⟨GMap.id, .refl (GMap.id : GMap G X X), fun x hx => ?_⟩
      rw [K.skeletonLT_zero] at hx
      exact hx.elim
    | succ m ih =>
      obtain ⟨f, hf, hfL⟩ := ih
      obtain ⟨ρ, N, hρ, hN, hAN, hNA, hρA⟩ :=
        ((K.isSubcomplex_skeletonLT (m + 1)).rel.isGCofibration).exists_deformation
      refine ⟨f.comp ρ, hρ.trans (hf.comp_right ρ), fun x hx => ?_⟩
      by_cases hxm : x ∈ K.skeletonLT m
      · obtain ⟨U, hU, L, hL, hUL⟩ := hfL x hxm
        refine ⟨ρ.1 ⁻¹' U, ρ.1.continuous.continuousAt.preimage_mem_nhds ?_, L, hL,
          fun y hy => hUL hy⟩
        rwa [hρA x hx]
      · obtain ⟨j, g, z, hz, hxz⟩ := (K.cells m).exists_eq x hx hxm
        have hxj : x ∈ (K.cells m).openCell j := ⟨g, z, hz, hxz⟩
        have hc := (K.cells m).isClosed_diff_openCell (K.isClosed_skeletonLT m) j
        refine ⟨N ∩ ρ.1 ⁻¹' (K.skeletonLT (m + 1) \ (K.cells m).openCell j)ᶜ,
          ((hN.inter (hc.isOpen_compl.preimage ρ.1.continuous)).mem_nhds
            ⟨hAN hx, fun h => h.2 ?_⟩),
          f.1 '' (K.cells m).closedCell j, ?_, fun y hy => ?_⟩
        · rwa [hρA x hx]
        · exact (isCompact_range ((K.cells m).continuous_cellMap j)).image f.1.continuous
        · refine mem_image_of_mem _ ((K.cells m).openCell_subset_closedCell j ?_)
          by_contra h
          exact hy.2 ⟨hNA hy.1, h⟩
  obtain ⟨f, hf, hfL⟩ := key n
  exact ⟨f, hf, fun x => hfL x (by rw [hn]; trivial)⟩

end TopComb

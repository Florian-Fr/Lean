module

public import TopComb.TopologicalPach.DiagonalManifoldCharts
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-! # Supported mod-two diagonal class of a compact manifold

The diagonal pair over the first factor is locally a product with a pointed manifold pair.
Its fibre cohomology is a single copy of F₂ in the manifold dimension, by the local homology
calculation and universal coefficients. The general mod-two Thom class theorem produces
a genuine relative cohomology class restricting nontrivially to every pointed slice.
-/

@[expose] public section

noncomputable section
open Set Function Topology Metric TauCeti CategoryTheory MonoidalCategory Limits Module
open AlgebraicTopology
open TopComb.HyperplaneCut TopComb.ConePair TopComb.BorelDimension

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {B E : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]

/-- Restrict a parameterized point push to a subset of its parameter neighbourhood, and
identify the reference point of the fibre using a homeomorphism of the manifold. -/
def chartOfPointPush {x₀ x : B} {W T : Set B} (hTW : T ⊆ W) (h : B ≃ₜ B) (hh : h x₀ = x)
    (F : B × W ≃ₜ B × W) (hF : ∀ p, (F p).2 = p.2) (hFx : ∀ y : W, (F (x,y)).1 = y) :
    PairChart (F := TopCat.of B) ({x₀}ᶜ : Set (TopCat.of B))
      (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
      (diagonalComplement (TopCat.of B)) T := by
  let toW : C(T,W) := ContinuousMap.inclusion hTW
  have hFs (p : B × W) : (F.symm p).2 = p.2 := by rw [← hF (F.symm p), F.apply_symm_apply]
  let e : T × B ≃ₜ ↥(Prod.fst ⁻¹' T : Set (B × B)) :=
    { toFun := fun p => ⟨((p.1 : B),(F (h p.2,toW p.1)).1),p.1.2⟩
      invFun := fun q => let y : T := ⟨q.1.1,q.2⟩
        (y,h.symm (F.symm (q.1.2,toW y)).1)
      left_inv := by
        rintro ⟨y,z⟩
        have hz : ((F (h z,toW y)).1,toW y) = F (h z,toW y) :=
          Prod.ext rfl (hF (h z,toW y)).symm
        change (y,h.symm (F.symm ((F (h z,toW y)).1,toW y)).1) = (y,z)
        rw [hz,F.symm_apply_apply,h.symm_apply_apply]
      right_inv := by
        intro q
        let y : T := ⟨q.1.1,q.2⟩
        have hz : ((F.symm (q.1.2,toW y)).1,toW y) = F.symm (q.1.2,toW y) :=
          Prod.ext rfl (hFs (q.1.2,toW y)).symm
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (F (h (h.symm (F.symm (q.1.2,toW y)).1),toW y)).1 = q.1.2
          rw [h.apply_symm_apply,hz,F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact
    { base := TopCat.of T
      total := e
      baseHomeo := Homeomorph.refl _
      mem_iff := by
        rintro ⟨y,z⟩
        change (y : B) ≠ (F (h z,toW y)).1 ↔ z ∈ ({x₀}ᶜ : Set B)
        rw [mem_compl_iff,mem_singleton_iff]
        constructor
        · intro hne hzx
          apply hne
          rw [hzx,hh,hFx]
          rfl
        · intro hne heq
          apply hne
          apply h.injective
          have hp : F (h z,toW y) = F (x,toW y) := by
            apply Prod.ext
            · rw [hFx]
              exact heq.symm
            · exact (hF (h z,toW y)).trans (hF (x,toW y)).symm
          exact (congrArg Prod.fst (F.injective hp)).trans hh.symm
      proj := fun _ => rfl }

include E in
/-- The punctured manifold pair over the first projection of its square is locally a product. -/
theorem diagonal_isLocalProduct (x₀ : B) :
    ∃ V : B → Set B, IsLocalProduct
      (F := TopCat.of B) ({x₀}ᶜ : Set (TopCat.of B))
      (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
      (diagonalComplement (TopCat.of B)) V := by
  classical
  choose W hW hWn F hF hFx using
    (fun x : B => exists_local_point_push_family (E := E) x)
  have hhom (x : B) : ∃ h : B ≃ₜ B, h x₀ = x := by
    obtain ⟨h, -, hh⟩ := exists_isotopicToId_move E (K := (∅ : Set B)) isClosed_empty
      (by simpa using (isPreconnected_univ : IsPreconnected (univ : Set B)))
      (x := x₀) (y := x) (by simp) (by simp)
    exact ⟨h,hh⟩
  refine ⟨fun x => interior (W x), ⟨fun _ => isOpen_interior, ?_, ?_⟩⟩
  · exact eq_univ_of_forall fun y => mem_iUnion.2 ⟨y,mem_interior_iff_mem_nhds.2 (hWn y)⟩
  · intro x T _ hTV
    obtain ⟨h,hh⟩ := hhom x
    exact ⟨chartOfPointPush (hTV.trans interior_subset) h hh (F x) (hF x) (hFx x)⟩

omit [CompactSpace B] [ConnectedSpace B] in
/-- The pointed manifold pair has one generator in degree the manifold dimension. -/
theorem exists_pointed_pair_generator (x : B) {d : ℕ} (hd : finrank ℝ E = d) :
    ∃ g : (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of B))).singularCohomology
      coeffTwo (ZMod 2) coeffTwo d, IsGenerator (k := ZMod 2) g := by
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of B))
  let e : (P.singularHomology coeffTwo d : ModuleCat.{0} (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 :=
    localHomologySingletonLinearEquiv coeffTwo hd (LinearEquiv.refl _ _) x
  let c := P.singularCohomologyDualEquiv (k := ZMod 2) d
  let g := c.symm e.toLinearMap
  have heg : e.toLinearMap ≠ 0 := by
    intro h
    have hx := congrArg (fun f : (P.singularHomology coeffTwo d : ModuleCat.{0} (ZMod 2)) →ₗ[ZMod 2] ZMod 2 =>
      f (e.symm 1)) h
    simp at hx
  have hgn : g ≠ 0 := c.symm.map_ne_zero_iff.2 heg
  refine ⟨g,isGenerator_of hgn ?_ ?_⟩
  · intro v
    refine ⟨c v (e.symm 1), c.injective ?_⟩
    rw [map_smul, show g = c.symm e.toLinearMap from rfl, LinearEquiv.apply_symm_apply]
    ext y
    change c v (e.symm 1) * e y = c v y
    have hy : y = (e y) • e.symm 1 := e.injective (by simp)
    conv_rhs => rw [hy,map_smul,smul_eq_mul,mul_comm]
  · intro m hm
    have hz := isZero_singularHomology_complSingleton_of_ne coeffTwo (chartAt E x)
      (mem_chart_source E x) hd hm
    have hsub := ModuleCat.subsingleton_of_isZero hz
    exact (P.singularCohomologyDualEquiv (k := ZMod 2) m).toEquiv.subsingleton

/-- Actual supported diagonal Thom class for a compact connected topological manifold. -/
theorem exists_manifold_diagonal_class {d : ℕ} (hd : finrank ℝ E = d) (hdpos : 0 < d) :
    ∃ D : (diagPair (TopCat.of B)).singularCohomology coeffTwo (ZMod 2) coeffTwo d,
      IsThomClass (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
        (diagonalComplement (TopCat.of B)) D := by
  obtain ⟨x₀⟩ : Nonempty B := inferInstance
  obtain ⟨V,hV⟩ := diagonal_isLocalProduct (E := E) x₀
  obtain ⟨g,hg⟩ := exists_pointed_pair_generator x₀ hd
  obtain ⟨D,hD,-⟩ := existsUnique_isThomClass hg hV hdpos
  exact ⟨D,hD⟩

end TopComb.TopologicalPach

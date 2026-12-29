module

public import TopComb.TopologicalPach.DiagonalManifoldThom
public import TopComb.TopologicalPach.CompactModTwo

/-! # Normalization of the manifold diagonal class

The fibre restriction of the Thom class gives a nonzero pointed local class. Its ordinary
image evaluates to one on a nonzero mod-two fundamental class, by the local homology
restriction and naturality of the Kronecker pairing. -/

@[expose] public section

noncomputable section
open Set CategoryTheory MonoidalCategory Limits Module TauCeti AlgebraicTopology TopCat
open TopComb.HyperplaneCut TopComb.ConePair

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A slice of a diagonal pair, as a map of pairs. -/
def pointedSlice (M : TopCat.{0}) (y : M) :
    TopPair.ofSubset ({y}ᶜ : Set M) ⟶ diagPair M :=
  TopPair.ofSubsetMap (fixingFirst M M y) (fun _ hx => fun hh => hx hh.symm)

/-- The restriction over a singleton factors through the pointed manifold slice. -/
def fibreToPointed (M : TopCat.{0}) (y : M) :
    overPair (CartesianMonoidalCategory.fst M M) (diagonalComplement M) {y} ⟶
      TopPair.ofSubset ({y}ᶜ : Set M) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun z => (z.1 : M × M).2, continuous_snd.comp continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun z => ⟨(z.1 : M × M).2, fun he =>
      z.2.2 ((show (z.1 : M × M).1 = y from z.2.1).trans he.symm)⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

theorem fibreToPointed_comp (M : TopCat.{0}) (y : M) :
    fibreToPointed M y ≫ pointedSlice M y =
      restrictPreimagePairMap (CartesianMonoidalCategory.fst M M) (diagonalComplement M) {y} := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, pointedSlice,
    TopPair.ofSubsetMap_fst_apply, restrictPreimagePairMap_fst_apply]
  change (y,(z.1 : M × M).2) = (z.1 : M × M)
  exact Prod.ext (show (z.1 : M × M).1 = y from z.2).symm rfl

/-- The Thom class restricts nontrivially along the actual pointed slice map. -/
theorem pointedSlice_class_ne_zero {M : TopCat.{0}} {d : ℕ}
    {D : (diagPair M).singularCohomology coeffTwo (ZMod 2) coeffTwo d}
    (hD : IsThomClass (CartesianMonoidalCategory.fst M M) (diagonalComplement M) D) (y : M) :
    TopPair.singularCohomologyMap (pointedSlice M y) d D ≠ 0 := by
  intro h0
  apply hD y
  rw [← fibreToPointed_comp, TopPair.singularCohomologyMap_comp_apply, h0, map_zero]

variable {B E : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]

/-- The ordinary image of the supported diagonal class pairs to one on each slice and the
actual nonzero top homology class of a compact connected manifold. -/
theorem diagonal_manifold_slice_degree {d : ℕ} (hd : finrank ℝ E = d)
    {D : (diagPair (TopCat.of B)).singularCohomology coeffTwo (ZMod 2) coeffTwo d}
    (hD : IsThomClass (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
        (diagonalComplement (TopCat.of B)) D)
    {μ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj coeffTwo).obj (TopCat.of B)}
    (hμ : μ ≠ 0) (y : B) :
    (TopCat.of B).singularKronecker (ZMod 2) d
      (TopCat.singularCohomologyMap (fixingFirst (TopCat.of B) (TopCat.of B) y) d
        ((diagPair (TopCat.of B)).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d D)) μ = 1 := by
  let P := TopPair.ofSubset ({y}ᶜ : Set (TopCat.of B))
  let b := TopPair.singularCohomologyMap (pointedSlice (TopCat.of B) y) d D
  have hb : b ≠ 0 := pointedSlice_class_ne_zero hD y
  have hπ : P.singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d b =
      TopCat.singularCohomologyMap (fixingFirst (TopCat.of B) (TopCat.of B) y) d
        ((diagPair (TopCat.of B)).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d D) :=
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap _ _ d D
  rw [← hπ]
  exact modTwo_point_class_eval_one hd y hμ b hb

/-- A compact connected topological manifold without boundary has a supported relative diagonal
class and a nonzero top homology class with the required slice normalization. -/
theorem exists_normalized_manifold_diagonal {d : ℕ} (hd : finrank ℝ E = d) (hdpos : 0 < d) :
    ∃ (D : (diagPair (TopCat.of B)).singularCohomology coeffTwo (ZMod 2) coeffTwo d)
      (μ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj coeffTwo).obj (TopCat.of B)),
      μ ≠ 0 ∧ ∀ y : B, (TopCat.of B).singularKronecker (ZMod 2) d
        (TopCat.singularCohomologyMap (fixingFirst (TopCat.of B) (TopCat.of B) y) d
          ((diagPair (TopCat.of B)).singularCohomologyπ coeffTwo (ZMod 2) coeffTwo d D)) μ = 1 := by
  obtain ⟨D,hD⟩ := exists_manifold_diagonal_class (B := B) hd hdpos
  obtain ⟨μ,hμ⟩ := exists_nonzero_modTwo_top (M := B) hd
  exact ⟨D,μ,hμ,diagonal_manifold_slice_degree hd hD hμ⟩

end TopComb.TopologicalPach

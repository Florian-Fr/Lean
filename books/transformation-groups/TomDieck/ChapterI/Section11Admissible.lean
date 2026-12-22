module

public import TopComb.TransformationGroups.DiscreteManifold

/-!
# Chapter I, Sections 10 and 11.C. The discrete fundamental category and admissibility

T. tom Dieck, *Transformation Groups*, (10.9) and (11.40), pp. 75 and 90–91.
A path of orbit maps shifts the endpoint of a path in an equivariant mapping
space. The discrete fundamental category identifies representatives under this
operation. In the restriction of a homogeneous space to an open subgroup the
selected subgroup orbit is constant along every such path.
-/

@[expose] public section

open TopComb CategoryTheory TopComb.DiscreteFundamental

universe u

namespace TomDieck

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X]

/-- **Definition I.(10.9)** (p. 75). Representatives and their identification by paths
of orbit maps in the discrete fundamental category. The equivalence of the shifted
path classes is the endpoint-relative homotopy condition. -/
theorem definition_I_10_9 (x y z : DiscreteFundamental G X) :
    (∀ u : x ⟶ y, ∃ f : Arrow x y, arrow f = u) ∧
    (∀ f g : Arrow x y, arrow f = arrow g ↔ ∃ p : Path f.base g.base,
      f.path.trans (Path.Homotopic.Quotient.mk (p.map (eqPost y.map).continuous)) = g.path) ∧
    (∀ (f : Arrow x y) (g : Arrow y z), arrow f ≫ arrow g = arrow (f.comp g)) :=
  ⟨arrow_surjective, fun _ _ => arrow_eq, arrow_comp⟩

variable [ContinuousSMul G X] {H : Subgroup G} [CompactSpace H]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E H] [ChartedSpace F G]

variable (X H) in
/-- **Proposition I.(11.40)(i)** (pp. 90–91). The inclusion of compact manifold groups
of equal dimension induces a K-admissible functor on discrete fundamental categories. -/
theorem proposition_I_11_40_i (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    KAdmissible (manifoldChange X H hdim) :=
  manifoldChange_admissible X H hdim

/-- **Proposition I.(11.40)(ii)** (p. 91). Count each restricted orbit once if it has a
point with stabilizer `K` whose image can be joined to the given point in `X^K`. -/
theorem proposition_I_11_40_ii (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (x : DiscreteFundamental H X) (y : DiscreteFundamental G X) :
    irreducibleIndex (manifoldChange X H hdim) x y =
      Cardinal.mk {i : Pieces H y // ∃ t : y.Orb, piece H t = i ∧
        MulAction.stabilizer H t = x.sub ∧
        ∃ p : {a : X // ∀ h ∈ x.sub, h • a = a},
          p.val = y.map t ∧ Joined (fixedPointEquiv x.sub x.map) p} :=
  manifoldChange_index hdim x y

end TomDieck

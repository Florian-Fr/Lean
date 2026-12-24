module

public import TopComb.BorelGeneralGroups.Restriction
public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The Borel construction as a fibre bundle, and the exact sequence of a Borel pair

Let `G` be a topological group and `(X, A)` a pair of `G`-spaces. The projection
`p_X : X_G = EG ×_G X → BG` is a locally trivial bundle with fibre `X`: the sets of points of `BG`
with a nonzero `i`-th coordinate form a countable numerable cover, and over them there are
trivializations that carry `A_G` to the product with `A`. The connecting homomorphism of the pair
`(X_G, A_G)` is linear up to sign for the products with classes of `X_G` and of `BG`. See T. tom
Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.1), (1.4) and (1.5).

* `TopComb.JoinBorel.columnTrivialization`, `TopComb.JoinBorel.columnTrivialization_mem_iff`: the
  trivializations;
* `TopComb.JoinBorel.delta_cup`, `TopComb.JoinBorel.delta_baseAct`: products and the connecting
  homomorphism;
* `TopComb.JoinBorel.forget_baseAct`, `TopComb.JoinBorel.restrict_baseAct`: the other maps of the
  exact sequence are linear over `H*(BG)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti TopCat

namespace TopComb.JoinBorel

open MilnorJoin

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

variable (G X) in
/-- **The bundle `X_G → BG` with fibre `X`** (T. tom Dieck, *Transformation Groups*, III.(1.1)): the
trivialization over the open set of points with a nonzero `i`-th coordinate,
`[e, x] ↦ ([e], l⁻¹ x)`, where `l ∈ G` is the `i`-th coordinate of `e`. -/
def columnTrivialization (i : ℕ) : Bundle.Trivialization X (proj G X) where
  toFun z := (proj G X z, chartInv i z)
  invFun := chartFun i
  source := proj G X ⁻¹' columnSet G i
  target := columnSet G i ×ˢ univ
  map_source' _ hz := ⟨hz, trivial⟩
  map_target' z hz := by
    rw [mem_preimage, proj_chartFun]
    exact hz.1
  left_inv' z hz := congrArg Subtype.val
    ((chartHomeomorph (F := X) i (subset_refl (columnSet G i))).apply_symm_apply ⟨z, hz⟩)
  right_inv' z hz := congrArg (fun w : columnSet G i × X ↦ ((w.1 : MilnorJoin.Base G), w.2))
    ((chartHomeomorph (F := X) i (subset_refl (columnSet G i))).symm_apply_apply (⟨z.1, hz.1⟩, z.2))
  open_source := (isOpen_columnSet i).preimage (proj G X).continuous
  open_target := (isOpen_columnSet i).prod isOpen_univ
  continuousOn_toFun := (proj G X).continuous.continuousOn.prodMk
    (continuousOn_iff_continuous_domRestrict.2 (continuousOn_chartInv (subset_refl _)))
  continuousOn_invFun := continuousOn_iff_continuous_domRestrict.2
    ((continuousOn_chartFun (F := X) (subset_refl (columnSet G i))).comp
      (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) fun z ↦ z.2.1) (by fun_prop)))
  baseSet := columnSet G i
  open_baseSet := isOpen_columnSet i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- Every point of `BG` lies in the base set of one of the trivializations. -/
theorem exists_mem_baseSet (b : MilnorJoin.Base G) :
    ∃ i, b ∈ (columnTrivialization G X i).baseSet :=
  mem_iUnion.1 ((iUnion_columnSet (G := G)).symm ▸ mem_univ b)

/-- The trivializations carry `A_G` to the product of the base set with `A`. -/
theorem columnTrivialization_mem_iff (A : SubMulAction G X) {i : ℕ} {z : Space G X}
    (hz : proj G X z ∈ columnSet G i) :
    (columnTrivialization G X i z).2 ∈ A ↔ z ∈ range (incl A) := by
  induction z using Quotient.inductionOn with | _ z
  rw [mk_mem_range_incl]
  have h : chartInv i (Quotient.mk _ z : Space G X) = (columnLabel i z.1)⁻¹ • z.2 :=
    chartInv_mk hz z.2
  change chartInv i (Quotient.mk _ z : Space G X) ∈ A ↔ _
  rw [h]
  refine ⟨fun h' ↦ ?_, fun h' ↦ A.smul_mem _ h'⟩
  have h'' := A.smul_mem (columnLabel i z.1) h'
  rwa [smul_inv_smul] at h''

/-! ### Products and the exact sequence -/

section Products

variable {k : Type} [CommRing k] (A : SubMulAction G X)

/-- **Products and the connecting homomorphism** (T. tom Dieck, *Transformation Groups*,
III.(1.5)): `δ(a|_{A_G} ⌣ b) = (-1)^p a ⌣ δ b` in `H*_G(X, A; k)` for `a ∈ Hᵖ_G(X; k)` and
`b ∈ H^q_G(A; k)`. -/
theorem delta_cup {p q n : ℕ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (a : CohomologyGroup k (of (Space G X)) p) (b : CohomologyGroup k (of (Space G A)) q) :
    PairLocalization.delta (ModuleCat.of k k) (pair A) n
        (cohomologyCup h (cohomologyMap (ofHom (incl A)) p a) b) =
      (-1 : ℤ) ^ p • PairCohomology.cup (P := pair A) h' a
        (PairLocalization.delta (ModuleCat.of k k) (pair A) q b) :=
  TopPair.singularCohomologyδ_singularCup k (pair A) (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom h rfl rfl h' a b

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The restriction `H*_G(X; k) → H*_G(A; k)` is linear over `H*(BG; k)`. -/
theorem restrict_baseAct {p q n : ℕ} (h : p + q = n)
    (x : CohomologyGroup k (of (MilnorJoin.Base G)) p) (y : CohomologyGroup k (of (Space G X)) q) :
    cohomologyMap (ofHom (incl A)) n (cohomologyCup h (cohomologyMap (projHom G X) p x) y) =
      cohomologyCup h (cohomologyMap (projHom G A) p x) (cohomologyMap (ofHom (incl A)) q y) := by
  have h₀ : ofHom (incl A) ≫ projHom G X = projHom G A :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  rw [cohomologyMap_cup, ← cohomologyMap_comp, h₀]

omit A in
/-- The map `H*(X, A; k) → H*(X; k)` of a pair is linear over `H*(X; k)`. -/
theorem forget_pairCup (P : TopPair.{0}) {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup k P.fst p)
    (y : PairCohomology.Group k P q) :
    PairLocalization.forget (ModuleCat.of k k) P n (PairCohomology.cup h a y) =
      cohomologyCup h a (PairLocalization.forget (ModuleCat.of k k) P q y) :=
  TopPair.singularCohomologyπ_singularCup k P _ _ _ _ _ h _ _

/-- The map `H*_G(X, A; k) → H*_G(X; k)` is linear over `H*(BG; k)`. -/
theorem forget_baseAct {p q n : ℕ} (h : p + q = n)
    (x : CohomologyGroup k (of (MilnorJoin.Base G)) p) (y : PairCohomology.Group k (pair A) q) :
    PairLocalization.forget (ModuleCat.of k k) (pair A) n (baseAct A h x y) =
      cohomologyCup h (cohomologyMap (projHom G X) p x)
        (PairLocalization.forget (ModuleCat.of k k) (pair A) q y) :=
  forget_pairCup (pair A) h (cohomologyMap (projHom G X) p x) y

/-- The connecting homomorphism `H*_G(A; k) → H*_G(X, A; k)` is linear over `H*(BG; k)` up to the
sign `(-1)^p`, `p` the degree of the class of `BG`. -/
theorem delta_baseAct {p q n : ℕ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (x : CohomologyGroup k (of (MilnorJoin.Base G)) p) (b : CohomologyGroup k (of (Space G A)) q) :
    PairLocalization.delta (ModuleCat.of k k) (pair A) n
        (cohomologyCup h (cohomologyMap (projHom G A) p x) b) =
      (-1 : ℤ) ^ p • baseAct A h' x (PairLocalization.delta (ModuleCat.of k k) (pair A) q b) := by
  have h₀ : ofHom (incl A) ≫ projHom G X = projHom G A :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  have h₁ := delta_cup A h h' (cohomologyMap (projHom G X) p x) b
  have h₂ : cohomologyMap (ofHom (incl A)) p (cohomologyMap (projHom G X) p x) =
      cohomologyMap (projHom G A) p x :=
    (cohomologyMap_comp (ofHom (incl A)) (projHom G X) p x).symm.trans
      (congrArg (fun g ↦ cohomologyMap (K := k) g p x) h₀)
  exact (congrArg (fun z ↦ PairLocalization.delta (ModuleCat.of k k) (pair A) n
    (cohomologyCup h z b)) h₂).symm.trans h₁

end Products

end TopComb.JoinBorel

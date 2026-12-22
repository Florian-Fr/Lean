module

public import TopComb.Index.EquivHopf.ManifoldOrientation
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation

/-!
# Products of local cohomology classes

Compactify each coordinate space separately by a sphere. The punctured sphere
is contractible, so the positive-degree local orientations lift to absolute
cycles. The ordinary cross product pairs to one with the relative cup of the
two duals. Excision then gives the corresponding local calculation on an
open product of charts.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TopPair Set Module TauCeti Topology
open CartesianMonoidalCategory HomologicalComplex TensorProduct

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- Identify the tensor square of the integral coefficient module with itself. -/
def intMul : (intCoeff ⊗ intCoeff) ≅ intCoeff :=
  (tensorInt.trans ULift.moduleEquiv.symm).toModuleIso

section Absolute

variable (X Y : TopCat.{0}) {p q n : ℕ}

set_option maxHeartbeats 800000 in
/-- A product of two integral classes evaluating to one evaluates to one on
the ordered cross product with lifted integer coefficients. -/
theorem intCup_eval_intCross
    (a : X.singularCohomology intCoeff ℤ intCoeff p)
    (b : Y.singularCohomology intCoeff ℤ intCoeff q)
    (x : (intHomology p).obj X) (y : (intHomology q).obj Y)
    (hx : X.singularKronecker ℤ p a x = 1) (hy : Y.singularKronecker ℤ q b y = 1) :
    (X ⊗ Y).singularKronecker ℤ (p + q)
      ((X ⊗ Y).singularCup ℤ intMul.inv intMul.hom p q (p + q) rfl
        (TopCat.singularCohomologyMap (fst X Y) p a)
        (TopCat.singularCohomologyMap (snd X Y) q b)) (intCross x y) = 1 := by
  let d := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map intMul.inv).app
    (TopCat.toSSet.obj (X ⊗ Y))
  have hh := TauCeti.ChainComplex.cup_precomp (k := ℤ)
    ((X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (intCoeff ⊗ intCoeff)))
    intMul.hom d p q (p + q) rfl (TopCat.singularCohomologyMap (fst X Y) p a)
    (TopCat.singularCohomologyMap (snd X Y) q b)
  have hd : d ≫ (X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (intCoeff ⊗ intCoeff)) =
      (X ⊗ Y).alexanderWhitneyDiagonal intMul.inv := by
    simp [d, TauCeti.alexanderWhitneyDiagonal_def]
  rw [hd, ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
    ← TauCeti.singularCross_eq_singularCup] at hh
  let z := intCross x y
  have hz : homologyMap d (p + q) z =
      TopCat.singularHomologyCross X Y intCoeff intCoeff p q (p + q) rfl (x ⊗ₜ[ℤ] y) := by
    let e := (crossChange (p + q)).app (X ⊗ Y)
    exact e.toLinearEquiv.symm_apply_apply _
  rw [hh, TopCat.singularKronecker_def]
  refine (ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.kronecker_naturality d (p + q) _) z).trans ?_
  erw [ConcreteCategory.comp_apply, hz]
  have hxy := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_singularKronecker_singularCross intMul.hom X Y
      p q (p + q) rfl a b)
    (x ⊗ₜ[ℤ] y)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    hx, hy] at hxy
  rw [TopCat.singularKronecker_def] at hxy
  exact hxy.trans (by rfl)

/-- A product of two integral classes evaluating to one evaluates to one on
a cycle of the product, keeping the lifted integer coefficients used for degree. -/
theorem exists_intCup_eval_one (h : p + q = n)
    (a : X.singularCohomology intCoeff ℤ intCoeff p)
    (b : Y.singularCohomology intCoeff ℤ intCoeff q)
    (x : (intHomology p).obj X) (y : (intHomology q).obj Y)
    (hx : X.singularKronecker ℤ p a x = 1) (hy : Y.singularKronecker ℤ q b y = 1) :
    ∃ z : (intHomology n).obj (X ⊗ Y),
      (X ⊗ Y).singularKronecker ℤ n ((X ⊗ Y).singularCup ℤ intMul.inv intMul.hom p q n h
        (TopCat.singularCohomologyMap (fst X Y) p a)
        (TopCat.singularCohomologyMap (snd X Y) q b)) z = 1 := by
  subst n
  exact ⟨intCross x y, intCup_eval_intCross X Y a b x y hx hy⟩

end Absolute

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
  {p q n : ℕ}

/-- The pair relative to the complement of one point. -/
abbrev pointPair (x : X) := ofSubset ({x}ᶜ : Set (TopCat.of X))

/-- A local cohomology class at a point. -/
abbrev PointClass (x : X) (p : ℕ) := (pointPair x).singularCohomology intCoeff ℤ intCoeff p

omit [T1Space X] [T1Space Y] in
/-- Outside a point of the product, at least one coordinate differs. -/
theorem point_compl_subset (x : X) (y : Y) :
    ({(x, y)}ᶜ : Set (TopCat.of (X × Y))) ⊆
      (fst (TopCat.of X) (TopCat.of Y)) ⁻¹' {x}ᶜ ∪
      (snd (TopCat.of X) (TopCat.of Y)) ⁻¹' {y}ᶜ := by
  intro v hv
  by_cases h : v.1 = x
  · exact Or.inr (fun h' => hv (Prod.ext h h'))
  exact Or.inl h

/-- The local cross product, with integral coefficients on both sides. -/
def pointCup {x : X} {y : Y} (h : p + q = n) (a : PointClass x p) (b : PointClass y q) :
    PointClass (x, y) n :=
  TopCat.singularRelativeCupPullback ℤ intMul.inv intMul.hom (fst (TopCat.of X) (TopCat.of Y))
    (snd (TopCat.of X) (TopCat.of Y)) isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl (point_compl_subset x y) p q n h a b

set_option maxHeartbeats 900000 in
/-- When both local classes pair to one with the restrictions of two absolute
cycles, their local product pairs to one with the localized cross product. -/
theorem pointCup_eval_intCross {x : X} {y : Y}
    (a : PointClass x p) (b : PointClass y q)
    (u : (intHomology p).obj (TopCat.of X)) (v : (intHomology q).obj (TopCat.of Y))
    (ha : (pointPair x).singularKronecker ℤ p a
      ((pointPair x).singularHomologyπ intCoeff p u) = 1)
    (hb : (pointPair y).singularKronecker ℤ q b
      ((pointPair y).singularHomologyπ intCoeff q v) = 1) :
    (pointPair (x, y)).singularKronecker ℤ (p + q) (pointCup (p := p) (q := q) rfl a b)
      ((pointPair (x, y)).singularHomologyπ intCoeff (p + q)
        (intCross (X := TopCat.of X) (Y := TopCat.of Y) (n := p) (p := q) u v)) = 1 := by
  have hw := intCup_eval_intCross (TopCat.of X) (TopCat.of Y)
    ((pointPair x).singularCohomologyπ intCoeff ℤ intCoeff p a)
    ((pointPair y).singularCohomologyπ intCoeff ℤ intCoeff q b) u v
    ((ConcreteCategory.congr_hom
      (TopPair.singularKronecker_singularCohomologyπ (pointPair x) ℤ p a) u).trans ha)
    ((ConcreteCategory.congr_hom
      (TopPair.singularKronecker_singularCohomologyπ (pointPair y) ℤ q b) v).trans hb)
  refine (ConcreteCategory.congr_hom (TopPair.singularKronecker_singularCohomologyπ
    (pointPair (x, y)) ℤ (p + q) (pointCup (p := p) (q := q) rfl a b))
        (intCross (X := TopCat.of X) (Y := TopCat.of Y) (n := p) (p := q) u v)).symm.trans ?_
  erw [pointCup, TopCat.singularCohomologyπ_singularRelativeCupPullback]
  exact hw

/-- When both local classes pair to one with the restrictions of two absolute
cycles, their local product pairs to one with a local cycle. -/
theorem exists_pointCup_eval_one {x : X} {y : Y} (h : p + q = n)
    (a : PointClass x p) (b : PointClass y q)
    (u : (intHomology p).obj (TopCat.of X)) (v : (intHomology q).obj (TopCat.of Y))
    (ha : (pointPair x).singularKronecker ℤ p a
      ((pointPair x).singularHomologyπ intCoeff p u) = 1)
    (hb : (pointPair y).singularKronecker ℤ q b
      ((pointPair y).singularHomologyπ intCoeff q v) = 1) :
    ∃ z : ((pointPair (x, y)).singularHomology intCoeff n : ModuleCat ℤ),
      (pointPair (x, y)).singularKronecker ℤ n (pointCup h a b) z = 1 := by
  subst n
  exact ⟨_, pointCup_eval_intCross a b u v ha hb⟩

section Restriction

variable {A B : Type} [TopologicalSpace A] [T1Space A] [TopologicalSpace B] [T1Space B]

/-- The map of point pairs of an embedding. -/
def pointMap {f : C(A, X)} (hf : IsOpenEmbedding f) (x : A) :
    pointPair x ⟶ pointPair (f x) :=
  ofSubsetMap (TopCat.ofHom f) (fun _ h e => h (hf.injective e))

/-- The local product commutes with restriction to a product of open charts. -/
theorem pointCup_restrict {f : C(A, X)} {g : C(B, Y)} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (x : A) (y : B) (h : p + q = n)
    (a : PointClass (f x) p) (b : PointClass (g y) q) :
    TopPair.singularCohomologyMap
      (pointMap (f := f.prodMap g) (hf.prodMap hg) (x, y)) n (pointCup h a b) =
      pointCup h (TopPair.singularCohomologyMap (pointMap hf x) p a)
        (TopPair.singularCohomologyMap (pointMap hg y) q b) := by
  let π₁ := fst (TopCat.of A) (TopCat.of B)
  let π₂ := snd (TopCat.of A) (TopCat.of B)
  have hZ : ({(x, y)}ᶜ : Set (TopCat.of (A × B))) ⊆
      (π₁ ≫ TopCat.ofHom f) ⁻¹' {f x}ᶜ ∪ (π₂ ≫ TopCat.ofHom g) ⁻¹' {g y}ᶜ := by
    intro z hz
    exact (point_compl_subset x y hz).imp (fun hn he => hn (hf.injective he))
      (fun hn he => hn (hg.injective he))
  unfold pointCup pointMap
  erw [TopCat.singularCohomologyMap_singularRelativeCupPullback _ _ _ _ _ _ _ _ _ _ hZ,
    TopCat.singularRelativeCupPullback_singularCohomologyMap _ _ _ _ _ _ _
      isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl _ _ _ _ _ hZ]
  rfl

omit [T1Space A] in
/-- Restriction along an open embedding preserves evaluation on a suitable
local cycle, by excision. -/
theorem exists_eval_pointMap {f : C(A, X)} (hf : IsOpenEmbedding f) (x : A)
    (a : PointClass (f x) n)
    (z : ((pointPair (f x)).singularHomology intCoeff n : ModuleCat ℤ))
    (hz : (pointPair (f x)).singularKronecker ℤ n a z = 1) :
    ∃ w : ((pointPair x).singularHomology intCoeff n : ModuleCat ℤ),
      (pointPair x).singularKronecker ℤ n
        (TopPair.singularCohomologyMap (pointMap hf x) n a) w = 1 := by
  have hi : IsIso (TopPair.singularHomologyMap (pointMap hf x) intCoeff n) := by
    have h : f ⁻¹' {f x} = {x} := by rw [← image_singleton, hf.injective.preimage_image]
    have he := isIso_localHomologyMap intCoeff f hf h isClosed_singleton
      (singleton_subset_iff.mpr (mem_range_self x)) n
    rw [localHomologyMap_def] at he
    exact he
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularHomologyMap (pointMap hf x) intCoeff n)).2 z
  refine ⟨w, ?_⟩
  rw [TopPair.singularKronecker_naturality, ConcreteCategory.comp_apply, hw, hz]

end Restriction

variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A positive-dimensional vector space admits a sphere chart in which the local
class at the origin pairs to one with an absolute cycle of the sphere. -/
theorem exists_chart_eval_one (he : 0 < finrank ℝ E) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T1Space X) (f : C(E, X)), IsOpenEmbedding f ∧
      ∃ (a : PointClass (f 0) (finrank ℝ E)) (u : (intHomology (finrank ℝ E)).obj (TopCat.of X)),
        (pointPair (f 0)).singularKronecker ℤ (finrank ℝ E) a
          ((pointPair (f 0)).singularHomologyπ intCoeff (finrank ℝ E) u) = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let V := EuclideanSpace ℝ (Fin (m + 1 + 1))
  let S := Metric.sphere (0 : V) 1
  let : Fact (finrank ℝ V = m + 1 + 1) := ⟨by simp [V]⟩
  have : ConnectedSpace S := BoundaryDegree.connectedSpace_sphere (V := V) (m := m)
  let y : S := Classical.arbitrary S
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
    (F := EuclideanSpace ℝ (Fin (m + 1))) (by rw [hm, finrank_euclideanSpace_fin])
  have hj := (stereographic' (m + 1) y).symm.isOpenEmbedding (stereographic'_target y)
  let f : C(E, S) := ⟨_, (hj.comp e.toHomeomorph.isOpenEmbedding).continuous⟩
  have hf : IsOpenEmbedding f := hj.comp e.toHomeomorph.isOpenEmbedding
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E)
    (E := E) (d := finrank ℝ E) rfl
  let t := hf.localOrientationEquiv 0 _ (o 0)
  let ψ := (hf.toOpenPartialHomeomorph f).symm
  have hψ : f 0 ∈ ψ.source := (hf.toOpenPartialHomeomorph f).map_source (mem_univ _)
  have : ContractibleSpace (pointPair (f 0)).snd := contractibleSpace_sphere_compl_singleton (f 0)
  have hi : IsIso ((pointPair (f 0)).singularHomologyπ intCoeff (finrank ℝ E)) := by
    rw [hm]
    exact TopPair.isIso_singularHomologyπ_of_contractibleSpace _ _ m
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso
    ((pointPair (f 0)).singularHomologyπ intCoeff (finrank ℝ E))).2 t.val
  refine ⟨S, inferInstance, inferInstance, f, hf, t.cohomologyClass ψ hψ, u, ?_⟩
  rw [hu]
  exact t.kronecker_cohomologyClass ψ hψ

/-- The product of suitable local generators of the two factors evaluates
to one on a local cycle of the product at the origin. -/
theorem exists_pointCup_eval_one_zero (he : 0 < finrank ℝ E) (hf : 0 < finrank ℝ F)
    (h : finrank ℝ E + finrank ℝ F = n) :
    ∃ (a : PointClass (0 : E) (finrank ℝ E)) (b : PointClass (0 : F) (finrank ℝ F))
      (z : ((pointPair (0 : E × F)).singularHomology intCoeff n : ModuleCat ℤ)),
      (pointPair (0 : E × F)).singularKronecker ℤ n (pointCup h a b) z = 1 := by
  obtain ⟨X, _, _, f, h₁, a, u, ha⟩ := exists_chart_eval_one E he
  obtain ⟨Y, _, _, g, h₂, b, v, hb⟩ := exists_chart_eval_one F hf
  obtain ⟨z, hz⟩ := exists_pointCup_eval_one h a b u v ha hb
  obtain ⟨w, hw⟩ := exists_eval_pointMap (f := f.prodMap g) (h₁.prodMap h₂) (0, 0)
    (pointCup h a b) z hz
  rw [pointCup_restrict h₁ h₂] at hw
  exact ⟨_, _, w, hw⟩

end TopComb.EquivHopf

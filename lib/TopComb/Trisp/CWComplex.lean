module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
public import TopComb.CW.FacePoset
public import TopComb.Trisp.Separation

/-!
# The realization of a simplicial set as a CW complex

The geometric realization `|X|` of a simplicial set `X` is a CW complex with one `n`-cell for every
nondegenerate `n`-simplex of `X`. The characteristic map of the cell is the simplex
`StdSimplex ℝ (Fin (n + 1)) → |X|`, where the standard simplex is identified with a ball.

The closed cells of `|X|`, ordered by inclusion, are the nondegenerate simplices of `X`, ordered by
passing to faces (`TopComb.simplicesOrderIsoFacePoset`). If `X` is nonsingular, as the simplicial
set of a regular trisp or the nerve of an acyclic category, then the CW complex is regular: the
characteristic maps are injective on the closed balls.

## Main definitions and results

* `TopComb.instCWComplexRealization`: the CW structure of `|X|`;
* `TopComb.closedCell_realization`: the closed cells are the closed simplices;
* `TopComb.instIsRegularCWRealization`: it is regular if `X` is nonsingular;
* `TopComb.simplicesOrderIsoFacePoset`: the face poset of `|X|` is `X.N`;
* `TopComb.image_closedCells_realization`: the realization of a simplicial map sends closed cells
  onto closed cells.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology SSet Metric Set

open scoped Simplicial

namespace TopComb

open GluingData AbstractSimplicialComplex

/-! ### The standard simplex as a ball -/

/-- The closed unit ball of `Fin n → ℝ`, for the maximum norm, is homeomorphic to the standard
`n`-simplex. -/
def ballHomeomorphStdSimplex (n : ℕ) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (realizationTopHomeomorphPiClosedBall n).symm.trans realizationTopHomeomorphStdSimplex

theorem isInterior_ballHomeomorphStdSimplex_iff {n : ℕ} (v : closedBall (0 : Fin n → ℝ) 1) :
    IsInterior (ballHomeomorphStdSimplex n v) ↔ v.1 ∈ ball 0 1 := by
  obtain ⟨x, rfl⟩ := (realizationTopHomeomorphPiClosedBall n).surjective v
  have h1 := realizationTopHomeomorphPiClosedBall_norm_eq_one_iff n x
  have h2 : ‖(realizationTopHomeomorphPiClosedBall n x).1‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (realizationTopHomeomorphPiClosedBall n x).2
  have h3 : IsInterior (realizationTopHomeomorphStdSimplex x) ↔ x.1.support = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    refine forall_congr' fun i => ?_
    rw [realizationTopHomeomorphStdSimplex_apply, Finsupp.mem_support_iff]
    exact ⟨ne_of_gt, fun h => (Realization.nonneg _ x i).lt_of_ne h.symm⟩
  rw [ballHomeomorphStdSimplex, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, h3,
    mem_ball_zero_iff, lt_iff_le_and_ne, ← not_ne_iff, ← h1]
  exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩

open scoped Classical in
/-- The points of the standard simplex that belong to the points of the closed unit ball; outside of
the ball, the function is constant. -/
def ballToStdSimplex (n : ℕ) (v : Fin n → ℝ) : StdSimplex ℝ (Fin (n + 1)) :=
  if hv : v ∈ closedBall 0 1 then ballHomeomorphStdSimplex n ⟨v, hv⟩
  else ballHomeomorphStdSimplex n ⟨0, by simp⟩

theorem ballToStdSimplex_of_mem {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ closedBall 0 1) :
    ballToStdSimplex n v = ballHomeomorphStdSimplex n ⟨v, hv⟩ := dite_eq_left hv

theorem continuousOn_ballToStdSimplex (n : ℕ) :
    ContinuousOn (ballToStdSimplex n) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (ballHomeomorphStdSimplex n).continuous.congr fun v => (ballToStdSimplex_of_mem v.2).symm

theorem injOn_ballToStdSimplex (n : ℕ) : InjOn (ballToStdSimplex n) (closedBall 0 1) := by
  intro v hv w hw h
  rw [ballToStdSimplex_of_mem hv, ballToStdSimplex_of_mem hw] at h
  exact congrArg Subtype.val ((ballHomeomorphStdSimplex n).injective h)

theorem isInterior_ballToStdSimplex_iff {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ closedBall 0 1) :
    IsInterior (ballToStdSimplex n v) ↔ v ∈ ball 0 1 := by
  rw [ballToStdSimplex_of_mem hv, isInterior_ballHomeomorphStdSimplex_iff]

theorem exists_ballToStdSimplex_eq {n : ℕ} (t : StdSimplex ℝ (Fin (n + 1))) :
    ∃ v ∈ closedBall 0 1, ballToStdSimplex n v = t :=
  ⟨_, ((ballHomeomorphStdSimplex n).symm t).2, by
    rw [ballToStdSimplex_of_mem ((ballHomeomorphStdSimplex n).symm t).2, Subtype.coe_eta,
      Homeomorph.apply_symm_apply]⟩

/-! ### The characteristic maps -/

variable {X : SSet.{u}}

/-- The simplex `x`, as a map from the closed unit ball. -/
def ballToRealization {n : ℕ} (x : X _⦋n⦌) (v : Fin n → ℝ) : |X| :=
  SSet.toTopObjMk x (ballToStdSimplex n v)

theorem continuousOn_ballToRealization {n : ℕ} (x : X _⦋n⦌) :
    ContinuousOn (ballToRealization x) (closedBall 0 1) :=
  (SSet.continuous_toTopObjMk x).comp_continuousOn (continuousOn_ballToStdSimplex n)

theorem image_ballToRealization {n : ℕ} (x : X _⦋n⦌) :
    ballToRealization x '' closedBall 0 1 = range (SSet.toTopObjMk x) := by
  ext z
  constructor
  · rintro ⟨v, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_ballToStdSimplex_eq t
    exact ⟨v, hv, rfl⟩

theorem mem_ball_of_ballToRealization_eq {n : ℕ} {y : X.nonDegenerate n} {v w : Fin n → ℝ}
    (hv : v ∈ closedBall 0 1) (hw : w ∈ ball 0 1)
    (h : ballToRealization y.1 v = ballToRealization y.1 w) : v ∈ ball 0 1 := by
  rw [← isInterior_ballToStdSimplex_iff hv]
  obtain ⟨m, y', s, hs, h1, -, h2⟩ :=
    exists_nonDegenerate_isInterior y.1 (ballToStdSimplex n v)
  by_contra h3
  have h4 := toTopObjMk_injective_of_isInterior hs
    ((isInterior_ballToStdSimplex_iff (ball_subset_closedBall hw)).mpr hw) (h1.trans h)
  exact (h2 h3).ne (congrArg Sigma.fst h4)

theorem eq_of_ballToRealization_eq {m n : ℕ} {y : X.nonDegenerate m} {y' : X.nonDegenerate n}
    {v : Fin m → ℝ} {w : Fin n → ℝ} (hv : v ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (h : ballToRealization y.1 v = ballToRealization y'.1 w) :
    (⟨m, y, v⟩ : Σ n : ℕ, X.nonDegenerate n × (Fin n → ℝ)) = ⟨n, y', w⟩ := by
  have h1 := toTopObjMk_injective_of_isInterior
    ((isInterior_ballToStdSimplex_iff (ball_subset_closedBall hv)).mpr hv)
    ((isInterior_ballToStdSimplex_iff (ball_subset_closedBall hw)).mpr hw) h
  obtain rfl : m = n := congrArg Sigma.fst h1
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  obtain rfl : y = y' := congrArg Prod.fst h2
  rw [injOn_ballToStdSimplex m (ball_subset_closedBall hv) (ball_subset_closedBall hw)
    (congrArg Prod.snd h2)]

theorem injOn_ballToRealization {n : ℕ} (y : X.nonDegenerate n) :
    InjOn (ballToRealization y.1) (ball 0 1) := fun v hv w hw h => by
  have := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_ballToRealization_eq hv hw h)).2
  exact congrArg Prod.snd this

/-- The characteristic map of a nondegenerate simplex. -/
def simplexCharacteristicMap {n : ℕ} (y : X.nonDegenerate n) :
    PartialEquiv (Fin n → ℝ) |X| :=
  (injOn_ballToRealization y).bijOn_image.toPartialEquiv _ _ _

theorem simplexCharacteristicMap_apply {n : ℕ} (y : X.nonDegenerate n) (v : Fin n → ℝ) :
    simplexCharacteristicMap y v = ballToRealization y.1 v := rfl

theorem simplexCharacteristicMap_source {n : ℕ} (y : X.nonDegenerate n) :
    (simplexCharacteristicMap y).source = ball 0 1 := rfl

theorem simplexCharacteristicMap_target {n : ℕ} (y : X.nonDegenerate n) :
    (simplexCharacteristicMap y).target = ballToRealization y.1 '' ball 0 1 := rfl

theorem continuousOn_simplexCharacteristicMap_symm {n : ℕ} (y : X.nonDegenerate n) :
    ContinuousOn (simplexCharacteristicMap y).symm (simplexCharacteristicMap y).target := by
  refine continuousOn_iff_isClosed.mpr fun T hT =>
    ⟨ballToRealization y.1 '' (T ∩ closedBall 0 1), ?_, ?_⟩
  · exact (((isCompact_closedBall _ _).inter_left hT).image_of_continuousOn
      ((continuousOn_ballToRealization y.1).mono inter_subset_right)).isClosed
  · ext z
    refine and_congr_left fun hz => ?_
    obtain ⟨w, hw, rfl⟩ := hz
    have h1 : (simplexCharacteristicMap y).symm (ballToRealization y.1 w) = w :=
      (simplexCharacteristicMap y).left_inv hw
    rw [mem_preimage, h1]
    refine ⟨fun h => mem_image_of_mem _ ⟨h, ball_subset_closedBall hw⟩, ?_⟩
    rintro ⟨v, ⟨hvT, hv⟩, h⟩
    rwa [← injOn_ballToRealization y (mem_ball_of_ballToRealization_eq hv hw h) hw h]

/-! ### The CW structure -/

/-- **The realization of a simplicial set is a CW complex**, with one `n`-cell for every
nondegenerate `n`-simplex. -/
instance instCWComplexRealization (X : SSet.{u}) : CWComplex (univ : Set |X|) where
  cell n := X.nonDegenerate n
  map n y := simplexCharacteristicMap y
  source_eq _ y := simplexCharacteristicMap_source y
  continuousOn _ y := continuousOn_ballToRealization y.1
  continuousOn_symm _ y := continuousOn_simplexCharacteristicMap_symm y
  pairwiseDisjoint' := by
    rintro ⟨m, y⟩ - ⟨n, y'⟩ - h
    refine disjoint_left.mpr ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h'⟩
    refine h ?_
    have := eq_of_ballToRealization_eq hw hv h'
    cases this
    rfl
  mapsTo' n y := by
    classical
    refine ⟨fun m => (Set.finite_range fun f : ⦋m⦌ ⟶ ⦋n⦌ => X.map f.op y.1).preimage
      Subtype.val_injective.injOn |>.toFinset, fun v hv => ?_⟩
    obtain ⟨m, y', s, hs, h1, ⟨f, hf⟩, h2⟩ :=
      exists_nonDegenerate_isInterior y.1 (ballToStdSimplex n v)
    have hm : m < n := h2 fun h => by
      rw [isInterior_ballToStdSimplex_iff (sphere_subset_closedBall hv), mem_ball_zero_iff,
        mem_sphere_zero_iff_norm.mp hv] at h
      exact lt_irrefl _ h
    simp only [mem_iUnion]
    refine ⟨m, hm, y', by simpa using ⟨f, hf⟩, ?_⟩
    change simplexCharacteristicMap y v ∈ ballToRealization y'.1 '' closedBall 0 1
    rw [image_ballToRealization]
    exact ⟨s, h1⟩
  closed' A _ h := by
    refine realization_isClosed_iff.mpr fun n x => ?_
    obtain ⟨m, p, _, y, rfl⟩ := X.exists_nonDegenerate x
    have h1 : IsClosed (SSet.toTopObjMk y.1 ⁻¹' A) := by
      have h2 := (h m y).preimage (SSet.continuous_toTopObjMk y.1)
      have h3 : simplexCharacteristicMap y '' closedBall 0 1 = range (SSet.toTopObjMk y.1) :=
        image_ballToRealization y.1
      rwa [h3, preimage_inter, preimage_range, inter_univ] at h2
    have h4 : SSet.toTopObjMk (X.map p.op y.1) ⁻¹' A =
        (fun t : StdSimplex ℝ (Fin (n + 1)) => t.map p.toOrderHom) ⁻¹'
          (SSet.toTopObjMk y.1 ⁻¹' A) := by
      ext t
      exact iff_of_eq (congrArg (· ∈ A) (SSet.toTopObjMk_map p y.1 t))
    rw [h4]
    exact h1.preimage (StdSimplex.continuous_map ℝ p.toOrderHom)
  union' := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨n, y, t, -, rfl⟩ := exists_toTopObjMk_nonDegenerate z
    simp only [mem_iUnion]
    refine ⟨n, y, ?_⟩
    change _ ∈ ballToRealization y.1 '' closedBall 0 1
    rw [image_ballToRealization]
    exact mem_range_self t

theorem map_realization {n : ℕ} (y : X.nonDegenerate n) :
    ⇑(RelCWComplex.map (C := (univ : Set |X|)) n y) = ballToRealization y.1 := rfl

/-- The closed cell of a nondegenerate simplex is the closed simplex. -/
theorem closedCell_realization {n : ℕ} (y : X.nonDegenerate n) :
    RelCWComplex.closedCell (C := (univ : Set |X|)) n y = range (SSet.toTopObjMk y.1) :=
  image_ballToRealization y.1

/-- The open cell of a nondegenerate simplex consists of the interior points of the simplex. -/
theorem openCell_realization {n : ℕ} (y : X.nonDegenerate n) :
    RelCWComplex.openCell (C := (univ : Set |X|)) n y =
      SSet.toTopObjMk y.1 '' {t | IsInterior t} := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (isInterior_ballToStdSimplex_iff (ball_subset_closedBall hv)).mpr hv, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_ballToStdSimplex_eq t
    exact ⟨v, (isInterior_ballToStdSimplex_iff hv).mp ht, rfl⟩

/-- The realization is a finite complex if and only if there are only finitely many nondegenerate
simplices. -/
theorem finite_realization_iff :
    RelCWComplex.Finite (univ : Set |X|) ↔ _root_.Finite (Σ n, X.nonDegenerate n) :=
  RelCWComplex.finite_iff_finite_cells

/-! ### Regular trisps -/

theorem map_mem_nonDegenerate_of_mono [X.Nonsingular] {m n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ X.nonDegenerate n) (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] :
    X.map f.op x ∈ X.nonDegenerate m := by
  have := Nonsingular.mono' x hx
  have h : X.map f.op x = (yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm f) := rfl
  rwa [h, nonDegenerate_iff_of_mono, stdSimplex.mem_nonDegenerate_iff_mono,
    Equiv.apply_symm_apply]

/-- The nondegenerate simplices of a nonsingular simplicial set are embedded in the realization. -/
theorem toTopObjMk_injective [X.Nonsingular] {n : ℕ} {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n) :
    Function.Injective (SSet.toTopObjMk x) := by
  intro s t h
  obtain ⟨k, f, _, u, hu, rfl⟩ := exists_isInterior_map s
  obtain ⟨l, g, _, w, hw, rfl⟩ := exists_isInterior_map t
  have h1 := toTopObjMk_injective_of_isInterior
    (y := ⟨_, map_mem_nonDegenerate_of_mono hx f⟩)
    (y' := ⟨_, map_mem_nonDegenerate_of_mono hx g⟩) hu hw
    ((SSet.toTopObjMk_map f x u).trans (h.trans (SSet.toTopObjMk_map g x w).symm))
  obtain rfl : k = l := congrArg Sigma.fst h1
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  rw [Nonsingular.injective_map x hx (congrArg (fun p => p.1.1) h2),
    show u = w from congrArg Prod.snd h2]

/-- **The realization of a nonsingular simplicial set is a regular CW complex.** -/
instance instIsRegularCWRealization [X.Nonsingular] : CW.IsRegularCW (univ : Set |X|) where
  injOn n y := (toTopObjMk_injective y.2).comp_injOn (injOn_ballToStdSimplex n)

/-! ### The face poset -/

/-- A closed simplex is contained in another one if and only if it is a face. -/
theorem range_toTopObjMk_subset_iff {x y : X.N} :
    range (SSet.toTopObjMk x.simplex : _ → |X|) ⊆ range (SSet.toTopObjMk y.simplex) ↔ x ≤ y := by
  rw [N.le_iff_exists_mono]
  constructor
  · intro h
    let x' : X.nonDegenerate x.dim := ⟨x.simplex, x.nonDegenerate⟩
    obtain ⟨v, hv⟩ : (RelCWComplex.openCell (C := (univ : Set |X|)) x.dim x').Nonempty :=
      RelCWComplex.openCell_nonempty _ _
    rw [openCell_realization] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    obtain ⟨s, hs⟩ := h (mem_range_self t)
    obtain ⟨m, z, u, hu, h1, ⟨f, hf⟩, -⟩ := exists_nonDegenerate_isInterior y.simplex s
    have h2 := toTopObjMk_injective_of_isInterior (y := ⟨x.simplex, x.nonDegenerate⟩) ht hu
      (hs.symm.trans h1.symm)
    obtain rfl : x.dim = m := congrArg Sigma.fst h2
    have h3 : (⟨x.simplex, x.nonDegenerate⟩ : X.nonDegenerate _) = z :=
      congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
    have h4 : X.map f.op y.simplex = x.simplex := hf.trans (congrArg Subtype.val h3).symm
    exact ⟨f, X.mono_of_nonDegenerate ⟨_, x.nonDegenerate⟩ f _ h4, h4⟩
  · rintro ⟨f, -, hf⟩ _ ⟨t, rfl⟩
    rw [← hf]
    exact ⟨_, (SSet.toTopObjMk_map f y.simplex t).symm⟩

variable (X) in
/-- **The face poset of the realization** of a simplicial set is the poset of the nondegenerate
simplices, ordered by passing to faces. -/
def simplicesOrderIsoFacePoset : X.N ≃o CW.FacePoset |X| :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x : X.N => (⟨range (SSet.toTopObjMk x.simplex), x.dim, ⟨x.simplex, x.nonDegenerate⟩,
      closedCell_realization _⟩ : CW.FacePoset |X|)) fun _ _ => range_toTopObjMk_subset_iff) (by
    rintro ⟨_, n, y, rfl⟩
    exact ⟨N.mk y.1 y.2, Subtype.ext (closedCell_realization y).symm⟩)

theorem simplicesOrderIsoFacePoset_apply (x : X.N) :
    (simplicesOrderIsoFacePoset X x).1 = range (SSet.toTopObjMk x.simplex) := rfl

/-- The image of every simplex, also of a degenerate one, is a closed cell. -/
theorem range_toTopObjMk_mem_closedCells {n : ℕ} (x : X _⦋n⦌) :
    range (SSet.toTopObjMk x) ∈ CW.closedCells |X| := by
  obtain ⟨m, p, _, y, rfl⟩ := X.exists_nonDegenerate x
  refine ⟨m, y, (closedCell_realization y).trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨⟨i⟩⟩ := isSplitEpi_of_epi p
    refine ⟨t.map i.section_.toOrderHom, ?_⟩
    refine (SSet.toTopObjMk_map p y.1 _).trans (congrArg _ ?_)
    have h : (p.toOrderHom ∘ i.section_.toOrderHom : Fin (m + 1) → Fin (m + 1)) = id :=
      congrArg (fun f : ⦋m⦌ ⟶ ⦋m⦌ => ⇑f.toOrderHom) i.id
    exact (StdSimplex.map_map _ _ _).trans
      ((congrArg (StdSimplex.map · t) h).trans (StdSimplex.map_id t))
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, (SSet.toTopObjMk_map p y.1 t).symm⟩

/-- The realization of a simplicial map sends closed cells onto closed cells. -/
theorem image_closedCells_realization {Y : SSet.{u}} (f : X ⟶ Y) :
    ∀ S ∈ CW.closedCells |X|, SSet.toTop.map f '' S ∈ CW.closedCells |Y| := by
  rintro _ ⟨n, y, rfl⟩
  rw [closedCell_realization, ← range_comp]
  have h : SSet.toTop.map f ∘ SSet.toTopObjMk y.1 = SSet.toTopObjMk (f.app _ y.1) :=
    funext fun t => SSet.toTop_map_toTopObjMk f y.1 t
  rw [h]
  exact range_toTopObjMk_mem_closedCells _

end TopComb

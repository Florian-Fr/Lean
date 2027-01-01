module

public import TopComb.BoxCriterion.SphericalCones
public import TopComb.HomologicalConnectivity.CechCohomology
public import TopComb.Index.JoinAction
public import TopComb.Trisp.QuotientComplexExamples
public import TopComb.TverbergCounts.TestMap

/-!
# The incidence space of a subcomplex of the deleted join

Let `a : Δ_n → ℝ^d` be an affine map and `L` a complex on the vertices of the join of the copies of
`Δ_n` indexed by `Λ`. For a unit vector `y` of the test space let `U_{a,y}` be the set of the
vertices at which the scalar product of `y` with the test map is not positive. The incidence space
of `L` consists of the pairs `(y, x)` of a unit vector `y` and a point `x ∈ |L|` with support in
`U_{a,y}` (Section 2.4 of arXiv:2610.32086).

* `TopComb.TverbergCounts.nonposVertices`: the set `U_{a,y}`; it meets every column `Q_j`
  (`exists_mem_nonposVertices`, Lemma 2.4);
* `TopComb.TverbergCounts.isBox_nonposVertices`: if `y` is fixed by a group `G` that acts on the
  labels, `U_{a,y}` is a `G`-box (Lemma 3.2);
* `TopComb.TverbergCounts.IncidenceSpace`: the incidence space, a compact Hausdorff space (Lemma
  2.7), with its action of `G` (`incidenceAction`);
* `TopComb.TverbergCounts.isIso_pointCohomologyMap_fibre_fst`: the fibre of the first projection
  over `y` is the polyhedron of the induced subcomplex `L[U_{a,y}]`;
* `TopComb.TverbergCounts.isIso_pointCohomologyMap_incidenceSpace`: if `L` contains no Tverberg face
  of `a`, the incidence space has the cohomology of `|L|`, by the theorem of Vietoris and Begle for
  the second projection (Proposition 2.9).
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory TopologicalSpace AbstractSimplicialComplex
open TopComb.BoxCriterion TopComb.Cech TopComb.Nerve

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb.TverbergCounts

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n d : ℕ}
  {G : Type} [Group G] [MulAction G Λ]

/-! ### The sets of vertices with nonpositive scalar products -/

/-- The set `U_{a,y}` of the vertices of the join at which the scalar product of `y` with the test
map of `a` is not positive. -/
def nonposVertices (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (y : TestSpace Λ d) : Set (Vertex n Λ) :=
  {v | inner ℝ y (testVertex a v) ≤ 0}

omit [DecidableEq Λ] in
theorem nonempty_labels_of_unit {y : TestSpace Λ d} (hy : ‖y‖ = 1) : Nonempty Λ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : y = 0 := Subtype.ext (PiLp.ext fun c => isEmptyElim c)
  rw [this, norm_zero] at hy
  exact zero_ne_one hy

/-- The set `U_{a,y}` meets every column `Q_j`, Lemma 2.4 of arXiv:2610.32086. -/
theorem exists_mem_nonposVertices [Nonempty Λ] (a : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (y : TestSpace Λ d) (j : Fin (n + 1)) : ∃ c, (⟨j, c⟩ : Vertex n Λ) ∈ nonposVertices a y := by
  by_contra! h
  have h1 := sum_inner_testVertex a y j
  exact (sum_pos (fun c _ => not_le.1 (h c)) univ_nonempty).ne' h1

/-- The action on the labels is compatible with the scalar products with the values of the test map
at the vertices, so `U_{a, g y} = g U_{a,y}`. -/
theorem inner_testRep_testVertex (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (g : G) (y : TestSpace Λ d)
    (v : Vertex n Λ) :
    inner ℝ (testRep Λ d G g y) (testVertex a (g • v)) = inner ℝ y (testVertex a v) := by
  rw [inner_testVertex, inner_testVertex, testRep_apply]
  change inner ℝ (y.1 (g⁻¹ • g • v.2)) (lift a v.1) = _
  rw [inv_smul_smul]

/-- If `y` is fixed by `G`, the set `U_{a,y}` is a `G`-box, Lemma 3.2 of arXiv:2610.32086. -/
theorem isBox_nonposVertices [Nonempty Λ] (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) {y : TestSpace Λ d}
    (hy : ∀ g : G, testRep Λ d G g y = y) : IsBox G (nonposVertices a y) := by
  refine fun j => ⟨exists_mem_nonposVertices a y j, fun g c hc => ?_⟩
  change inner ℝ y (testVertex a (g • (⟨j, c⟩ : Vertex n Λ))) ≤ 0
  rw [← hy g, inner_testRep_testVertex]
  exact hc

/-! ### The incidence space -/

variable (G) in
/-- The unit sphere of the test space, with the action of `G`. -/
abbrev TestSphere (Λ : Type) [Fintype Λ] [MulAction G Λ] (d : ℕ) : Type :=
  RepSphere (T := TestSpace Λ d) (testRep Λ d G)

/-- The points of the simplex on the vertices of the join. -/
abbrev JoinPoint (n : ℕ) (Λ : Type) : Type :=
  (⊤ : AbstractSimplicialComplex (Vertex n Λ)).Realization

variable (G) in
/-- The **incidence space** of the complex `L` with respect to `a`: the pairs of a unit vector `y`
and a point of `|L|` whose support is contained in `U_{a,y}` (Definition 2.6 of arXiv:2610.32086).
-/
abbrev IncidenceSpace (a : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (L : PreAbstractSimplicialComplex (Vertex n Λ)) : Type :=
  {q : TestSphere G Λ d × JoinPoint n Λ // q.2.1.support ∈ L ∧
    ∀ v ∈ q.2.1.support, v ∈ nonposVertices a (RepSphere.val (testRep Λ d G) q.1)}

variable {a : (Fin (n + 1) → ℝ) → Fin d → ℝ} {L : PreAbstractSimplicialComplex (Vertex n Λ)}

theorem isClosed_mem_nonposVertices (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (v : Vertex n Λ) :
    IsClosed {y : TestSpace Λ d | v ∈ nonposVertices a y} := by
  have h : Continuous fun y : TestSpace Λ d => inner ℝ y (testVertex a v) :=
    continuous_id.inner continuous_const
  exact isClosed_le h continuous_const

omit [Fintype Λ] [DecidableEq Λ] in
theorem continuous_coord (v : Vertex n Λ) : Continuous fun x : JoinPoint n Λ => x.1 v :=
  (continuous_apply v).comp (AbstractSimplicialComplex.continuous_realization_coe _)

instance : CompactSpace (IncidenceSpace G a L) := by
  have : CompactSpace (JoinPoint n Λ) :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ (Set.toFinite _)
  have h1 : IsClosed {q : TestSphere G Λ d × JoinPoint n Λ | q.2.1.support ∈ L} :=
    (isClosed_poly_top L).preimage continuous_snd
  have h2 : IsClosed {q : TestSphere G Λ d × JoinPoint n Λ |
      ∀ v ∈ q.2.1.support, v ∈ nonposVertices a (RepSphere.val (testRep Λ d G) q.1)} := by
    have : {q : TestSphere G Λ d × JoinPoint n Λ |
        ∀ v ∈ q.2.1.support, v ∈ nonposVertices a (RepSphere.val (testRep Λ d G) q.1)} =
        ⋂ v, ({q | q.2.1 v = 0} ∪
          {q | v ∈ nonposVertices a (RepSphere.val (testRep Λ d G) q.1)}) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Finsupp.mem_support_iff,
        or_iff_not_imp_left]
    rw [this]
    refine isClosed_iInter fun v => (isClosed_eq ((continuous_coord v).comp continuous_snd)
      continuous_const).union ?_
    exact (isClosed_mem_nonposVertices a v).preimage
      ((RepSphere.continuous_val (θ := testRep Λ d G)).comp continuous_fst)
  exact isCompact_iff_compactSpace.1 (h1.inter h2).isCompact

omit [Fintype Λ] [DecidableEq Λ] in
/-- The support of a translate of a point. -/
theorem support_smul (g : G) (x : JoinPoint n Λ) :
    (g • x).1.support = x.1.support.map ⟨(g • ·), MulAction.injective g⟩ := by
  ext v
  rw [Finsupp.mem_support_iff, SimplicialJoin.realization_smul_apply, Finset.mem_map]
  constructor
  · intro h
    exact ⟨g⁻¹ • v, Finsupp.mem_support_iff.2 h, smul_inv_smul g v⟩
  · rintro ⟨w, hw, rfl⟩
    change x.1 (g⁻¹ • g • w) ≠ 0
    rw [inv_smul_smul]
    exact Finsupp.mem_support_iff.1 hw

theorem smul_mem_incidenceSpace
    (hL : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L) (g : G)
    {q : TestSphere G Λ d × JoinPoint n Λ} (hq : q.2.1.support ∈ L ∧
      ∀ v ∈ q.2.1.support, v ∈ nonposVertices a (RepSphere.val (testRep Λ d G) q.1)) :
    (g • q.2).1.support ∈ L ∧
      ∀ v ∈ (g • q.2).1.support,
        v ∈ nonposVertices a (RepSphere.val (testRep Λ d G) (g • q.1)) := by
  rw [support_smul]
  refine ⟨hL g _ hq.1, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  change inner ℝ (testRep Λ d G g (RepSphere.val (testRep Λ d G) q.1)) (testVertex a (g • w)) ≤ 0
  rw [inner_testRep_testVertex]
  exact hq.2 w hw

/-- The diagonal action of `G` on the incidence space of a `G`-invariant complex. -/
@[instance_reducible]
def incidenceAction (hL : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L) :
    MulAction G (IncidenceSpace G a L) where
  smul g q := ⟨(g • q.1.1, g • q.1.2), smul_mem_incidenceSpace hL g q.2⟩
  one_smul q := Subtype.ext (Prod.ext (one_smul G q.1.1) (one_smul G q.1.2))
  mul_smul g h q := Subtype.ext (Prod.ext (mul_smul g h q.1.1) (mul_smul g h q.1.2))

theorem continuousConstSMul_incidenceSpace
    (hL : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L) :
    let _ := incidenceAction (a := a) hL
    ContinuousConstSMul G (IncidenceSpace G a L) := by
  have := (⊤ : AbstractSimplicialComplex (Vertex n Λ)).continuousConstSMul_realization G
  intro _
  exact ⟨fun g => Continuous.subtype_mk (((continuous_const_smul g).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk ((continuous_const_smul g).comp
      (continuous_snd.comp continuous_subtype_val))) _⟩

variable (G a L) in
/-- The first projection of the incidence space. -/
def incidenceFst : C(IncidenceSpace G a L, TestSphere G Λ d) :=
  ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

variable (G a L) in
/-- The second projection of the incidence space. -/
def incidenceSnd : C(IncidenceSpace G a L, Poly L) :=
  ⟨fun q => ⟨q.1.2, q.2.1⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

/-! ### The fibres of the projections -/

/-- The fibre of the first projection over `y` is the polyhedron of `L[U_{a,y}]`. -/
def fibreFstHomeomorph (y : TestSphere G Λ d) :
    Poly (fullSub L (nonposVertices a (RepSphere.val (testRep Λ d G) y))) ≃ₜ
      ↥(incidenceFst G a L ⁻¹' {y}) where
  toFun x := ⟨⟨(y, x.1), x.2.1, x.2.2⟩, rfl⟩
  invFun q := ⟨q.1.1.2, q.1.2.1, by
    have h : q.1.1.1 = y := q.2
    have h1 := q.1.2.2
    rw [h] at h1
    exact h1⟩
  left_inv _ := rfl
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext (show q.1.1.1 = y from q.2).symm rfl))
  continuous_toFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_snd.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- If the reduced homology groups of the induced subcomplex `L[U_{a,y}]` vanish in the degrees
below `N`, then the fibre of the first projection over `y` has the cohomology of a point in the
degrees below `N`. -/
theorem isIso_pointCohomologyMap_fibre_fst {k : Type} [Field k] (y : TestSphere G Λ d) {N : ℕ}
    (h : IsAcyclicBelow k (fullSub L (nonposVertices a (RepSphere.val (testRep Λ d G) y))) (N + 1))
    {i : ℕ} (hi : i < N) : IsIso (pointCohomologyMap ↥(incidenceFst G a L ⁻¹' {y})
      (Smith.fieldCoeff.{0, 0} k) i) :=
  isIso_pointCohomologyMap_of_homeomorph h (fibreFstHomeomorph y) hi

theorem mem_cone_of_incidenceSnd_eq {x : Poly L} {q : IncidenceSpace G a L}
    (h : incidenceSnd G a L q = x) : ∀ v ∈ x.1.1.support,
      inner ℝ (RepSphere.val (testRep Λ d G) q.1.1) (testVertex a v) ≤ 0 := by
  subst h
  exact q.2.2

/-- The fibre of the second projection over `x`: the unit vectors whose scalar products with the
values of the test map at the vertices of the support of `x` are not positive. -/
def fibreSndHomeomorph (x : Poly L) :
    ↥{y : TestSphere G Λ d | RepSphere.val (testRep Λ d G) y ∈
      {y : TestSpace Λ d | ∀ v ∈ x.1.1.support, inner ℝ y (testVertex a v) ≤ 0}} ≃ₜ
      ↥(incidenceSnd G a L ⁻¹' {x}) where
  toFun y := ⟨⟨(y.1, x.1), x.2, y.2⟩, rfl⟩
  invFun q := ⟨q.1.1.1, mem_cone_of_incidenceSnd_eq q.2⟩
  left_inv _ := rfl
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val (show incidenceSnd G a L q.1 = x from q.2)).symm))
  continuous_toFun := ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

omit [Fintype Λ] [DecidableEq Λ] in
theorem nonempty_labels (x : Poly L) : Nonempty Λ := by
  obtain ⟨v, -⟩ := (L.isRelLowerSet_faces x.2).1
  exact ⟨v.2⟩

/-- The fibres of the second projection have the cohomology of a point if `L` contains no Tverberg
face of the affine map `a`. -/
theorem isIso_pointCohomologyMap_fibre_snd (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hL : ∀ σ ∈ L, ¬ IsTverbergFace a σ) {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (x : Poly L) (i : ℕ) :
    IsIso (pointCohomologyMap ↥(incidenceSnd G a L ⁻¹' {x}) M i) := by
  have := nonempty_labels x
  obtain ⟨y, hy⟩ := exists_forall_inner_neg a (hL _ x.2)
  refine Cech.isIso_pointCohomologyMap_of_homeo M (fibreSndHomeomorph x) ?_
  refine isIso_pointCohomologyMap_unit_vectors (testRep Λ d G) M ?_ (fun z hz w hw v hv => ?_)
    (fun c hc z hz v hv => ?_) (v := y) (fun v hv => (hy v hv).le) (fun h => ?_) i
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · rw [inner_add_left]
    exact add_nonpos (hz v hv) (hw v hv)
  · rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hz v hv)
  · obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces x.2).1
    have h1 := h v hv
    rw [inner_neg_left] at h1
    linarith [hy v hv]

/-- **The incidence space of a complex without Tverberg faces.** Let `a` be affine and let `L`
contain no Tverberg face of `a`. If the reduced homology groups of `L` with coefficients in the
field `k` vanish in the degrees below `N`, then the incidence space has the cohomology of a point in
the degrees below `N` (Proposition 2.9 of arXiv:2610.32086). -/
theorem isIso_pointCohomologyMap_incidenceSpace (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hL : ∀ σ ∈ L, ¬ IsTverbergFace a σ) {k : Type} [Field k] {N : ℕ}
    (h : IsAcyclicBelow k L (N + 1)) {i : ℕ} (hi : i < N) :
    IsIso (pointCohomologyMap (IncidenceSpace G a L) (Smith.fieldCoeff.{0, 0} k) i) := by
  have : CompactSpace (JoinPoint n Λ) :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ (Set.toFinite _)
  have : CompactSpace (Poly L) := isCompact_iff_compactSpace.1 (isClosed_poly_top L).isCompact
  have h1 := isIso_pointCohomologyMap_poly h hi
  have h2 := (vietorisBegle_of_acyclic (M := Smith.fieldCoeff.{0, 0} k) (N := i + 1)
    (incidenceSnd G a L).continuous (incidenceSnd G a L).continuous.isClosedMap isClosed_empty
    fun x j _ => isIso_pointCohomologyMap_fibre_snd a hL _ x j).1 i (Nat.lt_succ_self i)
  rw [ConcreteCategory.isIso_iff_bijective] at h1 ⊢
  exact bijective_cohomologyMap_of_comp _ i (incidenceSnd G a L).continuous continuous_const
    continuous_const (fun _ => rfl) (Set.empty_subset _) (Set.empty_subset _) (Set.empty_subset _)
    h2 h1

end TopComb.TverbergCounts

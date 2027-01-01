module

public import TopComb.BoxCriterion.ClosedStrata
public import TopComb.Nerve.Generalized
public import TopComb.TverbergCounts.BoxCriterion

/-!
# The refined `G`-box criterion

Let `G` be an elementary abelian `p`-group that acts on a finite set `Λ` of `r` labels, let
`a : Δ_n → ℝ^d` be an affine map, `d ≥ 1`, `N = (d + 1)(r - 1)`, and let `L` be a `G`-invariant
complex on the vertices of the join that is homologically `(N - 1)`-connected over `𝔽_p`. The
`G`-box criterion asks that `L[U]` is homologically `(N - 2)`-connected for every `G`-box `U`. Here
this is asked only for the `G`-boxes `U` whose stratum, the set of the points `y` of the fixed
sphere with `U_{a,y} = U`, is nonempty and closed. For the other `G`-boxes different from the set of
all vertices, one degree less suffices.

* `TopComb.TverbergGraphs.stratum`: the stratum `N_G(U)` of a set of vertices;
* `TopComb.TverbergGraphs.exists_isTverbergFace_of_closed_strata`: the criterion for an action on a
  set of labels;
* `TopComb.TverbergGraphs.exists_disjoint_faces_of_closed_strata`: **Theorem 2.3 of
  arXiv:2611.41670**.

The topological part is `TopComb.BoxCriterion.false_of_closed_strata`.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory TopologicalSpace AbstractSimplicialComplex Module
open TopComb.BoxCriterion TopComb.Cech TopComb.Nerve TopComb.TverbergCounts

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb.TverbergGraphs

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n d : ℕ} {G : Type} [Group G] [MulAction G Λ]

variable (G) in
/-- The **stratum** `N_G(U)` of a set `U` of vertices of the join: the unit vectors `y` of the test
space that are fixed by `G` and satisfy `U_{a,y} = U`. -/
def stratum (a : (Fin (n + 1) → ℝ) → Fin d → ℝ) (U : Set (Vertex n Λ)) : Set (TestSpace Λ d) :=
  {y | ‖y‖ = 1 ∧ (∀ g : G, testRep Λ d G g y = y) ∧ nonposVertices a y = U}

variable [Finite G] {p : ℕ} [Fact p.Prime] {L : PreAbstractSimplicialComplex (Vertex n Λ)}
  {a : (Fin (n + 1) → ℝ) → Fin d → ℝ}

omit [Fintype Λ] [DecidableEq Λ] in
/-- The simplex on the vertices of the join is contractible. -/
theorem contractibleSpace_joinPoint [Nonempty Λ] : ContractibleSpace (JoinPoint n Λ) := by
  have h := contractibleSpace_poly_simplexOn (V := Vertex n Λ) (S := Set.univ)
    ⟨⟨0, Classical.arbitrary Λ⟩, trivial⟩
  let e : Poly (simplexOn (Set.univ : Set (Vertex n Λ))) ≃ₜ JoinPoint n Λ :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, ((⊤ : AbstractSimplicialComplex
        (Vertex n Λ)).isRelLowerSet_faces (support_mem _ x)).1, Set.subset_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact e.symm.contractibleSpace

variable (G a) in
/-- The second projection of the incidence space, to the simplex on the vertices of the join. -/
def incidenceJoin : C(IncidenceSpace G a L, JoinPoint n Λ) :=
  ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩

omit [Finite G] in
/-- If a set of vertices of the form `U_{a,y}` is not the set of all vertices, the scalar products
with `y` do not all vanish on it. -/
theorem exists_inner_neg {y : TestSpace Λ d} (h : nonposVertices (n := n) a y ≠ Set.univ) :
    ∃ v, inner ℝ y (testVertex (n := n) a v) < 0 := by
  by_contra! h0
  obtain ⟨⟨j, c⟩, hv⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  refine (sum_pos' (fun c _ => h0 ⟨j, c⟩) ⟨c, mem_univ _, not_le.1 hv⟩).ne'
    (sum_inner_testVertex a y j)

omit [Finite G] in
/-- The fibre of the first projection of the incidence space, as a set of points of the join. -/
theorem mem_fibreIn_incidence {y : TestSphere G Λ d} {x : JoinPoint n Λ} :
    x ∈ fibreIn (incidenceFst G a L) (incidenceJoin G a) y ↔ x.1.support ∈ L ∧
      ∀ v ∈ x.1.support, v ∈ nonposVertices a (RepSphere.val (testRep Λ d G) y) := by
  constructor
  · rintro ⟨q, rfl, rfl⟩
    exact q.2
  · intro h
    exact ⟨⟨(y, x), h⟩, rfl, rfl⟩

/-- The topological part of the refined criterion for the unit sphere of the test space of dimension
`N = (d + 1)(|Λ| - 1) ≥ 3`. -/
theorem false_of_incidenceSpace [Nonempty Λ] {N : ℕ} (hN : 3 ≤ N)
    (hNd : (d + 1) * (Fintype.card Λ - 1) = N)
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hinv : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L)
    (hT : ∀ i < N, IsIso (pointCohomologyMap (IncidenceSpace G a L)
      (Smith.fieldCoeff.{0, 0} (ZMod p)) i))
    (hfib : ∀ z : TestSphere G Λ d, (∀ g : G, g • z = z) → ∀ i < N - 2,
      IsIso (pointCohomologyMap ↥(incidenceFst G a L ⁻¹' {z})
        (Smith.fieldCoeff.{0, 0} (ZMod p)) i))
    (hclosed : ∀ y : TestSphere G Λ d, (∀ g : G, g • y = y) →
      ((∀ v : Vertex n Λ, 0 ≤ inner ℝ (RepSphere.val (testRep Λ d G) y) (testVertex a v)) ∨
        IsClosed (stratum G a (nonposVertices (n := n) a (RepSphere.val (testRep Λ d G) y)))) →
      IsIso (pointCohomologyMap ↥(incidenceFst G a L ⁻¹' {y})
        (Smith.fieldCoeff.{0, 0} (ZMod p)) (N - 2))) : False := by
  have hf : finrank ℝ (TestSpace Λ d) = N := (finrank_testSpace Λ d).trans hNd
  subst hf
  let _ := incidenceAction (a := a) hinv
  have := continuousConstSMul_incidenceSpace (a := a) hinv
  have := (⊤ : AbstractSimplicialComplex (Vertex n Λ)).continuousConstSMul_realization G
  have : CompactSpace (JoinPoint n Λ) :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ (Set.toFinite _)
  have := contractibleSpace_joinPoint (n := n) (Λ := Λ)
  have h := @false_of_closed_strata G _ (TestSpace Λ d) _ _ (testRep Λ d G) (IncidenceSpace G a L)
    _ _ (JoinPoint n Λ) _ _ _ _ _ _ _ _ _ _ _ p _ (Vertex n Λ) _
  refine h hcomm hexp hN hT (incidenceFst G a L) (fun _ _ => rfl) (incidenceJoin G a)
    (fun _ _ => rfl) (fun t t' h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂)) (testVertex a) ?_ hfib hclosed
  intro y y' hyy x hx
  rw [mem_fibreIn_incidence] at hx ⊢
  exact ⟨hx.1, fun v hv => hyy (hx.2 v hv)⟩

/-- **The refined `G`-box criterion** for a finite elementary abelian `p`-group `G` that acts on a
set `Λ` of at least two labels and an affine map `a : Δ_n → ℝ^d`, `d ≥ 1`. Let `N = (d + 1)(|Λ| -
1)`, and let `L` be a `G`-invariant complex on the vertices of the join that is homologically `(N -
1)`-connected over `𝔽_p`. Suppose that `L[U]` is homologically connected and homologically
`(N - 3)`-connected for every `G`-box `U` different from the set of all vertices, and homologically
`(N - 2)`-connected for every `G`-box `U` whose stratum is nonempty and closed. Then `L` contains a
Tverberg face of `a` (Theorem 2.3 of arXiv:2611.41670). -/
theorem exists_isTverbergFace_of_closed_strata (hd : 1 ≤ d) (hΛ : 2 ≤ Fintype.card Λ)
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hinv : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L)
    (hL : IsAcyclicBelow (ZMod p) L ((d + 1) * (Fintype.card Λ - 1) + 1))
    (hbox : ∀ U : Set (Vertex n Λ), IsBox G U → U ≠ Set.univ →
      IsAcyclicBelow (ZMod p) (fullSub L U) (max 2 ((d + 1) * (Fintype.card Λ - 1) - 1)))
    (hclosed : ∀ U : Set (Vertex n Λ), IsBox G U → (stratum G a U).Nonempty →
      IsClosed (stratum G a U) →
        IsAcyclicBelow (ZMod p) (fullSub L U) ((d + 1) * (Fintype.card Λ - 1))) :
    ∃ σ ∈ L, IsTverbergFace a σ := by
  have : Nonempty Λ := Fintype.card_pos_iff.1 (by omega)
  have hN : 2 ≤ (d + 1) * (Fintype.card Λ - 1) :=
    Nat.mul_le_mul (by omega : 2 ≤ d + 1) (by omega : 1 ≤ Fintype.card Λ - 1)
  have huniv : fullSub L Set.univ = L := by
    ext σ
    exact ⟨fun h => h.1, fun h => ⟨h, Set.subset_univ _⟩⟩
  obtain hN2 | hN3 := hN.eq_or_lt
  · refine exists_isTverbergFace_of_boxes hd hΛ hcomm hexp a hinv hL fun U hU => ?_
    by_cases hU' : U = Set.univ
    · rw [hU', huniv]
      exact hL.mono (Nat.le_succ _)
    · exact (hbox U hU hU').mono (by omega)
  by_contra! hno
  have hU (z : TestSphere G Λ d) (hz : ∀ g : G, g • z = z) :=
    isBox_nonposVertices (n := n) a fun g => congrArg (RepSphere.val (testRep Λ d G)) (hz g)
  refine false_of_incidenceSpace (p := p) hN3 rfl hcomm hexp hinv
    (fun i hi => isIso_pointCohomologyMap_incidenceSpace a hno hL hi) (fun z hz i hi => ?_)
    fun y hy h => ?_
  · refine isIso_pointCohomologyMap_fibre_fst z (N := (d + 1) * (Fintype.card Λ - 1) - 2) ?_ hi
    by_cases hU' : nonposVertices (n := n) a (RepSphere.val (testRep Λ d G) z) = Set.univ
    · rw [hU', huniv]
      exact hL.mono (by omega)
    · exact (hbox _ (hU z hz) hU').mono (by omega)
  · refine isIso_pointCohomologyMap_fibre_fst y (N := (d + 1) * (Fintype.card Λ - 1) - 1) ?_
      (by omega)
    rw [Nat.sub_add_cancel (by omega)]
    by_cases hU' : nonposVertices (n := n) a (RepSphere.val (testRep Λ d G) y) = Set.univ
    · rw [hU', huniv]
      exact hL.mono (Nat.le_succ _)
    · refine hclosed _ (hU y hy) ⟨_, RepSphere.norm_val y, fun g =>
        congrArg (RepSphere.val (testRep Λ d G)) (hy g), rfl⟩ (h.resolve_left fun h0 => ?_)
      obtain ⟨v, hv⟩ := exists_inner_neg hU'
      exact (h0 v).not_gt hv

/-- **The refined `G`-box criterion, Theorem 2.3 of arXiv:2611.41670.** Let `d ≥ 1`, `r ≥ 2` and
`N = (d + 1)(r - 1)`, let `p` be a prime and `G ≤ 𝔖_r` an elementary abelian group isomorphic to
`(ℤ/p)^α`, and let `a : Δ_n → ℝ^d` be an affine map. Let `L` be a `G`-invariant subcomplex of the
deleted join `(Δ_n)^{*r}_{Δ(2)}` such that

* (A) `L` is homologically `(N - 1)`-connected over `𝔽_p`,
* (B) `L[U]` is connected and homologically `(N - 3)`-connected over `𝔽_p` for every `G`-box `U`
  different from the set `V` of all vertices, and
* (C) `L[U]` is homologically `(N - 2)`-connected over `𝔽_p` for every `G`-box `U` whose stratum is
  nonempty and closed.

Then `L` contains a Tverberg face of `a`: there are pairwise disjoint faces `F_1, …, F_r` of `Δ_n`
with `F_1 * ⋯ * F_r ∈ L` and `a(F_1) ∩ ⋯ ∩ a(F_r) ≠ ∅`. The paper assumes that `G` has at least two
orbits. For one orbit the conditions (B) and (C) are empty. -/
theorem exists_disjoint_faces_of_closed_strata {r α : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (G : Subgroup (Equiv.Perm (Fin r))) (e : G ≃* Multiplicative (Fin α → ZMod p))
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) {L : PreAbstractSimplicialComplex (Vertex n (Fin r))}
    (hL : L ≤ (joinCx r n).toPreAbstractSimplicialComplex)
    (hinv : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L)
    (hA : IsAcyclicBelow (ZMod p) L ((d + 1) * (r - 1) + 1))
    (hB : ∀ U : Set (Vertex n (Fin r)), IsBox G U → U ≠ Set.univ →
      PathConnectedSpace (Poly (fullSub L U)) ∧
        IsAcyclicBelow (ZMod p) (fullSub L U) ((d + 1) * (r - 1) - 1))
    (hC : ∀ U : Set (Vertex n (Fin r)), IsBox G U → (stratum G a U).Nonempty →
      IsClosed (stratum G a U) → IsAcyclicBelow (ZMod p) (fullSub L U) ((d + 1) * (r - 1))) :
    ∃ F : Fin r → Finset (Fin (n + 1)), (∀ i, (F i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ TverbergCounts.joinFace F ∈ L ∧
        (⋂ i, a '' face (F i)).Nonempty := by
  obtain ⟨hcomm, hexp⟩ := mul_comm_and_pow_eq_one e
  have hcard : Fintype.card (Fin r) = r := Fintype.card_fin r
  refine exists_disjoint_faces hL (exists_isTverbergFace_of_closed_strata (p := p) (G := G) hd
    (by simpa) hcomm hexp a hinv ?_ (fun U hU hU' => ?_) fun U hU h₁ h₂ => ?_)
  · rwa [hcard]
  · rw [hcard]
    obtain ⟨h₁, h₂⟩ := hB U hU hU'
    rcases le_total 2 ((d + 1) * (r - 1) - 1) with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h]
      exact isAcyclicBelow_of_isConnBelow (m := 1) 
        ((isConnBelow_one_iff _).2 ⟨inferInstance, h₁⟩)
  · rw [hcard]
    exact hC U hU h₁ h₂

end TopComb.TverbergGraphs

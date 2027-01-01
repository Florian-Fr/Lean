module

public import TopComb.BoxCriterion.Criterion
public import TopComb.TverbergCounts.IncidenceSpace

/-!
# The `G`-box criterion for Tverberg faces

Let `G` be an elementary abelian `p`-group that acts on a finite set `Λ` of `r` labels, let
`a : Δ_n → ℝ^d` be an affine map, `d ≥ 1`, `N = (d + 1)(r - 1)`, and let `L` be a `G`-invariant
subcomplex of the deleted join of `r` copies of `Δ_n`. If `L` is homologically `(N - 1)`-connected
over `𝔽_p` and the induced subcomplex `L[U]` is homologically `(N - 2)`-connected for every `G`-box
`U`, then `L` contains a Tverberg face of `a`.

A complex `K` is homologically `τ`-connected over the field `k` if its reduced homology groups with
coefficients in `k` vanish in the degrees `-1, …, τ`; this is `TopComb.IsAcyclicBelow k K (τ + 2)`.

* `TopComb.TverbergCounts.exists_isTverbergFace_of_boxes`: the criterion for an action on a set of
  labels;
* `TopComb.TverbergCounts.exists_isTverbergFace_of_isPretransitive`: for a transitive action the
  connectivity of `L` suffices, and the statement holds for continuous maps;
* `TopComb.TverbergCounts.exists_disjoint_faces_of_boxes`: **Theorem 3.6 of arXiv:2610.32086**;
* `TopComb.TverbergCounts.exists_disjoint_faces_of_isPretransitive`: the version for continuous maps
  when `G` has one orbit.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory TopologicalSpace AbstractSimplicialComplex Module
open TopComb.BoxCriterion TopComb.Cech TopComb.Nerve

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb.TverbergCounts

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n d p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [Finite G] [MulAction G Λ]
  {L : PreAbstractSimplicialComplex (Vertex n Λ)}

omit [DecidableEq Λ] in
/-- The topological part of the criterion for the unit sphere of the test space of dimension
`N = (d + 1)(|Λ| - 1) ≥ 2`. -/
theorem false_of_map_testSphere [Nonempty Λ] {T : Type} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [MulAction G T] [ContinuousConstSMul G T] {N : ℕ} (hN : 2 ≤ N)
    (hNd : (d + 1) * (Fintype.card Λ - 1) = N) (hcomm : ∀ g h : G, g * h = h * g)
    (hexp : ∀ g : G, g ^ p = 1)
    (hT : ∀ i < N, IsIso (pointCohomologyMap T (Smith.fieldCoeff.{0, 0} (ZMod p)) i))
    (φ : C(T, TestSphere G Λ d)) (hφ : ∀ (g : G) (x : T), φ (g • x) = g • φ x)
    (hfib : ∀ z : TestSphere G Λ d, (∀ g : G, g • z = z) → ∀ i < N - 1,
      IsIso (pointCohomologyMap ↥(φ ⁻¹' {z}) (Smith.fieldCoeff.{0, 0} (ZMod p)) i)) : False := by
  have hf : finrank ℝ (TestSpace Λ d) = N := (finrank_testSpace Λ d).trans hNd
  subst hf
  have h := @false_of_acyclic_fibres G _ (TestSpace Λ d) _ _ (testRep Λ d G) T _ _ _ _ _ _ _ p _
  exact h hcomm hexp hN hT φ hφ hfib

/-- **The `G`-box criterion** for a finite elementary abelian `p`-group `G` that acts on a set `Λ`
of at least two labels and an affine map `a : Δ_n → ℝ^d`, `d ≥ 1`. Let `N = (d + 1)(|Λ| - 1)` and
let `L` be a `G`-invariant complex on the vertices of the join that is homologically `(N -
1)`-connected over `𝔽_p`, such that `L[U]` is homologically `(N - 2)`-connected over `𝔽_p` for every
`G`-box `U`. Then `L` contains a Tverberg face of `a` (Theorem 3.6 of arXiv:2610.32086). -/
theorem exists_isTverbergFace_of_boxes (hd : 1 ≤ d) (hΛ : 2 ≤ Fintype.card Λ)
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hinv : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L)
    (hL : IsAcyclicBelow (ZMod p) L ((d + 1) * (Fintype.card Λ - 1) + 1))
    (hbox : ∀ U : Set (Vertex n Λ), IsBox G U →
      IsAcyclicBelow (ZMod p) (fullSub L U) ((d + 1) * (Fintype.card Λ - 1))) :
    ∃ σ ∈ L, IsTverbergFace a σ := by
  by_contra! hno
  have : Nonempty Λ := Fintype.card_pos_iff.1 (by omega)
  have hN : 2 ≤ (d + 1) * (Fintype.card Λ - 1) :=
    Nat.mul_le_mul (by omega : 2 ≤ d + 1) (by omega : 1 ≤ Fintype.card Λ - 1)
  let _ := incidenceAction (a := a) hinv
  have := continuousConstSMul_incidenceSpace (a := a) hinv
  refine false_of_map_testSphere (p := p) hN rfl hcomm hexp
    (fun i hi => isIso_pointCohomologyMap_incidenceSpace a hno hL hi) (incidenceFst G a L)
    (fun _ _ => rfl) fun z hz i hi => ?_
  refine isIso_pointCohomologyMap_fibre_fst z (N := (d + 1) * (Fintype.card Λ - 1) - 1) ?_
    hi
  rw [Nat.sub_add_cancel (by omega)]
  exact hbox _ (isBox_nonposVertices a fun g => congrArg (RepSphere.val (testRep Λ d G)) (hz g))

omit [Fact p.Prime] [Finite G] [DecidableEq Λ] in
/-- If the action on the labels is transitive, the test space has no nonzero fixed vectors. -/
theorem eq_zero_of_testRep_eq [MulAction.IsPretransitive G Λ] {y : TestSpace Λ d}
    (hy : ∀ g : G, testRep Λ d G g y = y) : y = 0 := by
  refine Subtype.ext (PiLp.ext fun c => ?_)
  have h (b : Λ) : y.1 b = y.1 c := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G c b
    have := congrArg (fun z : TestSpace Λ d => z.1 (g • c)) (hy g)
    simp only [testRep_apply, inv_smul_smul] at this
    exact this.symm
  have h1 := mem_testSpace.1 y.2
  rw [sum_congr rfl fun b _ => h b, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at h1
  exact (smul_eq_zero.1 h1).resolve_left
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne')

/-- **The criterion for a transitive action and continuous maps.** Let `G` be a finite elementary
abelian `p`-group that acts transitively on a set `Λ` of at least two labels, `f : Δ_n → ℝ^d`
continuous, `d ≥ 1`, and `N = (d + 1)(|Λ| - 1)`. A `G`-invariant complex on the vertices of the join
that is homologically `(N - 1)`-connected over `𝔽_p` contains a Tverberg face of `f` (Theorem 3.6 of
arXiv:2610.32086 for one orbit). -/
theorem exists_isTverbergFace_of_isPretransitive [MulAction.IsPretransitive G Λ] (hd : 1 ≤ d)
    (hΛ : 2 ≤ Fintype.card Λ) (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (hinv : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L)
    (hL : IsAcyclicBelow (ZMod p) L ((d + 1) * (Fintype.card Λ - 1) + 1)) :
    ∃ σ ∈ L, IsTverbergFace f σ := by
  by_contra! hno
  have : Nonempty Λ := Fintype.card_pos_iff.1 (by omega)
  have hN : 2 ≤ (d + 1) * (Fintype.card Λ - 1) :=
    Nat.mul_le_mul (by omega : 2 ≤ d + 1) (by omega : 1 ≤ Fintype.card Λ - 1)
  let _ : MulAction G (Poly L) :=
    { smul := fun g x => ⟨g • x.1, by
        change (g • x.1).1.support ∈ L
        rw [support_smul]
        exact hinv g _ x.2⟩
      one_smul := fun x => Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }
  have := (⊤ : AbstractSimplicialComplex (Vertex n Λ)).continuousConstSMul_realization G
  have : ContinuousConstSMul G (Poly L) :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have : CompactSpace (JoinPoint n Λ) :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces _ (Set.toFinite _)
  have : CompactSpace (Poly L) := isCompact_iff_compactSpace.1 (isClosed_poly_top L).isCompact
  let ψ : Poly L → TestSpace Λ d := fun x => testMap f fun v => x.1.1 v
  have hψ : Continuous ψ := continuous_testMap hf
    (continuous_pi fun v => (continuous_coord v).comp continuous_subtype_val)
    fun x v => Realization.nonneg _ x.1 v
  have hψ0 (x : Poly L) : ψ x ≠ 0 := fun h => hno _ x.2
    (isTverbergFace_of_testMap_eq_zero (fun v => Realization.nonneg _ x.1 v)
      (SimplicialJoin.sum_coords _ x.1) h fun v hv => Finsupp.mem_support_iff.2 hv)
  have hψe (g : G) (x : Poly L) : ψ (g • x) = testRep Λ d G g (ψ x) := by
    rw [← testMap_smul]
    exact congrArg (testMap f) (funext fun v => SimplicialJoin.realization_smul_apply _ g x.1 v)
  have hn (x : Poly L) : ‖‖ψ x‖⁻¹ • ψ x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hψ0 x))]
  let φ : C(Poly L, TestSphere G Λ d) := ⟨fun x => RepSphere.mk _ (hn x),
    Continuous.subtype_mk ((hψ.norm.inv₀ fun x => norm_ne_zero_iff.2 (hψ0 x)).smul hψ) _⟩
  refine false_of_map_testSphere (p := p) hN rfl hcomm hexp
    (fun i hi => isIso_pointCohomologyMap_poly hL hi) φ (fun g x => ?_)
    fun z hz => ?_
  · refine RepSphere.val_injective ?_
    change ‖ψ (g • x)‖⁻¹ • ψ (g • x) = testRep Λ d G g (‖ψ x‖⁻¹ • ψ x)
    rw [hψe, map_smul, LinearIsometryEquiv.norm_map]
  · have h0 := eq_zero_of_testRep_eq (G := G) (y := RepSphere.val (testRep Λ d G) z)
      fun g => congrArg (RepSphere.val (testRep Λ d G)) (hz g)
    have h1 := RepSphere.norm_val z
    rw [h0, norm_zero] at h1
    exact absurd h1 zero_ne_one

/-! ### Subgroups of the symmetric group -/

theorem mul_comm_and_pow_eq_one {H : Type*} [Group H] {α : ℕ}
    (e : H ≃* Multiplicative (Fin α → ZMod p)) :
    (∀ g h : H, g * h = h * g) ∧ ∀ g : H, g ^ p = 1 := by
  refine ⟨fun g h => e.injective (by rw [map_mul, map_mul, mul_comm]), fun g => e.injective ?_⟩
  rw [map_pow, map_one]
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  rw [toAdd_pow, toAdd_one, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

/-- A Tverberg face of the deleted join as a family of pairwise disjoint faces of the simplex. -/
theorem exists_disjoint_faces {r : ℕ} {L : PreAbstractSimplicialComplex (Vertex n (Fin r))}
    (hL : L ≤ (joinCx r n).toPreAbstractSimplicialComplex) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (h : ∃ σ ∈ L, IsTverbergFace f σ) :
    ∃ F : Fin r → Finset (Fin (n + 1)), (∀ i, (F i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ joinFace F ∈ L ∧
        (⋂ i, f '' face (F i)).Nonempty := by
  obtain ⟨σ, hσ, hT⟩ := h
  have hP := hT.isTverbergPartition (hL hσ)
  exact ⟨labelFace σ, hP.nonempty, fun i j hij => hP.1 hij, by rwa [joinFace_labelFace], hT⟩

/-- **The `G`-box criterion, Theorem 3.6 of arXiv:2610.32086.** Let `d ≥ 1`, `r ≥ 2` and
`N = (d + 1)(r - 1)`, let `p` be a prime and `G ≤ 𝔖_r` an elementary abelian group isomorphic to
`(ℤ/p)^α`, `α ≥ 0`, and let `a : Δ_n → ℝ^d` be an affine map. Let `L` be a `G`-invariant subcomplex
of the deleted join `(Δ_n)^{*r}_{Δ(2)} = [r]^{*(n+1)}` that is homologically `(N - 1)`-connected
over `𝔽_p`, such that `L[U]` is homologically `(N - 2)`-connected over `𝔽_p` for every `G`-box `U`.
Then `L` contains a Tverberg face of `a`: there are pairwise disjoint faces `F_1, …, F_r` of `Δ_n`
with `F_1 * ⋯ * F_r ∈ L` and `a(F_1) ∩ ⋯ ∩ a(F_r) ≠ ∅`. -/
theorem exists_disjoint_faces_of_boxes {r α : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (G : Subgroup (Equiv.Perm (Fin r))) (e : G ≃* Multiplicative (Fin α → ZMod p))
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) {L : PreAbstractSimplicialComplex (Vertex n (Fin r))}
    (hL : L ≤ (joinCx r n).toPreAbstractSimplicialComplex)
    (hinv : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L)
    (hconn : IsAcyclicBelow (ZMod p) L ((d + 1) * (r - 1) + 1))
    (hbox : ∀ U : Set (Vertex n (Fin r)), IsBox G U →
      IsAcyclicBelow (ZMod p) (fullSub L U) ((d + 1) * (r - 1))) :
    ∃ F : Fin r → Finset (Fin (n + 1)), (∀ i, (F i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ joinFace F ∈ L ∧
        (⋂ i, a '' face (F i)).Nonempty := by
  obtain ⟨hcomm, hexp⟩ := mul_comm_and_pow_eq_one e
  refine exists_disjoint_faces hL (exists_isTverbergFace_of_boxes (p := p) (G := G) hd (by simpa)
    hcomm hexp a hinv ?_ fun U hU => ?_)
  · rwa [Fintype.card_fin]
  · rw [Fintype.card_fin]
    exact hbox U hU

/-- **The `G`-box criterion for one orbit and continuous maps** (Section 3.4 of arXiv:2610.32086).
If the elementary abelian group `G ≤ 𝔖_r` has one orbit, `f : Δ_n → ℝ^d` is continuous, `d ≥ 1`, and
`L` is a `G`-invariant subcomplex of the deleted join that is homologically `(N - 1)`-connected over
`𝔽_p`, `N = (d + 1)(r - 1)`, then `L` contains a Tverberg face of `f`. -/
theorem exists_disjoint_faces_of_isPretransitive {r α : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (G : Subgroup (Equiv.Perm (Fin r))) [MulAction.IsPretransitive G (Fin r)]
    (e : G ≃* Multiplicative (Fin α → ZMod p)) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) {L : PreAbstractSimplicialComplex (Vertex n (Fin r))}
    (hL : L ≤ (joinCx r n).toPreAbstractSimplicialComplex)
    (hinv : ∀ (g : G), ∀ σ ∈ L, σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ L)
    (hconn : IsAcyclicBelow (ZMod p) L ((d + 1) * (r - 1) + 1)) :
    ∃ F : Fin r → Finset (Fin (n + 1)), (∀ i, (F i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ joinFace F ∈ L ∧
        (⋂ i, f '' face (F i)).Nonempty := by
  obtain ⟨hcomm, hexp⟩ := mul_comm_and_pow_eq_one e
  refine exists_disjoint_faces hL (exists_isTverbergFace_of_isPretransitive (p := p) (G := G) hd
    (by simpa) hcomm hexp hf hinv ?_)
  rwa [Fintype.card_fin]

end TopComb.TverbergCounts

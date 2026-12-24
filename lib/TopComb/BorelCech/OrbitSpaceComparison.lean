module

public import TopComb.BorelCech.CircleSequence
public import TopComb.Cech.VietorisBegle

/-!
# The orbit space and the Borel construction

Let the compact group `G` act on a paracompact Hausdorff space `X`, and let `B ⊆ X` be closed and
invariant. The projection `φ : E_N ×_G X → X*` from a stage of the Borel construction is a closed
map, and its fibre over the orbit of `x` is the orbit space of `E_N` under the isotropy group `G_x`.
If for all `x ∉ B` this fibre has the cohomology of a point in the degrees `< N`, with coefficients
in `M`, the theorem of Vietoris and Begle outside `B`, excision and tautness at `B` show that
`φ^* : Ȟⁿ(X*, B*; M) → Ȟⁿ_G(X, B; M)` is an isomorphism. This is the argument of Bredon,
*Introduction to Compact Transformation Groups*, Proposition VII.1.1 (p. 371). There is no
assumption on the orbit space `X*`.

If `φ^*` is an isomorphism for `B = A ∪ K`, `A` and `K` closed and invariant, the exact sequence of
the triple `(X, A ∪ K, A)` becomes an exact sequence

`0 → Ȟ⁰(X*, A* ∪ K*; M) → ⋯ → Ȟⁿ(X*, A* ∪ K*; M) --i^*--> Ȟⁿ_G(X, A; M)
--j^*--> Ȟⁿ_G(K, A ∩ K; M) --δ^*--> Ȟⁿ⁺¹(X*, A* ∪ K*; M) → ⋯`

of modules over `H^*(BG)`. For `K` the fixed set and `G = S¹` these are the sequences (1.2) and
(1.3) of Bredon, Chapter VII (p. 371).

* `BorelCech.bijective_toOrbitsOver_of_fibres`, `BorelCech.bijective_fromOrbits_of_fibres`: the
  comparison of `X*` with the Borel construction.
* `BorelCech.orbitsEquiv`, `BorelCech.orbitsConnecting`, `BorelCech.orbitsAct`: the isomorphism, the
  connecting map and the action of `H^*(BG)`.
* `BorelCech.injective_orbitProjection_zero_of_bijective`, `BorelCech.exact_orbits₁`,
  `BorelCech.exact_orbits₂`, `BorelCech.exact_orbits₃`: exactness.
* `BorelCech.orbitProjection_orbitsAct`, `BorelCech.orbitsConnecting_act`: linearity.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages Pointwise

universe v

namespace TopComb.BorelCech

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R]

section Comparison

variable [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [T2Space X]
  [ParacompactSpace X] (M : ModuleCat.{v} R)

/-- **The orbit space and the associated spaces**: let `E` be a compact Hausdorff `G`-space and
`F ⊆ L ⊆ X*` closed. If the fibres of `φ : E ×_G X → X*` over the points outside `F` have the
cohomology of a point in the degrees `< N`, then `φ` induces bijections
`Ȟⁿ(X*, L; M) → Ȟⁿ(E ×_G X, φ⁻¹(L); M)` for `n < N`. -/
theorem bijective_toOrbitsOver_of_fibres {E : Type} [TopologicalSpace E] [CompactSpace E]
    [T2Space E] [MulAction G E] [ContinuousSMul G E] {F L : Set (orbitRel.Quotient G X)}
    (hF : IsClosed F) (hL : IsClosed L) (hFL : F ⊆ L) {n N : ℕ}
    (H : ∀ b ∉ F, IsBijectiveOver M (toOrbitsOver G E X).continuous ∅ N {b}) (hn : n < N) :
    Function.Bijective (Cech.cohomologyMap .rel M n (toOrbitsOver G E X).continuous
      (punit_equivariant _) (subset_rfl : toOrbitsOver G E X ⁻¹' L ⊆ _)).hom := by
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G X) := paracompactSpace_orbitRel_quotient
  have : T2Space (AssocSpace G E X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (AssocSpace G E X) := paracompactSpace_orbitRel_quotient
  refine bijective_cohomologyMap_of_closedMap M n _ isClosedMap_toOrbitsOver hF hL hFL
    fun C hC hCF D hD => ?_
  obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.1 hD
  exact isBijectiveOver_of_fibres _ isClosedMap_toOrbitsOver hK hC
    (fun b hb => H b (disjoint_left.1 hCF hb)) n hn

variable [T2Space G]

/-- **The orbit space and the Borel construction** (the argument of Bredon, *Introduction to Compact
Transformation Groups*, Proposition VII.1.1, p. 371): let `B ⊆ X` be closed and invariant, and
suppose that the fibres of `φ : E_{n+1} ×_G X → X*` over the orbits outside `B` have the cohomology
of a point in the degrees `≤ n`. Then `φ^* : Ȟⁿ(X*, B*; M) → Ȟⁿ_G(X, B; M)` is bijective. -/
theorem bijective_fromOrbits_of_fibres {B : SubMulAction G X} (hBc : IsClosed (B : Set X)) (n : ℕ)
    (H : ∀ x : X, x ∉ B → IsBijectiveOver M (toOrbitsOver G (stage G (n + 1)) X).continuous ∅
      (n + 1) {orbitMk G X x}) :
    Function.Bijective (fromOrbits G (B : Set X) M n).hom := by
  have hL : IsClosed (orbitMk G X '' (B : Set X)) :=
    (isClosedMap_orbitRel_mk : IsClosedMap (orbitMk G X)) _ hBc
  have h₁ := bijective_toOrbitsOver_of_fibres (E := stage G (n + 1)) M hL hL subset_rfl
    (fun b hb => by
      induction b using Quotient.inductionOn with
      | h x => exact H x fun hx => hb ⟨x, hx, rfl⟩) n.lt_succ_self
  have hS : orbitSet G (stage G (n + 1)) (B : Set X) =
      toOrbitsOver G (stage G (n + 1)) X ⁻¹' (orbitMk G X '' B) := by
    refine (orbitSet_subset_preimage_toOrbitsOver _ _ _).antisymm fun z hz => ?_
    induction z using Quotient.inductionOn with
    | h p =>
      obtain ⟨b, hb, hbp⟩ := hz
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hbp))
      refine mk_mem_orbitSet_of_mem ?_
      have := B.smul_mem g⁻¹ hb
      rwa [← hg, inv_smul_smul] at this
  have h₂ : Function.Bijective (fromOrbitsOver G (stage G (n + 1)) (B : Set X) M n).hom :=
    bijective_cohomologyMap_of_comp M n continuous_id (toOrbitsOver _ _ _).continuous
      (toOrbitsOver _ _ _).continuous (fun _ => rfl) hS.subset subset_rfl _
      (bijective_cohomologyMap_id_of_eq hS _) h₁
  refine (Function.Bijective.of_comp_iff' (bijective_toStage B hBc n.lt_succ_self) _).1 ?_
  exact (congrArg Function.Bijective (funext fun x =>
    mapOver_fromOrbitsOver (stageMap G (n + 1)) (fun _ _ => rfl) (B : Set X) M n x)).mpr h₂

end Comparison

section Sequence

variable {M : ModuleCat.{v} R} {S : Set X}
  (H : ∀ n, Function.Bijective (fromOrbits G S M n).hom)

/-- **The isomorphism** `Ȟⁿ(X*, S*; M) ≅ Ȟⁿ_G(X, S; M)` given by the projection to the orbit
space, if it is bijective. -/
def orbitsEquiv (n : ℕ) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n ≃ₗ[R]
      cohomology G X S M n :=
  LinearEquiv.ofBijective (fromOrbits G S M n).hom (H n)

/-- **The action of** `H^*(BG; R)` **on** `Ȟ^*(X*, S*; M)`, given by the isomorphism with
`Ȟ^*_G(X, S; M)` (Bredon, *Introduction to Compact Transformation Groups*, p. 371). -/
def orbitsAct {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology G R p) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M q →ₗ[R]
      Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n :=
  (orbitsEquiv H n).symm.toLinearMap ∘ₗ act h a ∘ₗ (orbitsEquiv H q).toLinearMap

variable {A : Set X}

/-- The map `i^*` in terms of the restriction `Ȟⁿ_G(X, S; M) → Ȟⁿ_G(X, A; M)`. -/
theorem orbitProjection_orbitsEquiv_symm {n : ℕ} (hAS : A ⊆ S) (x : cohomology G X S M n) :
    (orbitProjection (G := G) hAS M n).hom ((orbitsEquiv H n).symm x) =
      (mapOfSubset hAS M n).hom x :=
  congrArg (mapOfSubset hAS M n).hom ((orbitsEquiv H n).apply_symm_apply x)

/-- **Linearity of** `i^*`. -/
theorem orbitProjection_orbitsAct (hAS : A ⊆ S) {p q n : ℕ} (h : p + q = n)
    (a : classifyingCohomology G R p)
    (x : Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M q) :
    (orbitProjection (G := G) hAS M n).hom (orbitsAct H h a x) =
      act h a ((orbitProjection (G := G) hAS M q).hom x) :=
  (orbitProjection_orbitsEquiv_symm H hAS _).trans (mapOfSubsetOver_act hAS h a _)

include H in
/-- **Exactness at** `Ȟ⁰(X*, A* ∪ K*; M)`: the map `i^*` is injective in degree `0`. -/
theorem injective_orbitProjection_zero_of_bijective (hAS : A ⊆ S) :
    Function.Injective (orbitProjection (G := G) hAS M 0).hom := by
  have h : Function.Injective (mapOfSubset (G := G) hAS M 0).hom := by
    rw [mapOfSubset, mapOfSubsetOver_eq, Cech.cohomologyMap_id_eq_cohomologyMapOfSubset
      (h := orbitSet_mono hAS)]
    exact Cech.injective_cohomologyMapOfSubset_zero .rel _ M
  exact h.comp (orbitsEquiv H 0).injective

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ContinuousSMul G X] [T2Space X]
  [ParacompactSpace X] {A K : SubMulAction G X} (hK : IsClosed (K : Set X))
  (hA : IsClosed (A : Set X)) (hS : (A : Set X) ∪ K = S)

/-- **The connecting map** `δ^* : Ȟⁿ_G(K, A ∩ K; M) → Ȟⁿ⁺¹(X*, A* ∪ K*; M)`: that of the triple
`(X, A ∪ K, A)`, up to excision and the isomorphism `Ȟⁿ⁺¹(X*, A* ∪ K*; M) ≅ Ȟⁿ⁺¹_G(X, A ∪ K; M)`
(Bredon, *Introduction to Compact Transformation Groups*, (1.3), p. 371, for the fixed set `K`). -/
def orbitsConnecting (n : ℕ) :
    cohomology G K (Subtype.val ⁻¹' (A : Set X)) M n →ₗ[R]
      Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M (n + 1) :=
  have := Lashof.borel_paracompact G X
  have := Lashof.borel_t2 G X
  (orbitsEquiv H (n + 1)).symm.toLinearMap ∘ₗ
    subspaceConnectingOver (K := K) (MilnorJoin G) hK hA hS M n

/-- **Linearity of** `δ^*` up to sign: `δ^*(a · y) = (−1)ᵖ a · δ^* y` for `a` of degree `p`. -/
theorem orbitsConnecting_act {p q n : ℕ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (a : classifyingCohomology G R p)
    (y : cohomology G K (Subtype.val ⁻¹' (A : Set X)) M q) :
    orbitsConnecting H hK hA hS n (act h a y) =
      (-1 : R) ^ p • orbitsAct H h' a (orbitsConnecting H hK hA hS q y) := by
  have := Lashof.borel_paracompact G X
  have := Lashof.borel_t2 G X
  refine (congrArg (orbitsEquiv H (n + 1)).symm
    (subspaceConnectingOver_act (K := K) hS hK hA M h h' a y)).trans ?_
  rw [map_smul]
  exact congrArg (fun z => (-1 : R) ^ p • (orbitsEquiv H (n + 1)).symm (act h' a z))
    ((orbitsEquiv H (q + 1)).apply_symm_apply _).symm

include H hK hA hS in
/-- **Exactness at** `Ȟⁿ_G(X, A; M)`. -/
theorem exact_orbits₁ (hAS : (A : Set X) ⊆ S) (n : ℕ) :
    Function.Exact (orbitProjection (G := G) hAS M n).hom
      (subspaceMapOver (MilnorJoin G) K (A : Set X) M n).hom := by
  have := Lashof.borel_paracompact G X
  have := Lashof.borel_t2 G X
  intro x
  rw [exact_subspace₁ (K := K) hS hK hA M n x]
  exact ⟨fun ⟨z, hz⟩ => ⟨(orbitsEquiv H n).symm z,
    (orbitProjection_orbitsEquiv_symm H hAS z).trans hz⟩, fun ⟨z, hz⟩ => ⟨_, hz⟩⟩

/-- **Exactness at** `Ȟⁿ_G(K, A ∩ K; M)`. -/
theorem exact_orbits₂ (n : ℕ) :
    Function.Exact (subspaceMapOver (MilnorJoin G) K (A : Set X) M n).hom
      (orbitsConnecting H hK hA hS n) := by
  have := Lashof.borel_paracompact G X
  have := Lashof.borel_t2 G X
  intro y
  exact (LinearEquiv.map_eq_zero_iff (orbitsEquiv H (n + 1)).symm).trans
    (exact_subspace₂ (K := K) hS hK hA M n y)

/-- **Exactness at** `Ȟⁿ⁺¹(X*, A* ∪ K*; M)`. -/
theorem exact_orbits₃ (hAS : (A : Set X) ⊆ S) (n : ℕ) :
    Function.Exact (orbitsConnecting H hK hA hS n)
      (orbitProjection (G := G) hAS M (n + 1)).hom := by
  have := Lashof.borel_paracompact G X
  have := Lashof.borel_t2 G X
  intro x
  refine (exact_subspace₃ (K := K) hS hK hA M n _).trans ?_
  exact exists_congr fun y => ((orbitsEquiv H (n + 1)).symm_apply_eq).symm

end Sequence

end TopComb.BorelCech

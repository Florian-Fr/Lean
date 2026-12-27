module

public import TopComb.EquivariantGoreskyMacPherson.CellularNaturality
public import TopComb.EquivariantGoreskyMacPherson.ChainPushing
public import TopComb.EquivariantGoreskyMacPherson.ComplementCohomology
public import TopComb.EquivariantGoreskyMacPherson.Components
public import TopComb.EquivariantGoreskyMacPherson.ConeSuspension
public import TopComb.EquivariantGoreskyMacPherson.ConstantCodimension
public import TopComb.EquivariantGoreskyMacPherson.DualityEquivariance
public import TopComb.EquivariantGoreskyMacPherson.EquivariantSplitting
public import TopComb.EquivariantGoreskyMacPherson.FullFormula
public import TopComb.EquivariantGoreskyMacPherson.GeneralArrangements
public import TopComb.EquivariantGoreskyMacPherson.HomEvaluation
public import TopComb.EquivariantGoreskyMacPherson.HomologyDecomposition
public import TopComb.EquivariantGoreskyMacPherson.InducedFormula
public import TopComb.EquivariantGoreskyMacPherson.IntervalHomology
public import TopComb.EquivariantGoreskyMacPherson.LinkComparison
public import TopComb.EquivariantGoreskyMacPherson.LowestComponent
public import TopComb.EquivariantGoreskyMacPherson.NormalSpace
public import TopComb.EquivariantGoreskyMacPherson.PairMaps
public import TopComb.EquivariantGoreskyMacPherson.SplittingFormula
public import TopComb.EquivariantGoreskyMacPherson.SubspaceArrangements
public import TopComb.EquivariantGoreskyMacPherson.SummandAction
public import TopComb.EquivariantGoreskyMacPherson.TopDegree

/-!
# The equivariant formula of Goresky and MacPherson

Let a group `G` act linearly on a finite-dimensional real vector space `V` and permute the members
of a finite arrangement of linear subspaces, let `M` be the complement of the union of the members,
and let `L` be the set of the intersections of members, ordered by inclusion, with the greatest
element `V`. The formula of M. Goresky and R. MacPherson describes the homology of `M` by the order
complexes of the intervals `(K, V)` for `K ∈ L`. This directory contains equivariant forms.

* `TopComb.FlatSystem.exists_equiv_pi_localPart` and `TopComb.FlatSystem.exists_localPart_equiv`:
  for every arrangement and all coefficients the homology `H_q(M; F)` is a product of parts that are
  indexed by `L`, and the part at `K` is `H̃^{codim K - q - 2}(Δ(K, V); F)`. An automorphism that
  fixes `K` acts on the part by its action on the order complex, multiplied by the sign of the
  determinant on `V ⧸ K`.
* `TopComb.FlatSystem.exists_gradedPiece`: the parts are, compatibly with automorphisms, the graded
  pieces of a filtration by the codimension.
* `TopComb.exists_sum_ind_equiv_homology_arrangementComplement`: if `G` is finite and the
  multiplication by the order of `G` is bijective on `F`, then the filtration splits, and
  `H_q(M; F)` is a direct sum of induced representations.
* `TopComb.FlatSystem.IsCArrangement.isInternal_cohomology` and
  `TopComb.exists_sum_ind_equiv_arrangementComplement`: for `c`-arrangements, `c ≥ 2`, and every
  commutative ring `R` the cohomology `H^i(M; R)` is, for `i ≥ 1`, an internal direct sum of
  submodules that are permuted by `G`, and it is a direct sum of induced representations.

As an example, for the arrangement whose only member is the subspace `0` the complement is `V`
without the origin, the order complex of the interval is empty, and `G` acts on the cohomology in
the degree `dim V - 1` by the sign of the determinant (`TopComb.complementRep_punctured`).

## References

* M. Goresky, R. MacPherson, *Stratified Morse Theory*, Ergebnisse der Mathematik (3) 14,
  Springer (1988), Part III.
* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 2.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory SSet Module TauCeti
open TopComb.ConfigurationCohomology

namespace TopComb

open FlatSystem EquivariantGM

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]

variable (V) in
/-- The arrangement whose only member is the subspace `0`. -/
def originArrangement : Unit → Submodule ℝ V := fun _ => ⊥

theorem mem_intersections_originArrangement {K : Submodule ℝ V}
    (hK : K ∈ intersections (originArrangement V)) : K = ⊥ ∨ K = ⊤ := by
  obtain ⟨I, rfl⟩ := hK
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact Or.inr (by simp)
  · exact Or.inl (le_bot_iff.1 (iInf₂_le (f := fun i _ => originArrangement V i) i hi))

theorem isInvariantArrangement_origin (ρ : Representation ℝ G V) :
    IsInvariantArrangement ρ (originArrangement V) := fun _ i => ⟨i, Submodule.map_bot _⟩

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem isCArrangement_origin : IsCArrangement (originArrangement V) (finrank ℝ V) where
  codim_eq _ := (Submodule.quotEquivOfEqBot _ rfl).finrank_eq
  dvd_codim K hK := by
    rcases mem_intersections_originArrangement hK with rfl | rfl
    · rw [(Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ V) rfl).finrank_eq]
    · rw [finrank_zero_of_subsingleton (M := V ⧸ (⊤ : Submodule ℝ V))]
      exact dvd_zero _

/-- **The cohomology of a punctured vector space.** A group that acts linearly on `V`, where
`dim V = n + 1 ≥ 2`, acts on `Hⁿ(V ∖ 0; R)` by the sign of the determinant. -/
theorem complementRep_punctured (R : Type) [CommRing R] (ρ : Representation ℝ G V) {n : ℕ}
    (hn : finrank ℝ V = n + 1) (hn' : 1 ≤ n) (g : G)
    (z : CohomologyGroup R (TopCat.of (arrangementComplement (originArrangement V))) n) :
    complementRep R (isInvariantArrangement_origin ρ) n g z =
      (SignType.sign (LinearMap.det (ρ g)) : ℤ) • z := by
  have := Fintype.ofFinite (intersections (originArrangement V))
  have hA := isInvariantArrangement_origin ρ
  have h := isCArrangement_origin (V := V)
  have hc : 0 < finrank ℝ V := by lia
  have := h.isCoatomistic hc
  let S := arrangementFlatSystem (originArrangement V)
  have h₀ : S.space ⊥ = ⊥ :=
    le_bot_iff.1 (bot_le (a := (⟨⊥, apply_mem_intersections ()⟩ :
      intersections (originArrangement V))))
  have hq : S.codim ⊥ = finrank ℝ V * 1 := by
    rw [codim_arrangementFlatSystem_eq, mul_one]
    exact (Submodule.quotEquivOfEqBot _ h₀).finrank_eq
  have hlt : (⊥ : intersections (originArrangement V)) < ⊤ := bot_lt_iff_ne_bot.2 fun h' => by
    rw [← h', codim, arrangementFlatSystem_space_top, finrank_top, Nat.sub_self] at hq
    lia
  have hempty : IsEmpty (Ioo (⊥ : intersections (originArrangement V)) ⊤) := ⟨fun K => by
    rcases mem_intersections_originArrangement K.1.2 with h' | h'
    · exact K.2.1.ne (Subtype.ext (h₀.trans h'.symm))
    · exact K.2.2.ne (Subtype.ext (h'.trans (arrangementFlatSystem_space_top _).symm))⟩
  obtain ⟨E, hE⟩ := (h.isCArrangement_flatSystem hc).exists_summandEquiv R
    (arrangementFlatSystem_space_top _) (q := n) (r := 1) (by lia) (by lia) hlt hq (d := -1)
    (by norm_num)
  obtain ⟨T, hT⟩ := exists_complementRep_equiv R hA (h.ne_top hc) n
  obtain ⟨u, rfl⟩ := (E.trans T).surjective z
  let σ := arrangementSymmetry hA
  have h₁ := hE (σ.order g⁻¹) (σ.linear g⁻¹) (σ.mem_iff g⁻¹) (σ.order g⁻¹).map_bot u
  have h₂ : reducedHomologyMap R R
      (nerveMap (intervalMap (σ.order g⁻¹) (σ.order g⁻¹).map_bot).monotone.functor) (-1) u = u := by
    refine Eq.trans ?_ (reducedHomologyMap_id R R (-1) u)
    refine congrArg (fun f => reducedHomologyMap R R f (-1) u) ?_
    ext k t
    exact (hempty.false (t.obj 0)).elim
  rw [h₂] at h₁
  refine (hT g (E u)).symm.trans ?_
  refine (congrArg T h₁).trans ((map_zsmul T _ _).trans ?_)
  congr 2
  have h₃ : S.normalDet ⊥ (σ.linear g⁻¹) (S.le_comap_of_fixed (σ.mem_iff g⁻¹)
      (σ.order g⁻¹).map_bot) = LinearMap.det (ρ g⁻¹) := by
    let e := Submodule.quotEquivOfEqBot _ h₀
    rw [normalDet, ← LinearMap.det_conj _ e]
    congr 1
  rw [h₃]
  have h₄ : LinearMap.det (ρ g) * LinearMap.det (ρ g⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rcases lt_trichotomy (LinearMap.det (ρ g)) 0 with h₅ | h₅ | h₅
  · rw [sign_neg h₅, sign_neg (by nlinarith)]
  · rw [h₅, zero_mul] at h₄
    exact absurd h₄ zero_ne_one
  · rw [sign_pos h₅, sign_pos (by nlinarith)]

end TopComb

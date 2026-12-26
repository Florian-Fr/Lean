module

public import TopComb.BaseBordism.SectionCollapses
public import TopComb.BaseBordism.ThomHomology

@[expose] public section

/-!
# The index of a zero set over a base without real cohomology in its dimension

Let `P` be a bounded continuous family of projections of constant rank `r ≥ 2` of a space `E`, over
an arbitrary space `K`, let `Θ ∈ Hʳ(Tot, Tot ∖ 0; ℝ)` be a class that is nonzero on each fibre (an
orientation of the bundle over each component of `K`), and let `Y ⊆ X` be the compact set of zeros
of a transverse section of a smooth bundle over an open subset `O` of a Euclidean space `X` that is
the pull back of the bundle `P` along a map `O → K`. Here `dim X = d + r`, so `Y` is a closed
manifold of dimension `d`, not necessarily connected. Let `d = 2m`, with `m > 0` even.

* `TopComb.BaseBordism.cupIndex_eq_zero_of_isTorsion_stable`: if the elements of
  `π_{d+r+s}(Th(P ⊕ ℝˢ))` have finite order, for one `s ≥ 2`, then `index(Y) = 0`.
* `TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton_cohomology`: if `Hᵈ(K; ℝ) = 0`, then
  `index(Y) = 0`;
* `TopComb.BaseBordism.cupIndex_eq_zero_of_isGysin`: the same for a functional on `Hᵈ(Y; ℝ)` that is
  given by its values on products with the class `U`, without the choice of a retraction to `Y`.

The index is that of the form `(x, y) ↦ μ(x ⌣ y)` on `Hᵐ(Y; ℝ)`, where the functional `μ` on
`Hᵈ(Y; ℝ)` is the composition of the Gysin map `Hᵈ(Y) → Hᵈ⁺ʳ(X, X ∖ Y)` of the class `U` that `Θ`
gives and of a functional on `Hᵈ⁺ʳ(X, X ∖ B)`, for a bounded convex set `B` that contains `Y`.
-/

noncomputable section

open Set Function Topology TauCeti Module Bornology
open TopComb.FramedManifolds

namespace TopComb.BaseBordism

theorem cupIndex_eq_zero_of_subsingleton {X : Type} [TopologicalSpace X] {m d : ℕ} (h : m + m = d)
    (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) (hX : Subsingleton (AbsH ℝ X d)) : cupIndex h μ = 0 := by
  have h₁ : -μ = μ := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  have h₂ := cupIndex_neg h μ
  rw [h₁] at h₂
  omega

variable {X K E F V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : C(K, E →L[ℝ] E)} {O : Set X} {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X}

omit [FiniteDimensional ℝ X] in
/-- The functional of a zero set `A` for a larger bounded convex set. -/
theorem exists_gysinFunctional_eq {a : X} (ha : a ∈ A) (hA : IsClosed A) {N : Set X}
    (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A)) {B B' : Set X} (hAB : A ⊆ B) (hBB' : B ⊆ B')
    (hB : Convex ℝ B) (hB' : Convex ℝ B') (hBb : IsBounded B') {d r q : ℕ} (hq : d + r = q)
    (U : PairH ℝ X Aᶜ r) (ξ : PairH ℝ X Bᶜ q →ₗ[ℝ] ℝ) :
    ∃ ξ' : PairH ℝ X B'ᶜ q →ₗ[ℝ] ℝ, gysinFunctional hA hN hAN ρ hAB hq U ξ =
      gysinFunctional hA hN hAN ρ (hAB.trans hBB') hq U ξ' := by
  obtain ⟨ξ', rfl⟩ := exists_eq_comp_pairPull (hAB ha) hBB' hB hB' hBb ξ
  refine ⟨ξ', LinearMap.ext fun x => congrArg ξ' ?_⟩
  exact pairPull_pairPull _ (mapsTo_id_compl hBB') _ (mapsTo_id_compl hAB) q _

/-- **The index of a zero set, for torsion stable homotopy groups of the Thom space**: if the
elements of `π_{L+s}(Th(P ⊕ V))` have finite order, `L = dim X` and `s = dim V ≥ 2`, then the index
of `A` is zero. -/
theorem cupIndex_eq_zero_of_isTorsion_stable (H : IsTransverseZeroSet P O g Q S A)
    (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    {U : PairH ℝ X Aᶜ (finrank ℝ F)}
    (hU : res O (finrank ℝ F) U = pairPull H.toTot H.mapsTo_toTot (finrank ℝ F) Θ)
    (hV : 2 ≤ finrank ℝ V) {L : ℕ} [Nonempty (Fin L)] (hX : finrank ℝ X + finrank ℝ V = L)
    (hπ : ∀ a : HomotopyGroup (Fin L) (ThomSpace (stabProj V P)) ThomSpace.infty,
      ∃ k : ℕ, a ^ (k + 1) = 1)
    {m d : ℕ} (hm : Even m) (hm₀ : 0 < m) (hmd : m + m = d) (hn : d + finrank ℝ F = finrank ℝ X)
    {N : Set X} (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A)) (hρ : ∀ z, ρ (inclusionMap hAN z) = z)
    {B : Set X} (hAB : A ⊆ B) (hB : Convex ℝ B) (hBb : IsBounded B)
    (ξ : PairH ℝ X Bᶜ (finrank ℝ X) →ₗ[ℝ] ℝ) :
    cupIndex hmd (gysinFunctional H.isClosed hN hAN ρ hAB hn U ξ) = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · refine cupIndex_eq_zero_of_subsingleton hmd _ ?_
    have : IsEmpty (TopCat.of (∅ : Set X)) := inferInstanceAs (IsEmpty (∅ : Set X))
    exact ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ _)
  obtain ⟨R, hR⟩ := hBb.subset_closedBall 0
  obtain ⟨ξ₁, h₁⟩ := exists_gysinFunctional_eq ha H.isClosed hN hAN ρ hAB hR hB
    (convex_closedBall 0 R) Metric.isBounded_closedBall hn U ξ
  rw [h₁]
  obtain ⟨w, hw, -, -⟩ := exists_generator V
  let F' := EuclideanSpace ℝ (Fin (finrank ℝ F + finrank ℝ V))
  have hF' : finrank ℝ F + finrank ℝ V = finrank ℝ F' := finrank_euclideanSpace_fin.symm
  have hAN' : A ×ˢ {(0 : V)} ⊆ Prod.fst ⁻¹' N := fun z hz => hAN hz.1
  let ρ' : C((Prod.fst ⁻¹' N : Set (X × V)), (A ×ˢ {(0 : V)} : Set (X × V))) :=
    ⟨fun z => ⟨((ρ ⟨z.1.1, z.2⟩ : A), 0), (ρ ⟨z.1.1, z.2⟩).2, rfl⟩, by fun_prop⟩
  have hρ' (z) : ρ' (inclusionMap hAN' z) = z := by
    refine Subtype.ext (Prod.ext ?_ z.2.2.symm)
    exact congrArg Subtype.val (hρ ⟨z.1.1, z.2.1⟩)
  obtain ⟨ξ₂, h₂⟩ := exists_cupIndex_stabilize (by omega) hV H.isClosed ha (hAB.trans hR)
    Metric.isClosed_closedBall (convex_closedBall 0 R) Metric.isBounded_closedBall hw hX hN hAN ρ hρ
    hn hF' (by omega) U ξ₁ hmd (hN.preimage continuous_fst) hAN' ρ' hρ'
  rw [h₂]
  exact cupIndex_eq_zero_of_isTorsion (F := F') (H.stabilize (V := V))
    (isIdempotentElem_stabProj P hP) (norm_stabProj_le P hC)
    (fun x => (finrank_range_stabProj P x).trans ((congrArg (· + _) (hr x)).trans hF'))
    (by omega) (isFibrewiseNonzero_stabClass hr hP hF hV hF' hΘ hw) (res_timesFibre_eq H hU hF' w)
    (finrank_prod.trans hX) hπ hm hm₀ hmd (by omega) (hN.preimage continuous_fst) hAN' ρ' hρ'
    (prod_mono_left (hAB.trans hR)) ((convex_closedBall 0 R).prod (convex_singleton 0))
    (Metric.isBounded_closedBall.prod isBounded_singleton) ξ₂

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The homotopy groups of the Thom space of the sum with a trivial bundle, in the stable range. -/
theorem exists_pow_eq_one_stabProj [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ) {d L : ℕ}
    (hV : 2 ≤ finrank ℝ V) (hd : d + 2 ≤ finrank ℝ V) [Nonempty (Fin L)]
    (hL : d + finrank ℝ F + finrank ℝ V = L) (hK : Subsingleton (AbsH ℝ K d))
    (a : HomotopyGroup (Fin L) (ThomSpace (stabProj V P)) ThomSpace.infty) :
    ∃ k : ℕ, a ^ (k + 1) = 1 := by
  obtain ⟨w, hw, -, -⟩ := exists_generator V
  have h : finrank ℝ F + finrank ℝ V = finrank ℝ (F × V) := finrank_prod.symm
  have h₁ := isIdempotentElem_stabProj (V := V) P hP
  have h₂ := norm_stabProj_le (V := V) P hC
  have h₃ (x) : finrank ℝ (LinearMap.range (stabProj V P x : E × V →ₗ[ℝ] E × V)) =
      finrank ℝ (F × V) :=
    (finrank_range_stabProj P x).trans ((congrArg (· + _) (hr x)).trans h)
  have h₄ : IsFibrewiseNonzero (F × V) (stabClass h Θ w) :=
    isFibrewiseNonzero_stabClass hr hP hF hV h hΘ hw
  have h₅ : d + 2 ≤ finrank ℝ (F × V) := by omega
  have h₆ : d + finrank ℝ (F × V) = L := by omega
  exact exists_pow_eq_one_thomSpace (F := F × V) (P := stabProj V P) h₁ h₂ h₃ h₄ h₅ h₆ hK a

/-- **The index of a zero set over a base without real cohomology in its dimension** is zero: let
`A ⊆ X` be the compact zero set, of dimension `d = 2m`, `m > 0` even, of a transverse section of a
bundle over an open subset of the Euclidean space `X` that is the pull back of a bundle over `K`
with a class that is nonzero on each fibre. If `Hᵈ(K; ℝ) = 0`, then the index of `A` is zero. -/
theorem cupIndex_eq_zero_of_subsingleton_cohomology (H : IsTransverseZeroSet P O g Q S A)
    (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    {U : PairH ℝ X Aᶜ (finrank ℝ F)}
    (hU : res O (finrank ℝ F) U = pairPull H.toTot H.mapsTo_toTot (finrank ℝ F) Θ)
    {m d : ℕ} (hm : Even m) (hm₀ : 0 < m) (hmd : m + m = d) (hK : Subsingleton (AbsH ℝ K d))
    (hn : d + finrank ℝ F = finrank ℝ X)
    {N : Set X} (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A)) (hρ : ∀ z, ρ (inclusionMap hAN z) = z)
    {B : Set X} (hAB : A ⊆ B) (hB : Convex ℝ B) (hBb : IsBounded B)
    (ξ : PairH ℝ X Bᶜ (finrank ℝ X) →ₗ[ℝ] ℝ) :
    cupIndex hmd (gysinFunctional H.isClosed hN hAN ρ hAB hn U ξ) = 0 := by
  have hV : finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 2 := finrank_euclideanSpace_fin
  have hV₂ : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by omega
  have : Nonempty (Fin (finrank ℝ X + finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))))) :=
    ⟨⟨0, by omega⟩⟩
  exact cupIndex_eq_zero_of_isTorsion_stable H hP hC hr hF hΘ hU hV₂ rfl
    (exists_pow_eq_one_stabProj hP hC hr hF hΘ hV₂ hV.ge (congrArg (· + _) hn) hK)
    hm hm₀ hmd hn hN hAN ρ hρ hAB hB hBb ξ

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
/-- The class of a pair `(X, X ∖ A)` that is the pull back of `Θ` along the section. -/
theorem IsTransverseZeroSet.exists_class (H : IsTransverseZeroSet P O g Q S A) {r : ℕ}
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) :
    ∃! U : PairH ℝ X Aᶜ r, res O r U = pairPull H.toTot H.mapsTo_toTot r Θ :=
  (bijective_res H.isClosed H.isOpen H.subset r).existsUnique _

/-- **The index of a zero set, without a retraction**: under the hypotheses of
`TopComb.BaseBordism.cupIndex_eq_zero_of_subsingleton_cohomology`, let `μ` be a functional on
`Hᵈ(A; ℝ)` such that `μ(x) = ξ(y)` for all classes `y ∈ Hᵈ⁺ʳ(X, X ∖ A; ℝ)` that are near `A` the
product of `U` and of an extension of `x`. Then the form `(x, x') ↦ μ(x ⌣ x')` has index zero. -/
theorem cupIndex_eq_zero_of_isGysin (H : IsTransverseZeroSet P O g Q S A)
    (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    {U : PairH ℝ X Aᶜ (finrank ℝ F)}
    (hU : res O (finrank ℝ F) U = pairPull H.toTot H.mapsTo_toTot (finrank ℝ F) Θ)
    {m d : ℕ} (hm : Even m) (hm₀ : 0 < m) (hmd : m + m = d) (hK : Subsingleton (AbsH ℝ K d))
    (hn : d + finrank ℝ F = finrank ℝ X)
    {B : Set X} (hAB : A ⊆ B) (hB : Convex ℝ B) (hBb : IsBounded B)
    (ξ : PairH ℝ X Bᶜ (finrank ℝ X) →ₗ[ℝ] ℝ) (μ : AbsH ℝ A d →ₗ[ℝ] ℝ)
    (hμ : ∀ x y, IsGysin hn U x y →
      μ x = ξ (pairPull (ContinuousMap.id X) (mapsTo_id_compl hAB) _ y)) :
    cupIndex hmd μ = 0 := by
  have hG : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have T : IsTransverseSection P (finrank ℝ F) O g Q S :=
    { isOpen := H.isOpen
      idem_base := hP
      idem := fun p hp => (H.proj_eq ⟨p, hp⟩).symm ▸ hP _
      contDiffAt_proj := fun p hp => H.contDiffOn_proj.contDiffAt (H.isOpen.mem_nhds hp)
      contDiffAt := fun p hp => H.contDiffOn.contDiffAt (H.isOpen.mem_nhds hp)
      apply_eq := H.apply_eq
      dist_lt := fun p => by
        rw [H.proj_eq p, dist_self]
        exact one_half_pos
      transverse := H.transverse
      finrank_range := fun p hp => (H.proj_eq ⟨p, hp⟩).symm ▸ hr _ }
  have hT : T.toTot = H.toTot :=
    ContinuousMap.ext fun p => Tot.ext rfl (H.apply_section p)
  have hT' : MapsTo T.toTot {p : O | p.1 ∉ A} {z : Tot P | z.vec ≠ 0} := hT ▸ H.mapsTo_toTot
  obtain ⟨_, -⟩ := T.exists_orientation_zeros (G := EuclideanSpace ℝ (Fin d)) hΘ H.mem_iff
    (hT := hT')
    (hU.trans (DFunLike.congr_fun (pairPull_congr hT.symm _ hT' _) Θ)) rfl (by omega) (by omega)
  obtain ⟨N, hN, hAN, ρ, -, hρ⟩ := exists_retraction (G := EuclideanSpace ℝ (Fin d)) H.isClosed
    isOpen_univ (subset_univ _)
  have h : μ = gysinFunctional H.isClosed hN hAN ρ hAB hn U ξ := LinearMap.ext fun x =>
    hμ x _ (isGysin_gysin H.isClosed hN hAN ρ hρ hn U x)
  rw [h]
  exact cupIndex_eq_zero_of_subsingleton_cohomology H hP hC hr hF hΘ hU hm hm₀ hmd hK hn hN hAN ρ hρ
    hAB hB hBb ξ

end TopComb.BaseBordism

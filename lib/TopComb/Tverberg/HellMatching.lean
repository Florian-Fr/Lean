module

public import TopComb.Tverberg.ChessboardGraph
public import TopComb.Tverberg.MatchingPartition
public import TopComb.Connectivity.IJoin
public import TopComb.Kneser.Complex
public import TopComb.Tverberg.Constraints.Ambient

/-!
# Tverberg's theorem with a forbidden matching

The matching case of Hell's theorem, Theorem 3.3 of arXiv:1710.09434, holds for every
prime power at least three. The configuration space is a join of chessboard graphs for
the matched vertex pairs and discrete sets for the remaining vertices. Join connectivity
and the prime-power equivariant obstruction imply a constrained Tverberg point.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace AbstractSimplicialComplex

namespace TopComb

variable {r N k d : ℕ}

/-- The join of the chessboard complexes attached to the blocks of a vertex partition. -/
abbrev matchingJoin (r : ℕ) (b : Fin (N + 1) → Fin (k + 1)) :=
  iJoin fun j => chessboardCx {v : Fin (N + 1) // b v = j} r

/-- Forgetting the block label identifies the vertices with pairs of original vertices
and Tverberg labels. -/
def matchingVertexEquiv (b : Fin (N + 1) → Fin (k + 1)) :
    (Σ j, Σ _ : {v : Fin (N + 1) // b v = j}, Fin r) ≃
      (Σ _ : Fin (N + 1), Fin r) where
  toFun w := ⟨w.2.1.val, w.2.2⟩
  invFun w := ⟨b w.1, ⟨⟨w.1, rfl⟩, w.2⟩⟩
  left_inv := by
    rintro ⟨j, ⟨⟨v, hv⟩, i⟩⟩
    subst j
    rfl
  right_inv _ := rfl

/-- Barycentric coordinates of a joined chessboard configuration, grouped by their
Tverberg labels. -/
def matchingJoinToJ {b : Fin (N + 1) → Fin (k + 1)}
    (x : (matchingJoin r b).Realization) : Fin r → Fin (N + 1) → ℝ :=
  fun i v => x.1 ((matchingVertexEquiv b).symm ⟨v, i⟩)

theorem continuous_matchingJoinToJ {b : Fin (N + 1) → Fin (k + 1)} :
    Continuous (matchingJoinToJ : (matchingJoin r b).Realization → _) := by
  refine continuous_pi fun i => continuous_pi fun v => ?_
  exact (continuous_apply ((matchingVertexEquiv b).symm ⟨v, i⟩)).comp
    (continuous_realization_coe _)

private theorem matchingJoin_support_fiber {b : Fin (N + 1) → Fin (k + 1)}
    (x : (matchingJoin r b).Realization) {j : Fin (k + 1)}
    {v : Σ _ : {v : Fin (N + 1) // b v = j}, Fin r} (hv : x.1 ⟨j, v⟩ ≠ 0) :
    fiber x.1.support j ∈ chessboardCx {v : Fin (N + 1) // b v = j} r := by
  have hmem : v ∈ fiber x.1.support j := mem_fiber.2 (Finsupp.mem_support_iff.2 hv)
  rcases (support_mem _ x).2 j with h | h
  · exact (notMem_empty v (h ▸ hmem)).elim
  · exact h

theorem matchingJoinToJ_mem_J {b : Fin (N + 1) → Fin (k + 1)}
    (x : (matchingJoin r b).Realization) : matchingJoinToJ x ∈ J r N := by
  refine ⟨fun i v => Realization.nonneg _ x _, ?_, ?_⟩
  · have h := Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    rw [← (matchingVertexEquiv b).symm.sum_comp, Fintype.sum_sigma] at h
    rw [Finset.sum_comm]
    exact h
  · intro i j hij
    apply disjoint_left.2
    intro v hvi hvj
    have hi : x.1 ⟨b v, ⟨⟨v, rfl⟩, i⟩⟩ ≠ 0 := by
      change matchingJoinToJ x i v ≠ 0
      exact mem_supp.1 hvi
    have hj : x.1 ⟨b v, ⟨⟨v, rfl⟩, j⟩⟩ ≠ 0 := by
      change matchingJoinToJ x j v ≠ 0
      exact mem_supp.1 hvj
    have hface := matchingJoin_support_fiber x hi
    have heq := hface.2.1 _ (mem_fiber.2 (Finsupp.mem_support_iff.2 hi))
      _ (mem_fiber.2 (Finsupp.mem_support_iff.2 hj)) rfl
    exact hij (congrArg (fun w => w.2) heq)

theorem matchingJoinToJ_same_row {b : Fin (N + 1) → Fin (k + 1)}
    (x : (matchingJoin r b).Realization) {i : Fin r} {v w : Fin (N + 1)}
    (hvw : b v = b w) (hv : matchingJoinToJ x i v ≠ 0)
    (hw : matchingJoinToJ x i w ≠ 0) : v = w := by
  let v' : {a : Fin (N + 1) // b a = b v} := ⟨v, rfl⟩
  let w' : {a : Fin (N + 1) // b a = b v} := ⟨w, hvw.symm⟩
  have hv' : x.1 ⟨b v, ⟨v', i⟩⟩ ≠ 0 := hv
  have hw' : x.1 ⟨b v, ⟨w', i⟩⟩ ≠ 0 := by
    have heq : (⟨b v, ⟨w', i⟩⟩ : Σ j, Σ _ : {a : Fin (N + 1) // b a = j}, Fin r) =
        (matchingVertexEquiv b).symm ⟨w, i⟩ := (matchingVertexEquiv b).injective rfl
    rwa [heq]
  have hface := matchingJoin_support_fiber x hv'
  have heq := hface.2.2 _ (mem_fiber.2 (Finsupp.mem_support_iff.2 hv'))
    _ (mem_fiber.2 (Finsupp.mem_support_iff.2 hw')) rfl
  exact congrArg (fun a => a.1.val) heq

/-- Joined chessboard configurations avoid every two-element edge whose endpoints lie
in one partition block. -/
theorem matchingJoinToJ_mem_SigmaK {b : Fin (N + 1) → Fin (k + 1)}
    {M : Set (Finset (Fin (N + 1)))} (hM : ∀ e ∈ M, e.card = 2)
    (hb : ∀ e ∈ M, ∀ v ∈ e, ∀ w ∈ e, b v = b w)
    (x : (matchingJoin r b).Realization) :
    matchingJoinToJ x ∈ SigmaK ((Cx.full N).avoid M) (fun _ => N) := by
  refine ⟨⟨matchingJoinToJ_mem_J x, 1, fun i => ?_⟩, fun i hne => ⟨hne, ?_⟩⟩
  · exact (card_le_univ _).trans (by simp)
  · intro e he hsub
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 (hM e he)
    exact hvw (matchingJoinToJ_same_row x (hb _ he _ (by simp) _ (by simp))
      (mem_supp.1 (hsub (by simp))) (mem_supp.1 (hsub (by simp))))

private theorem fiber_smul {ι : Type} {A : ι → Type} {G : Type*} [Group G]
    [∀ i, MulAction G (A i)] (g : G) (σ : Finset (Σ i, A i)) (j : ι) :
    fiber (σ.map ⟨(g • ·), MulAction.injective g⟩) j =
      (fiber σ j).map ⟨(g • ·), MulAction.injective g⟩ := by
  classical
  ext v
  simp only [mem_fiber, mem_map]
  constructor
  · rintro ⟨⟨l, w⟩, hw, h⟩
    have hlj : l = j := congrArg Sigma.fst h
    subst l
    exact ⟨w, hw, eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨j, w⟩, hw, rfl⟩

/-- Permuting the Tverberg labels acts simplicially on the joined chessboard complex. -/
instance matchingJoin_isSimplicialAction {b : Fin (N + 1) → Fin (k + 1)}
    {G : Type*} [Group G] [MulAction G (Fin r)] :
    (matchingJoin r b).IsSimplicialAction G := by
  refine ⟨fun g σ hσ => ⟨hσ.1.map, fun j => ?_⟩⟩
  rw [fiber_smul]
  rcases hσ.2 j with h | h
  · exact Or.inl (by rw [h, map_empty])
  · exact Or.inr (IsSimplicialAction.smul_mem g h)

/-- The coordinate map from the joined chessboard complex commutes with permutations
of the Tverberg labels. -/
theorem matchingJoinToJ_eq_tupAct {b : Fin (N + 1) → Fin (k + 1)}
    {G : Type*} [Group G] [MulAction G (Fin r)] (g : G)
    (x y : (matchingJoin r b).Realization)
    (h : y.1 = Finsupp.mapDomain (g • ·) x.1) :
    matchingJoinToJ y = tupAct (MulAction.toPerm g) (matchingJoinToJ x) := by
  funext i v
  have hv : (matchingVertexEquiv b).symm (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r) =
      g • (matchingVertexEquiv b).symm ⟨v, g⁻¹ • i⟩ := by
    simp only [matchingVertexEquiv, Equiv.coe_fn_symm_mk, Sigma.smul_mk, smul_inv_smul]
  change y.1 ((matchingVertexEquiv b).symm ⟨v, i⟩) = _
  rw [h, hv, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  rfl

/-- The configuration join of singleton and two-vertex blocks has connectivity below
equal to the simplex dimension. This is the connectivity step in the matching case
of Theorem 3.3 of arXiv:1710.09434. -/
theorem isConnBelow_matchingJoin {b : Fin (N + 1) → Fin (k + 1)} (hr : 3 ≤ r)
    (hb : Function.Surjective b) (hcard : ∀ j, Fintype.card {v // b v = j} ≤ 2) :
    IsConnBelow N (matchingJoin r b).Realization := by
  classical
  have : ∀ j, Nonempty {v // b v = j} := fun j =>
    let ⟨v, hv⟩ := hb j
    ⟨⟨v, hv⟩⟩
  have hsum : ∑ j, Fintype.card {v // b v = j} = N + 1 := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv b)).trans (Fintype.card_fin _)
  have hsum' : (∑ j, (Fintype.card {v // b v = j} - 1)) + (k + 1) = N + 1 := by
    calc
      _ = ∑ j : Fin (k + 1), (Fintype.card {v // b v = j} - 1 + 1) := by
        rw [sum_add_distrib]
        simp
      _ = ∑ j : Fin (k + 1), Fintype.card {v // b v = j} := by
        apply sum_congr rfl
        intro j _
        have := Fintype.card_pos (α := {v // b v = j})
        omega
      _ = _ := hsum
  have h := isConnBelow_iJoin
    (fun j => chessboardCx {v // b v = j} r)
    (fun j => Fintype.card {v // b v = j} - 1)
    (fun j => isConnBelow_chessboardCx hr (hcard j))
  rwa [show (∑ j, (Fintype.card {v // b v = j} - 1)) + k = N by omega] at h

/-- The matching case of Hell's theorem, Theorem 3.3 of arXiv:1710.09434. For a prime
power `r ≥ 3`, forbidding pairwise disjoint edges preserves the Tverberg property of
every simplex of dimension at least `(r - 1) * (d + 1)`. -/
theorem tverbergCx_avoidMatching (hpp : IsPrimePow r) (hr : 3 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (M : Set (Finset (Fin (N + 1))))
    (hM : ∀ e ∈ M, e.card = 2) (hdisj : M.PairwiseDisjoint id) :
    TverbergCx r d ((Cx.full N).avoid M) := by
  classical
  obtain ⟨k, b, hb, hcard, hmatch⟩ := exists_matching_partition hM hdisj
  intro f hf
  by_contra hno
  have hno' : NoCoincidence ((Cx.full N).avoid M) (fun _ : Fin r => N) f := by
    intro σ hσ hK hm
    exact hno ⟨σ, hK, hσ.2, hm⟩
  obtain ⟨F, hF⟩ := exists_srMap_SigmaK_of_PiK (by omega) ((Cx.full N).avoid M)
    (isSrMap_testPi_PiK hf hno')
  let _ : MulAction (Equiv.Perm (Fin r)) (matchingJoin r b).Realization :=
    (matchingJoin r b).realizationMulAction _
  have : ContinuousConstSMul (Equiv.Perm (Fin r)) (matchingJoin r b).Realization :=
    (matchingJoin r b).continuousConstSMul_realization _
  have hconn : IsNConnected ((r - 1) * (d + 1) - 1) (matchingJoin r b).Realization := by
    apply isConnBelow_succ_iff_isNConnected.1
    exact (isConnBelow_matchingJoin hr hb hcard).mono (by
      have : 0 < (r - 1) * (d + 1) := Nat.mul_pos (by omega) (by omega)
      omega)
  have hmem := matchingJoinToJ_mem_SigmaK (r := r) hM hmatch
  apply not_isNConnected_of_map_Wne hpp (Volovikov.not_equivariant_of_isNConnected r (d + 1))
    (hF.continuousOn.comp_continuous continuous_matchingJoinToJ hmem)
    (fun x => hF.mapsTo (hmem x)) (fun π x => ?_) hconn
  have hx := matchingJoinToJ_eq_tupAct π x (π • x)
    (realizationMulAction_smul_val _ π x)
  have hπ : MulAction.toPerm π = π := Equiv.ext fun _ => rfl
  rw [hπ] at hx
  change F (matchingJoinToJ (π • x)) = tupAct π (F (matchingJoinToJ x))
  rw [hx, hF.equivariant π (hmem x)]

/-- The single forbidden-edge case of Theorem 3.3 of arXiv:1710.09434, used in the
proofs of Theorems 3.6 and 4.2 there. -/
theorem tverbergCx_avoidEdge (hpp : IsPrimePow r) (hr : 3 ≤ r)
    (hN : (r - 1) * (d + 1) ≤ N) (e : Finset (Fin (N + 1))) (he : e.card = 2) :
    TverbergCx r d ((Cx.full N).avoid {e}) := by
  apply tverbergCx_avoidMatching hpp hr hN
  · simpa only [Set.mem_singleton_iff, forall_eq] using he
  · exact Set.pairwiseDisjoint_singleton e id

end TopComb

module

public import TopComb.BorsukUlamForms.LovaszFunctor
public import TopComb.GraphPowers.Approximation
public import TopComb.Hedetniemi.Join.Example

/-!
# Graphs with sharp topological bounds and a product of smaller chromatic number

For a finite graph `P` with a vertex, `χ(P) ≥ ind B(P) + 2`, where `B(P)` is the box complex with
the exchange of the two shores. Let `L` and `K` be finite free simplicial `ℤ/2`-complexes with
`ind L = m`, `ind K = m'` and `ind (L × K) = n`. For every `r` there are finite graphs `P` and `Q`
without closed walks of odd length at most `r` such that `B(P) ≃ L` and `B(Q) ≃ K` equivariantly
and `χ(P) = m + 2`, `χ(Q) = m' + 2`, `χ(P × Q) = n + 2` (`exists_graphs_of_complexes`). In
particular the topological lower bound is sharp for `P`, for `Q` and for `P × Q`.

* `exists_graphs_of_isIndexPair`: the values for a pair `(M, n)` of indices;
* `exists_graphs_of_isIndexPair_of_oddCycles`: the form of Corollary 4 of *Counterexamples to the
  topological Hedetniemi conjecture*;
* `exists_graphs_of_isHeightIndexPair`: if the heights of the two complexes are `M` and `n`, then
  the lower bound `ht B(P) + 2` for the chromatic number is sharp for `P`, and it is `n + 2` for
  `Q`;
* `exists_graphs_398_395`: graphs with `χ(P) = χ(Q) = 400` and `χ(P × Q) = 397`.

The graphs are `P = Ω_{2ℓ+1}(P')` and `Q = Ω_{2ℓ+1}(Q')` for a large `ℓ`, where `P'` and `Q'` are
graphs with `B(P') ≃ L` and `B(Q') ≃ K`.

## References

* M. Wrochna, *On inverse powers of graphs and topological implications of Hedetniemi's conjecture*,
  J. Combin. Theory Ser. B 139 (2019), arXiv:1712.03196.
* P. Csorba, *Homotopy types of box complexes*, Combinatorica 27 (2007), 669–682,
  arXiv:math/0406118.
-/

@[expose] public section

noncomputable section

namespace TopComb.Hedetniemi

open Lovasz GraphPowers KneserProducts

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

/-- If `ind B(R) = d` and `R` has a proper colouring with `d + 2` colours, then `χ(R) = d + 2`. -/
theorem chromaticNumber_eq_of_ind {V : Type} {R : SimpleGraph V} {d : ℕ}
    (hi : Z2.ind (boxComplex R).Realization = d) (hc : R.Colorable (d + 2)) :
    R.chromaticNumber = d + 2 := by
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : IsEmpty (Shores (Vert R)) :=
      ⟨fun x => x.elim (fun v => h.false v.1) fun v => h.false v.1⟩
    rw [Z2.ind_eq_bot_iff.mpr (isEmpty_realization_of_isEmpty _)] at hi
    exact WithBot.bot_ne_coe hi
  refine le_antisymm (by exact_mod_cast hc.chromaticNumber_le) ?_
  have h := succ_ind_boxComplex_add_one_le_chromaticNumber (G := R)
  have hs : WithBot.succ ((d : ℕ) : WithBot ℕ∞) = (d : ℕ∞) + 1 := by
    rw [show ((d : ℕ) : WithBot ℕ∞) = ((d : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.succ_coe]
    exact Order.succ_eq_add_one _
  rw [hi, hs, add_assoc, one_add_one_eq_two] at h
  exact h

/-- Isomorphic graphs have `ℤ/2`-homeomorphic, hence `ℤ/2`-homotopy equivalent box complexes. -/
def boxComplexEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    EquivariantHomotopyEquiv ℤˣ (boxComplex G).Realization (boxComplex H).Realization where
  toFun := boxEquivariantMap e.toHom
  invFun := boxEquivariantMap e.symm.toHom
  left_inv := by
    rw [← BorsukUlamForms.boxEquivariantMap_comp,
      show e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id from
        RelHom.ext fun x => e.symm_apply_apply x, BorsukUlamForms.boxEquivariantMap_id]
  right_inv := by
    rw [← BorsukUlamForms.boxEquivariantMap_comp,
      show e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id from
        RelHom.ext fun x => e.apply_symm_apply x, BorsukUlamForms.boxEquivariantMap_id]

/-- Equivariantly homotopy equivalent spaces have the same index. -/
theorem ind_eq_of_equivariantHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction ℤˣ X] [MulAction ℤˣ Y] (e : EquivariantHomotopyEquiv ℤˣ X Y) :
    Z2.ind X = Z2.ind Y :=
  le_antisymm (Z2.ind_le_of_equivariantMap e.toFun) (Z2.ind_le_of_equivariantMap e.invFun)

/-- **Every finite free simplicial `ℤ/2`-complex is `ℤ/2`-homotopy equivalent to the box complex of
a finite graph**, for freeness of the action on the realization. -/
theorem exists_boxComplex_of_isCancelSMul {T : Type} [Finite T] [MulAction ℤˣ T]
    (L : AbstractSimplicialComplex T) [L.IsSimplicialAction ℤˣ] [IsCancelSMul ℤˣ L.Realization] :
    ∃ (a : ℕ) (P : SimpleGraph (Fin a)),
      Nonempty (EquivariantHomotopyEquiv ℤˣ (boxComplex P).Realization L.Realization) := by
  obtain ⟨a, P, ⟨e⟩⟩ := exists_equivariantHomotopyEquiv_boxComplex L (Set.toFinite _)
    fun σ hσ h => by
      obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces hσ).1
      refine Z2.neg_one_smul_not_mem_of_isFreeAction L
        ((isFreeAction_iff_isCancelSMul _ _).mpr inferInstance) hσ hv ?_
      rw [← h]
      exact Finset.mem_map_of_mem _ hv
  exact ⟨a, P, ⟨e.symm⟩⟩

/-- For a finite graph `G` the graph `Ω_{2ℓ+1}(G)` is isomorphic to a graph on some `Fin a`. -/
theorem exists_iso_omegaGraph {V : Type} [Finite V] (G : SimpleGraph V) (ℓ : ℕ) :
    ∃ (a : ℕ) (P : SimpleGraph (Fin a)), Nonempty (P ≃g omegaGraph G ℓ) := by
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (OmegaVert G.Adj ℓ)
  exact ⟨a, (omegaGraph G ℓ).comap e.symm, ⟨⟨e.symm, Iff.rfl⟩⟩⟩

/-- **Realization by graphs with sharp topological bounds.** Let `L` and `K` be finite simplicial
complexes with free simplicial involutions, with `ind L = m`, `ind K = m'` and `ind (L × K) = n`.
For every `r` there are finite graphs `P` and `Q`, in which every closed walk of odd length has
length more than `r`, with `B(P) ≃ L` and `B(Q) ≃ K` equivariantly and `χ(P) = m + 2`, `χ(Q) = m' +
2` and `χ(P × Q) = n + 2`. -/
theorem exists_graphs_of_complexes {T U : Type} [Finite T] [Finite U] [MulAction ℤˣ T]
    [MulAction ℤˣ U] (L : AbstractSimplicialComplex T) (K : AbstractSimplicialComplex U)
    [L.IsSimplicialAction ℤˣ] [K.IsSimplicialAction ℤˣ] [IsCancelSMul ℤˣ L.Realization]
    [IsCancelSMul ℤˣ K.Realization] {m m' n : ℕ} (hL : Z2.ind L.Realization = m)
    (hK : Z2.ind K.Realization = m') (hLK : Z2.ind (L.Realization × K.Realization) = n) (r : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), Odd c.length → r < c.length) ∧
      (∀ v (c : Q.Walk v v), Odd c.length → r < c.length) ∧
      Nonempty (EquivariantHomotopyEquiv ℤˣ (boxComplex P).Realization L.Realization) ∧
      Nonempty (EquivariantHomotopyEquiv ℤˣ (boxComplex Q).Realization K.Realization) ∧
      P.chromaticNumber = m + 2 ∧ Q.chromaticNumber = m' + 2 ∧
      (tensor P Q).chromaticNumber = n + 2 ∧
      Z2.ind (boxComplex P).Realization = m ∧ Z2.ind (boxComplex Q).Realization = m' ∧
      Z2.ind (boxComplex (tensor P Q)).Realization = n := by
  obtain ⟨a', P', ⟨eP⟩⟩ := exists_boxComplex_of_isCancelSMul L
  obtain ⟨b', Q', ⟨eQ⟩⟩ := exists_boxComplex_of_isCancelSMul K
  have hP' : Z2.ind (boxComplex P').Realization = m :=
    (ind_eq_of_equivariantHomotopyEquiv eP).trans hL
  have hQ' : Z2.ind (boxComplex Q').Realization = m' :=
    (ind_eq_of_equivariantHomotopyEquiv eQ).trans hK
  have hPQ' : Z2.ind (boxComplex (tensor P' Q')).Realization = n :=
    (ind_boxComplex_tensor P' Q').trans
      ((ind_eq_of_equivariantHomotopyEquiv (prodEquiv eP eQ)).trans hLK)
  -- one power for the three colourings and for the length of the closed walks
  obtain ⟨ℓ₁, h₁⟩ := exists_forall_colorable_omegaGraph (Z2.ind_le_iff.mp hP'.le)
  obtain ⟨ℓ₂, h₂⟩ := exists_forall_colorable_omegaGraph (Z2.ind_le_iff.mp hQ'.le)
  obtain ⟨ℓ₃, h₃⟩ := exists_forall_colorable_omegaGraph (Z2.ind_le_iff.mp hPQ'.le)
  obtain ⟨ℓ, hℓ₁, hℓ₂, hℓ₃, hr⟩ : ∃ ℓ, ℓ₁ ≤ ℓ ∧ ℓ₂ ≤ ℓ ∧ ℓ₃ ≤ ℓ ∧ r ≤ ℓ :=
    ⟨ℓ₁ + ℓ₂ + ℓ₃ + r, by omega, by omega, by omega, by omega⟩
  obtain ⟨a, P, ⟨iP⟩⟩ := exists_iso_omegaGraph P' ℓ
  obtain ⟨b, Q, ⟨iQ⟩⟩ := exists_iso_omegaGraph Q' ℓ
  obtain ⟨oP⟩ := nonempty_equivariantHomotopyEquiv_boxComplex_omegaGraph P' ℓ
  obtain ⟨oQ⟩ := nonempty_equivariantHomotopyEquiv_boxComplex_omegaGraph Q' ℓ
  let fP := ((boxComplexEquivOfIso iP).trans oP).trans eP
  let fQ := ((boxComplexEquivOfIso iQ).trans oQ).trans eQ
  have hP := (ind_eq_of_equivariantHomotopyEquiv fP).trans hL
  have hQ := (ind_eq_of_equivariantHomotopyEquiv fQ).trans hK
  have hPQ : Z2.ind (boxComplex (tensor P Q)).Realization = n :=
    (ind_boxComplex_tensor P Q).trans
      ((ind_eq_of_equivariantHomotopyEquiv (prodEquiv fP fQ)).trans hLK)
  let g : tensor P Q →g omegaGraph (tensor P' Q') ℓ :=
    ⟨fun p => omegaRel.prodHom (r := P'.Adj) (s := Q'.Adj) (iP p.1, iQ p.2), fun h =>
      omegaRel.prodHom.map_rel ⟨iP.map_rel_iff.mpr h.1, iQ.map_rel_iff.mpr h.2⟩⟩
  have hwalk {a a' : ℕ} {P : SimpleGraph (Fin a)} {P' : SimpleGraph (Fin a')}
      (i : P ≃g omegaGraph P' ℓ) (v) (c : P.Walk v v) (hc : Odd c.length) : r < c.length := by
    have := lt_length_of_odd_closedWalk (c.map i.toHom) (by rwa [SimpleGraph.Walk.length_map])
    rw [SimpleGraph.Walk.length_map] at this
    omega
  exact ⟨a, b, P, Q, hwalk iP, hwalk iQ, ⟨fP⟩, ⟨fQ⟩,
    chromaticNumber_eq_of_ind hP ((h₁ ℓ hℓ₁).of_hom iP.toHom),
    chromaticNumber_eq_of_ind hQ ((h₂ ℓ hℓ₂).of_hom iQ.toHom),
    chromaticNumber_eq_of_ind hPQ ((h₃ ℓ hℓ₃).of_hom g), hP, hQ, hPQ⟩

/-- **Corollary 4 of *Counterexamples to the topological Hedetniemi conjecture***, with the values
of the indices and for closed walks. If there are finite free simplicial `ℤ/2`-complexes of index
`M` with a product of index `n`, then for every `r` there are finite graphs `P` and `Q`, in which
every closed walk of odd length has length more than `r`, with `χ(P) = χ(Q) = M + 2` and `χ(P × Q)
= n + 2`, and the indices of the box complexes of `P`, `Q` and `P × Q` are `M`, `M` and `n`. -/
theorem exists_graphs_of_isIndexPair {M n : ℕ} (h : IsIndexPair M n) (r : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), Odd c.length → r < c.length) ∧
      (∀ v (c : Q.Walk v v), Odd c.length → r < c.length) ∧
      P.chromaticNumber = M + 2 ∧ Q.chromaticNumber = M + 2 ∧
      (tensor P Q).chromaticNumber = n + 2 ∧
      Z2.ind (boxComplex P).Realization = M ∧ Z2.ind (boxComplex Q).Realization = M ∧
      Z2.ind (boxComplex (tensor P Q)).Realization = n := by
  obtain ⟨T, _, _, L, _, U, _, _, K, _, _, _, hL, hK, hLK⟩ := h
  obtain ⟨a, b, P, Q, h₁, h₂, -, -, h₃⟩ := exists_graphs_of_complexes L K hL hK hLK r
  exact ⟨a, b, P, Q, h₁, h₂, h₃⟩

/-- **Corollary 4 of *Counterexamples to the topological Hedetniemi conjecture***, in the printed
form. Let `(M, n)` be a pair for which there are finite free simplicial `ℤ/2`-complexes `X` and `Y`
with `ind X = ind Y = M` and `ind (X × Y) = n`. For every `h` there are finite simple graphs `P` and
`Q` without odd cycles of length at most `h` such that `χ(P) = χ(Q) = M + 2` and
`χ(P × Q) = n + 2`, and such that the bound `χ ≥ ind B + 2` is an equality for `P`, `Q` and `P × Q`.

The condition concerns the odd cycles of `P` and of `Q` only. Even cycles are not restricted. Since
`P × Q` has a homomorphism to `P`, it has no odd cycle of length at most `h` either. The form
`exists_graphs_of_isIndexPair` excludes all closed walks of odd length at most `h`. -/
theorem exists_graphs_of_isIndexPair_of_oddCycles {M n : ℕ} (hMn : IsIndexPair M n) (h : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      (∀ v (c : Q.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      P.chromaticNumber = M + 2 ∧ Q.chromaticNumber = M + 2 ∧
      (tensor P Q).chromaticNumber = n + 2 ∧
      (P.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex P).Realization + 2 ∧
      (Q.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex Q).Realization + 2 ∧
      ((tensor P Q).chromaticNumber : WithBot ℕ∞) =
        Z2.ind (boxComplex (tensor P Q)).Realization + 2 := by
  obtain ⟨a, b, P, Q, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := exists_graphs_of_isIndexPair hMn h
  refine ⟨a, b, P, Q, fun v c _ hc => not_le.mpr (h₁ v c hc),
    fun v c _ hc => not_le.mpr (h₂ v c hc), h₃, h₄, h₅, ?_, ?_, ?_⟩
  · rw [h₃, h₆]; rfl
  · rw [h₄, h₇]; rfl
  · rw [h₅, h₈]; rfl

/-- **Graphs of chromatic number 400 with a product of chromatic number 397.** For every `h` there
are finite simple graphs `P` and `Q` without odd cycles of length at most `h` such that
`χ(P) = χ(Q) = 400` and `χ(P × Q) = 397`, and such that the topological lower bound `ind B + 2` is
sharp for `P`, `Q` and `P × Q`. -/
theorem exists_graphs_398_395 (h : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      (∀ v (c : Q.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      P.chromaticNumber = 400 ∧ Q.chromaticNumber = 400 ∧
      (tensor P Q).chromaticNumber = 397 ∧
      (P.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex P).Realization + 2 ∧
      (Q.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex Q).Realization + 2 ∧
      ((tensor P Q).chromaticNumber : WithBot ℕ∞) =
        Z2.ind (boxComplex (tensor P Q)).Realization + 2 := by
  obtain ⟨a, b, P, Q, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_graphs_of_isIndexPair_of_oddCycles isIndexPair_398_395 h
  refine ⟨a, b, P, Q, h₁, h₂, h₃.trans ?_, h₄.trans ?_, h₅.trans ?_, h₆⟩ <;> norm_num

/-- `ℤ/2`-homotopy equivalent Hausdorff spaces with free involutions have the same height. -/
theorem ht_eq_of_equivariantHomotopyEquiv {X Y : Type} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    [IsCancelSMul ℤˣ X] [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]
    (e : EquivariantHomotopyEquiv ℤˣ X Y) : Z2.ht X = Z2.ht Y :=
  le_antisymm (Z2.ht_le_of_equivariantMap e.toFun) (Z2.ht_le_of_equivariantMap e.invFun)

/-- The graphs of `exists_graphs_of_isIndexPair` for two complexes with the heights `M` and `n`. The
chromatic number of `P` is equal to the lower bound `ht B(P) + 2`, and `ht B(Q) + 2 = n + 2` is
smaller than `χ(Q) = M + 2` if `n < M`. This is the remark after the proof of Corollary 4 of
*Counterexamples to the topological Hedetniemi conjecture*. -/
theorem exists_graphs_of_isHeightIndexPair {M n : ℕ} (h : IsHeightIndexPair M n) (r : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), Odd c.length → r < c.length) ∧
      (∀ v (c : Q.Walk v v), Odd c.length → r < c.length) ∧
      P.chromaticNumber = M + 2 ∧ Q.chromaticNumber = M + 2 ∧
      (tensor P Q).chromaticNumber = n + 2 ∧
      Z2.ind (boxComplex P).Realization = M ∧ Z2.ind (boxComplex Q).Realization = M ∧
      Z2.ind (boxComplex (tensor P Q)).Realization = n ∧
      Z2.ht (boxComplex P).Realization = M ∧ Z2.ht (boxComplex Q).Realization = n := by
  obtain ⟨T, _, _, L, _, U, _, _, K, _, _, _, hL, hK, hLK, htL, htK, -⟩ := h
  obtain ⟨a, b, P, Q, h₁, h₂, ⟨e₁⟩, ⟨e₂⟩, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_graphs_of_complexes L K hL hK hLK r
  exact ⟨a, b, P, Q, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈,
    (ht_eq_of_equivariantHomotopyEquiv e₁).trans htL,
    (ht_eq_of_equivariantHomotopyEquiv e₂).trans htK⟩

end TopComb.Hedetniemi

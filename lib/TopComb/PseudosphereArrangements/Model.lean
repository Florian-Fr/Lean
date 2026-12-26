module

public import TopComb.PseudosphereArrangements.ClosedCells
public import TopComb.OrientedMatroid.Pseudosphere
public import TopComb.CellShelling.Pseudomanifolds
public import TopComb.FaceNumbers.SimplicialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing

/-!
# The arrangement of pseudospheres of an oriented matroid

Let `M` be an oriented matroid of rank `n + 1` on a finite set. The nonzero covectors are the cells
of a sphere of dimension `n`, a subset of a simplicial complex whose faces are the chains of
covectors. A point of this sphere has the signs of the largest covector of its chain.

## Main results

* `isArrangement_cellSpace`: these signs describe an arrangement of pseudospheres. In particular
  every pseudosphere is embedded in every flat as the equator is in the standard sphere. Both sides
  are balls with the same boundary, and a homeomorphism of the boundaries extends to the balls.
* `hasBallCells_cellSpace`: the closed cells, their complements and the parts of their boundaries
  are balls. This is a consequence of a theorem of M. H. A. Newman: in a combinatorial sphere the
  complement of a combinatorial ball is a combinatorial ball.
* `exists_cellSpace_eq_iff`: the signs that occur are the nonzero covectors.

The combinatorial facts on oriented matroids are due to J. Folkman and J. Lawrence, *Oriented
matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236; see `TopComb.OrientedMatroid.Pseudosphere`.
-/

@[expose] public section

open Set Metric Filter Topology PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex

namespace TopComb.PseudosphereArrangements

open SignVector OrientedMatroid

/-! ### Combinatorial spheres and balls -/

section Combinatorial

variable {ι : Type*} [Finite ι] [DecidableEq ι] {S B : PreAbstractSimplicialComplex ι} {n : ℕ}

omit [Finite ι] in
theorem isTopSphere_poly (h : IsCombinatorialSphere S n) :
    IsTopSphere n (poly (⊤ : AbstractSimplicialComplex ι) S) :=
  ⟨(FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere h).some.symm⟩

omit [DecidableEq ι] in
theorem poly_subset_iff : poly (⊤ : AbstractSimplicialComplex ι) S ⊆ poly ⊤ B ↔ S ≤ B := by
  classical
  refine ⟨fun h s hs => ?_, poly_mono ⊤⟩
  have := Fintype.ofFinite ι
  have hne : s.Nonempty := (S.isRelLowerSet_faces hs).1
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  -- the barycenter of the face
  let z : ι → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hz : (Finsupp.equivFunOnFinite.symm z).support = s := by
    ext i
    simp [z, hc]
  obtain ⟨p, hp⟩ := (AbstractSimplicialComplex.mem_range_realization_coe_iff
    (K := (⊤ : AbstractSimplicialComplex ι)) (z := z)).2
    ⟨fun i => by
      simp only [z]
      split_ifs <;> positivity, by simp [z, hc], by rw [hz]; exact hne⟩
  have hps : p.1.support = s := by
    rw [← hz]
    congr 1
    ext i
    exact congrFun hp i
  have h1 : p ∈ poly (⊤ : AbstractSimplicialComplex ι) S := by rwa [mem_poly, hps]
  have h2 := h h1
  rwa [mem_poly, hps] at h2

/-- **A ball in a sphere.** Let `B` be a combinatorial ball in a combinatorial sphere `S` of the
same dimension. The space of `B` and the closure of its complement are balls with the same boundary.
The boundary is the space of a combinatorial sphere, if the dimension is positive. -/
theorem exists_isBallPair_poly (hS : IsCombinatorialSphere S n) (hB : IsCombinatorialBall B n)
    (hBS : B ≤ S) : ∃ D : Set (⊤ : AbstractSimplicialComplex ι).Realization,
      IsBallPair n (poly ⊤ B) D ∧ IsBallPair n ((poly ⊤ S \ poly ⊤ B) ∪ D) D ∧
      ∀ i, n = i + 1 → ∃ L : PreAbstractSimplicialComplex ι, IsCombinatorialSphere L i ∧
        D = poly ⊤ L := by
  have hZ := isTopSphere_poly hS
  obtain ⟨e⟩ := CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall hB
  have hsub : poly ⊤ B ⊆ poly (⊤ : AbstractSimplicialComplex ι) S := poly_mono ⊤ hBS
  rcases n with _ | n
  · refine ⟨∅, ?_, ?_, fun i hi => by omega⟩
    · have h := isBallPair_of_homeomorph hZ hsub e.symm
      rwa [h.boundary_eq_empty] at h
    · have h := isBallPair_of_homeomorph hZ hsub e.symm
      rw [union_empty]
      exact h.sdiff_of_isTopSphere_zero hZ hsub
  · have hK := hS.isCombinatorialBall_eraseFacets (by omega) hB hBS
    have hD := IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hB (by omega)
    have h1 := inf_eraseFacets_eq_pseudomanifoldBoundary (by omega) hS
      hB.isCombinatorialManifold hBS
    have h2 := sup_eraseFacets_eq_self hS.isPure hBS
    obtain ⟨e'⟩ := CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall hK
    have h3 : poly ⊤ B ∪ poly ⊤ (sdiffFacets S B (n + 1)) =
        poly (⊤ : AbstractSimplicialComplex ι) S := by rw [← poly_sup, h2]
    have h4 : poly ⊤ B ∩ poly ⊤ (sdiffFacets S B (n + 1)) =
        poly (⊤ : AbstractSimplicialComplex ι) (B.pseudomanifoldBoundary (n + 1)) := by
      rw [← poly_inf, inf_comm, h1]
    have h5 := isTopSphere_poly hD
    simp only [Nat.add_sub_cancel] at h5
    have h6 := isBallPair_of_union hZ h3 (Nerve.isClosed_poly_top _) e.symm
      (Or.inr ⟨n, rfl, h4 ▸ h5⟩)
    have h7 := isBallPair_of_union hZ ((union_comm _ _).trans h3) (Nerve.isClosed_poly_top _)
      e'.symm (Or.inr ⟨n, rfl, by rw [inter_comm, h4]; exact h5⟩)
    rw [inter_comm] at h7
    refine ⟨_, h6, ?_, fun i hi => ⟨B.pseudomanifoldBoundary (n + 1), ?_, h4⟩⟩
    · convert h7 using 1
      rw [← h3, union_sdiff_left]
      ext x
      simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
      tauto
    · obtain rfl : n = i := by omega
      exact hD

end Combinatorial

/-! ### The space of the cells of an oriented matroid -/

variable {E : Type*} {M : OrientedMatroid E} {A : Set E} {F : Finset E} {Y : E → SignType} {e : E}
  {n j : ℕ}

/-- The space whose points are the points of the chains of cells in `T`. -/
def cellSpace (M : OrientedMatroid E) (T : Set M.Cell) :
    Set (⊤ : AbstractSimplicialComplex M.Cell).Realization := poly ⊤ (chainComplex T)

theorem mem_cellSpace {T : Set M.Cell} {p : (⊤ : AbstractSimplicialComplex M.Cell).Realization}
    (hp : p ∈ cellSpace M univ) : p ∈ cellSpace M T ↔ (p.1.support : Set M.Cell) ⊆ T :=
  ⟨fun h => h.2.2, fun h => ⟨hp.1, hp.2.1, h⟩⟩

theorem cellSpace_mono {S T : Set M.Cell} (h : S ⊆ T) : cellSpace M S ⊆ cellSpace M T :=
  fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans h⟩

/-- The largest cell in the chain of a point. -/
theorem exists_top {p : (⊤ : AbstractSimplicialComplex M.Cell).Realization}
    (hp : p ∈ cellSpace M univ) : ∃ X ∈ p.1.support, ∀ W ∈ p.1.support, W ≤ X := by
  obtain ⟨X, hX, hmax⟩ := p.1.support.exists_maximal hp.1
  exact ⟨X, hX, fun W hW => (hp.2.1.total hW hX).elim id fun h => hmax hW h⟩

open Classical in
/-- The signs of a point are the signs of the largest covector of its chain. -/
noncomputable def cellSign (M : OrientedMatroid E)
    (p : (⊤ : AbstractSimplicialComplex M.Cell).Realization) : E → SignType :=
  if h : ∃ X ∈ p.1.support, ∀ W ∈ p.1.support, W ≤ X then h.choose.1.1 else 0

theorem exists_cellSign_eq {p : (⊤ : AbstractSimplicialComplex M.Cell).Realization}
    (hp : p ∈ cellSpace M univ) :
    ∃ X ∈ p.1.support, (∀ W ∈ p.1.support, W ≤ X) ∧ cellSign M p = X.1.1 := by
  have h := exists_top hp
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by rw [cellSign, dite_eq_left h]⟩

/-- A point lies in the space of a lower set of cells if and only if the largest cell of its chain
does. -/
theorem mem_cellSpace_iff {P : (E → SignType) → Prop} (hP : ∀ X W, X ≤ₛ W → P W → P X)
    {p : (⊤ : AbstractSimplicialComplex M.Cell).Realization} :
    p ∈ cellSpace M {X | P X.1.1} ↔ p ∈ cellSpace M univ ∧ P (cellSign M p) := by
  constructor
  · intro h
    have hp := cellSpace_mono (subset_univ _) h
    obtain ⟨X, hX, -, h1⟩ := exists_cellSign_eq hp
    exact ⟨hp, h1 ▸ (mem_cellSpace hp).1 h hX⟩
  · rintro ⟨hp, h⟩
    obtain ⟨X, hX, hmax, h1⟩ := exists_cellSign_eq hp
    exact (mem_cellSpace hp).2 fun W hW => hP _ _ (hmax W hW) (h1 ▸ h)

theorem exists_cellSpace_eq_iff {X : E → SignType} :
    (∃ p ∈ cellSpace M univ, cellSign M p = X) ↔ X ∈ M.covectors ∧ X ≠ 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨X, -, -, h1⟩ := exists_cellSign_eq hp
    rw [h1]
    exact ⟨X.1.2, X.ne_zero⟩
  · rintro ⟨hX, hX0⟩
    let v : M.Cell := Cell.mk hX hX0
    let x : (⊤ : AbstractSimplicialComplex M.Cell).Realization :=
      AbstractSimplicialComplex.vertex ⊤ v
    have hs : x.1.support = {v} := AbstractSimplicialComplex.support_vertex _ _
    have hx : x ∈ cellSpace M univ := by
      refine ⟨by rw [hs]; exact Finset.singleton_nonempty v, ?_, subset_univ _⟩
      rw [hs, Finset.coe_singleton]
      exact IsChain.singleton
    obtain ⟨W, hW, -, h1⟩ := exists_cellSign_eq hx
    rw [hs, Finset.mem_singleton] at hW
    exact ⟨x, hx, by rw [h1, hW]; rfl⟩

private theorem conforms_aux : ∀ a b y : SignType, (a ≠ 0 → a = b) → (b = 0 ∨ b = y) →
    (a = 0 ∨ a = y) := by decide

theorem flat_cellSpace (M : OrientedMatroid E) (A : Set E) :
    flat (cellSpace M univ) (cellSign M) A = cellSpace M (M.vanishingCells A) := by
  ext p
  exact (mem_cellSpace_iff (P := fun X => ∀ f ∈ A, X f = 0) fun X W h h' f hf => by
    by_contra h0
    exact h0 ((h f h0).trans (h' f hf))).symm

theorem closedCell_cellSpace (M : OrientedMatroid E) (A : Set E) (F : Finset E)
    (Y : E → SignType) : closedCell (cellSpace M univ) (cellSign M) A F Y =
      cellSpace M {X | (∀ f ∈ A, X.1.1 f = 0) ∧ ∀ f ∈ F, X.1.1 f = 0 ∨ X.1.1 f = Y f} := by
  ext p
  refine Iff.trans ?_ (mem_cellSpace_iff
    (P := fun X => (∀ f ∈ A, X f = 0) ∧ ∀ f ∈ F, X f = 0 ∨ X f = Y f)
    fun X W h h' => ⟨fun f hf => ?_, fun f hf => ?_⟩).symm
  · exact and_assoc
  · by_contra h0
    exact h0 ((h f h0).trans (h'.1 f hf))
  · exact conforms_aux _ _ _ (h f) (h'.2 f hf)

variable [Finite E]

/-- The dimension of a flat. -/
theorem rank_eq_of_isTopSphere [DecidableEq M.Cell]
    (h : IsTopSphere j (flat (cellSpace M univ) (cellSign M) A)) :
    M.rank = M.rk A + j + 1 := by
  have h1 := M.rk_le_rank A
  rw [flat_cellSpace] at h
  rcases h1.eq_or_lt with h2 | h2
  · obtain ⟨p, hp⟩ := h.nonempty
    obtain ⟨X, hX, -⟩ := exists_top (cellSpace_mono (subset_univ _) hp)
    have h3 : ∀ f ∈ A, X.1.1 f = 0 := hp.2.2 hX
    have h4 := M.corank_add_rk X.1.1
    have h5 := M.rk_mono (show A ⊆ zeros X.1.1 from h3)
    exact absurd ((corank_eq_zero_iff X.1.2).1 (by omega)) X.ne_zero
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h2
    have h3 := isTopSphere_poly (isCombinatorialSphere_vanishingCells (M := M) (A := A) (d := d) hd)
    rwa [h.dim_eq h3]

theorem isTopSphere_cellSpace (hr : M.rank = M.rk A + j + 1) :
    IsTopSphere j (flat (cellSpace M univ) (cellSign M) A) := by
  classical
  rw [flat_cellSpace]
  exact isTopSphere_poly (isCombinatorialSphere_vanishingCells hr)

/-- **Closed cells are combinatorial balls.** -/
theorem isCombinatorialBall_closedCell [DecidableEq M.Cell] (hr : M.rank = M.rk A + j + 1)
    (hF : F.Nonempty) (hY : ∀ f ∈ F, Y f ≠ 0)
    (hne : (cell (cellSpace M univ) (cellSign M) A F Y).Nonempty) :
    IsCombinatorialBall (chainComplex {X : M.Cell | (∀ f ∈ A, X.1.1 f = 0) ∧
      ∀ f ∈ F, X.1.1 f = 0 ∨ X.1.1 f = Y f}) j := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨X, -, -, h1⟩ := exists_cellSign_eq hp.1.1
  have hXA : X.1.1 ∈ (M.loopContract A).covectors := ⟨X.1.2, fun f hf => h1 ▸ hp.1.2 f hf⟩
  obtain ⟨B, hB, hXB⟩ := exists_tope_ge hXA
  have hBF : ∀ f ∈ F, B f = Y f := fun f hf => by
    have h2 : X.1.1 f = Y f := h1 ▸ hp.2 f hf
    exact (hXB f (h2 ▸ hY f hf)).symm.trans h2
  obtain ⟨f, hf⟩ := hF
  have h2 := M.rank_loopContract A
  have h3 := isCombinatorialBall_halfspaces (A := (F : Set E)) (d := j) (by omega) hB hf
    (hBF f hf ▸ hY f hf)
  have h4 := h3.map _ (M.loopContractCell A).injective
  rw [map_chainComplex] at h4
  convert h4 using 2
  rw [← image_loopContractCell A fun X => ∀ f ∈ F, X f = 0 ∨ X f = Y f]
  congr 1
  ext W
  exact forall₂_congr fun f hf => by rw [hBF f hf]

/-- **The arrangement of pseudospheres of an oriented matroid.** -/
theorem isArrangement_cellSpace (M : OrientedMatroid E) :
    IsArrangement (cellSpace M univ) (cellSign M) := by
  classical
  have hdim : ∀ A, (flat (cellSpace M univ) (cellSign M) A).Nonempty → ∃ j,
      M.rank = M.rk A + j + 1 := by
    rintro A ⟨p, hp⟩
    obtain ⟨X, -, -, h1⟩ := exists_cellSign_eq hp.1
    have h2 := M.corank_add_rk X.1.1
    have h3 := M.rk_mono (show A ⊆ zeros X.1.1 from fun f hf => h1 ▸ hp.2 f hf)
    have h4 : M.corank X.1.1 ≠ 0 := fun h => X.ne_zero ((corank_eq_zero_iff X.1.2).1 h)
    exact ⟨M.rank - M.rk A - 1, by omega⟩
  refine ⟨fun A hA => ?_, fun A e hA => ?_⟩
  · obtain ⟨j, hj⟩ := hdim A hA
    exact ⟨j, isTopSphere_cellSpace hj⟩
  · obtain ⟨j, hj⟩ := hdim A hA
    by_cases he : e ∈ M.toMatroid.closure A
    · refine Or.inl fun p hp => ?_
      obtain ⟨X, -, -, h1⟩ := exists_cellSign_eq hp.1
      rw [h1]
      exact mem_closure_toMatroid.1 he _ X.1.2 fun f hf => h1 ▸ hp.2 f hf
    · refine Or.inr ⟨j, ?_⟩
      have hZ := isTopSphere_cellSpace hj
      -- both sides are balls
      have hside : ∀ s : SignType, {p ∈ flat (cellSpace M univ) (cellSign M) A |
          cellSign M p e = 0 ∨ cellSign M p e = s} = cellSpace M (M.closedSide A e s) := by
        intro s
        have h := closedCell_cellSpace M A {e} fun _ => s
        simp only [closedCell, Finset.mem_singleton, forall_eq] at h
        exact h
      have hzero : {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0} =
          flat (cellSpace M univ) (cellSign M) (insert e A) := (flat_insert A e).symm
      have hB : (j = 0 ∧ {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0} = ∅) ∨
          ∃ i, j = i + 1 ∧
            IsTopSphere i {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0} := by
        have hrk : M.rk (insert e A) = M.rk A + 1 := by
          have h1 := M.toMatroid.eRk_insert_eq_add_one (e := e) (X := A) ⟨Set.mem_univ e, he⟩
          rw [← coe_rk, ← coe_rk] at h1
          exact_mod_cast h1
        rw [hzero]
        rcases j with _ | i
        · refine Or.inl ⟨rfl, not_nonempty_iff_eq_empty.1 fun h => ?_⟩
          obtain ⟨k, hk⟩ := hdim _ h
          omega
        · exact Or.inr ⟨i, rfl, isTopSphere_cellSpace (by omega)⟩
      have hinter : ∀ s : SignType, s ≠ 0 →
          {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0 ∨ cellSign M p e = s} ∩
          {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0 ∨ cellSign M p e = -s} =
          {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0} := by
        intro s hs
        ext p
        constructor
        · exact fun h => ⟨h.1.1, aux₁ _ _ hs h.1.2 h.2.2⟩
        · exact fun h => ⟨⟨h.1, Or.inl h.2⟩, ⟨h.1, Or.inl h.2⟩⟩
      have hunion : ∀ s : SignType, s ≠ 0 →
          {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0 ∨ cellSign M p e = s} ∪
          {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0 ∨ cellSign M p e = -s} =
          flat (cellSpace M univ) (cellSign M) A := by
        intro s hs
        ext p
        constructor
        · exact fun h => h.elim (fun h => h.1) fun h => h.1
        · exact fun h => (aux₂ (cellSign M p e) s hs).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩
      have key : ∀ s : SignType, s ≠ 0 → IsBallPair j
          {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0 ∨ cellSign M p e = s}
          {p ∈ flat (cellSpace M univ) (cellSign M) A | cellSign M p e = 0} := by
        intro s hs
        obtain ⟨φ⟩ := CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall
          (isCombinatorialBall_closedSide hj he hs)
        have h := isBallPair_of_union hZ (hunion s hs) (by
          rw [hside]
          exact Nerve.isClosed_poly_top _) (φ.symm.trans (Homeomorph.setCongr (hside s).symm))
          (by rwa [hinter s hs])
        rwa [hinter s hs] at h
      exact isCut_of_isBallPair (key 1 (by decide)) (key (-1) (by decide))
where
  aux₁ : ∀ a s : SignType, s ≠ 0 → (a = 0 ∨ a = s) → (a = 0 ∨ a = -s) → a = 0 := by decide
  aux₂ : ∀ a s : SignType, s ≠ 0 → (a = 0 ∨ a = s) ∨ (a = 0 ∨ a = -s) := by decide

/-- **The cells of the arrangement of an oriented matroid are balls.** -/
theorem hasBallCells_cellSpace (M : OrientedMatroid E) :
    HasBallCells (cellSpace M univ) (cellSign M) := by
  classical
  have hM := isArrangement_cellSpace M
  -- the closed cell as a ball in the flat
  have key : ∀ {A : Set E} {F : Finset E} {Y : E → SignType} {j : ℕ},
      IsTopSphere j (flat (cellSpace M univ) (cellSign M) A) → F.Nonempty → (∀ f ∈ F, Y f ≠ 0) →
      (cell (cellSpace M univ) (cellSign M) A F Y).Nonempty →
      IsBallPair j (closedCell (cellSpace M univ) (cellSign M) A F Y)
          (cellBoundary (cellSpace M univ) (cellSign M) A F Y) ∧
        IsBallPair j (coCell (cellSpace M univ) (cellSign M) A F Y)
          (cellBoundary (cellSpace M univ) (cellSign M) A F Y) ∧
        ∀ i, j = i + 1 → ∃ L : PreAbstractSimplicialComplex M.Cell, IsCombinatorialSphere L i ∧
          cellBoundary (cellSpace M univ) (cellSign M) A F Y = poly ⊤ L := by
    intro A F Y j hA hF hY hne
    have hr := rank_eq_of_isTopSphere hA
    obtain ⟨D, h1, h2, h3⟩ := exists_isBallPair_poly
      (isCombinatorialSphere_vanishingCells hr) (isCombinatorialBall_closedCell hr hF hY hne)
      (chainComplex_mono fun X hX => hX.1)
    change IsBallPair j (cellSpace M _) D at h1
    change IsBallPair j ((cellSpace M (M.vanishingCells A) \ cellSpace M _) ∪ D) D at h2
    rw [← closedCell_cellSpace] at h1 h2
    rw [← flat_cellSpace] at h2
    have h4 := h1.boundary_eq hA closedCell_subset
    rw [hM.closedCell_inter_closure hY hne] at h4
    subst h4
    exact ⟨h1, coCell_eq hY ▸ h2, h3⟩
  refine ⟨fun h1 h2 h3 h4 => (key h1 h2 h3 h4).1, fun h1 h2 h3 h4 => (key h1 h2 h3 h4).2.1, ?_⟩
  intro A F Y i e hA hF hY hYe he he'
  obtain ⟨z, hz, hze⟩ := he
  obtain ⟨w, hw, hwe⟩ := he'
  -- the smaller cell
  have hne : (cell (cellSpace M univ) (cellSign M) A (insert e F) Y).Nonempty := by
    obtain ⟨z', hz', hz'c⟩ := ((hM.frequently_eq hz.1 hze hw hwe hYe).and_eventually
      (hM.cell_mem_nhdsWithin hY hz)).exists
    exact ⟨z', hz'c.1, fun f hf => (Finset.mem_insert.1 hf).elim (fun h => h ▸ hz') (hz'c.2 f)⟩
  have hY' : ∀ f ∈ insert e F, Y f ≠ 0 := fun f hf =>
    (Finset.mem_insert.1 hf).elim (fun h => h ▸ hYe) (hY f)
  obtain ⟨h1, -, h3⟩ := key hA (Finset.insert_nonempty e F) hY' hne
  obtain ⟨L, hL, hLeq⟩ := h3 i rfl
  -- the part of the pseudosphere of `e` in the cell
  have hA' : IsTopSphere i (flat (cellSpace M univ) (cellSign M) (insert e A)) := by
    obtain ⟨j, hj⟩ := (hM.cut A e ⟨w, hw⟩).resolve_left fun h => hwe (h w hw)
    obtain rfl := hj.isTopSphere.dim_eq hA
    rw [flat_insert]
    exact hj.isTopSphere_zeros
  have hz' : z ∈ cell (cellSpace M univ) (cellSign M) (insert e A) F Y :=
    ⟨by rw [flat_insert]; exact ⟨hz.1, hze⟩, hz.2⟩
  have hP := isCombinatorialBall_closedCell (rank_eq_of_isTopSphere hA') hF hY ⟨z, hz'⟩
  have hPL : closedCell (cellSpace M univ) (cellSign M) (insert e A) F Y ⊆ poly ⊤ L := by
    rw [← hLeq]
    intro p hp
    have hp1 := hp.1
    rw [flat_insert] at hp1
    refine ⟨⟨hp1.1, fun f hf => ?_⟩, e, Finset.mem_insert_self e F, hp1.2⟩
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact Or.inl hp1.2
    · exact hp.2 f hf
  obtain ⟨D, k1, k2, -⟩ := exists_isBallPair_poly hL hP (by
    rw [← poly_subset_iff]
    rw [closedCell_cellSpace] at hPL
    exact hPL)
  change IsBallPair i (cellSpace M _) D at k1
  change IsBallPair i ((_ \ cellSpace M _) ∪ D) D at k2
  rw [← closedCell_cellSpace] at k1 k2
  have k3 := k1.boundary_unique (key hA' hF hY ⟨z, hz'⟩).1
  rw [← hLeq] at k2
  have k4 : D = {x ∈ cellBoundary (cellSpace M univ) (cellSign M) A F Y | cellSign M x e = 0} := by
    rw [k3]
    ext p
    simp only [cellBoundary, closedCell, flat_insert, mem_ofPred_eq]
    tauto
  rw [← k4]
  convert k2 using 1
  rw [k4]
  ext p
  simp only [cellBoundary, closedCell, flat_insert, mem_ofPred_eq, mem_union, Set.mem_sdiff,
    Finset.mem_insert, forall_eq_or_imp, exists_eq_or_imp]
  exact aux _ _ _ _ _
where
  aux (a b c d f : Prop) : ((a ∧ b) ∧ c) ∧ (d ∨ f) ↔
      ((a ∧ (d ∨ f) ∧ b) ∧ (d ∨ c)) ∧ ¬((a ∧ d) ∧ b) ∨ ((a ∧ b) ∧ c) ∧ d := by tauto

end TopComb.PseudosphereArrangements

module

public import TopComb.OrientedMatroid.Shelling
public import TopComb.Shelling.ShellableBall
public import TopComb.Shelling.ThinPoset
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex

/-!
# The sphere of an oriented matroid

Let `M` be an oriented matroid of rank `d + 1` on a finite set. The nonzero covectors are the cells
of a regular cell decomposition of the sphere of dimension `d`. In terms of order complexes this
means the following.

## Main results

* `OrientedMatroid.nonempty_homeomorph_sphere`: **the order complex of the poset of the nonzero
  covectors is homeomorphic to the sphere of dimension `d`**. It is a combinatorial sphere
  (`OrientedMatroid.isCombinatorialSphere_cells`).
* `OrientedMatroid.isCombinatorialSphere_Iio`, `OrientedMatroid.isCombinatorialBall_Iic`,
  `OrientedMatroid.pseudomanifoldBoundary_Iic`: the faces of a covector `T` of corank `n + 1` form a
  combinatorial ball of dimension `n`, and its proper faces are the boundary sphere of this ball.
* `OrientedMatroid.isCombinatorialBall_facesOf`: the faces of the topes in a nonempty proper lower
  set of a poset of topes form a combinatorial ball of dimension `d`.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
* J. Folkman, J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex

namespace TopComb

/-- In a graded thin poset, if the order complex of an open interval is shellable, then it is a
combinatorial sphere (`TopComb.isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset`). Here the
interval is given as a subset of another poset. -/
theorem isCombinatorialSphere_chainComplex_of_isThinPoset {P Q : Type*} [PartialOrder P]
    [DecidableEq P] [PartialOrder Q] [GradeOrder ℕ Q] (hQ : Order.IsThinPoset Q) {x y : Q} {d : ℕ}
    (hr : grade ℕ y = grade ℕ x + (d + 2)) (hxy : x ≤ y) {S : Set P} (e : S ≃o Set.Ioo x y)
    (hS : (chainComplex S).IsShellable d) : IsCombinatorialSphere (chainComplex S) d := by
  classical
  have h := isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset hQ hxy hr
    ((Order.OrderIso.isShellable_orderComplex_iff e).mp (isShellable_chainComplex_iff.mp hS))
  rw [← Order.OrderIso.map_orderComplex e, isCombinatorialSphere_map_iff e.injective] at h
  rw [← map_orderComplex_subtype]
  exact h.map _ Subtype.val_injective

/-- The chains of elements at most `a` form a cone over the chains of elements less than `a`. -/
theorem chainComplex_Iic {P : Type*} [PartialOrder P] [DecidableEq P] (a : P) :
    chainComplex (Set.Iic a) = disjJoin (point a) (chainComplex (Set.Iio a)) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_disjJoin_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : σ.erase a ∈ chainComplex (Set.Iio a) ∨ σ.erase a = ∅ := by
      rcases (σ.erase a).eq_empty_or_nonempty with h | h
      · exact Or.inr h
      · refine Or.inl ⟨h, h2.mono (by simp), fun x hx => ?_⟩
        obtain ⟨hx1, hx2⟩ := Finset.mem_erase.mp hx
        exact (h3 hx2).lt_of_ne hx1
    by_cases ha : a ∈ σ
    · rcases h4 with h4 | h4
      · exact Or.inr (Or.inr ⟨{a}, mem_point.mpr rfl, _, h4, by
          rw [← Finset.insert_eq, Finset.insert_erase ha]⟩)
      · exact Or.inl (mem_point.mpr (by rw [← Finset.insert_erase ha, h4]; rfl))
    · rw [Finset.erase_eq_of_notMem ha] at h4
      exact Or.inr (Or.inl (h4.resolve_right h1.ne_empty))
  · rintro (h | h | ⟨α, h, β, ⟨h1, h2, h3⟩, rfl⟩)
    · rw [mem_point.mp h]
      exact ⟨by simp, by simp, by simp⟩
    · exact chainComplex_mono Set.Iio_subset_Iic_self h
    · rw [mem_point.mp h, ← Finset.insert_eq]
      refine ⟨by simp, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact h2.insert fun x hx _ => Or.inr (h3 hx).le
      · rw [Finset.coe_insert]
        exact Set.insert_subset le_rfl (h3.trans Set.Iio_subset_Iic_self)

namespace OrientedMatroid

open SignVector

variable {E : Type*} [Finite E] {M : OrientedMatroid E} {T B : E → SignType} {d : ℕ}
  [DecidableEq M.Cell]

omit [Finite E] [DecidableEq M.Cell] in
theorem Cell.bot_lt_coe (X : M.Cell) : (⊥ : M.FaceLattice) < ((X.1 : M.Covector) :) :=
  WithTop.coe_lt_coe.mpr (bot_lt_iff_ne_bot.mpr X.2)

omit [Finite E] [DecidableEq M.Cell] in
theorem exists_coe_cell_eq {y : M.FaceLattice} (h : ⊥ < y) (h' : y ≠ ⊤) :
    ∃ X : M.Cell, ((X.1 : M.Covector) : M.FaceLattice) = y := by
  obtain ⟨X, rfl⟩ := WithTop.ne_top_iff_exists.mp h'
  exact ⟨⟨X, bot_lt_iff_ne_bot.mp (WithTop.coe_lt_coe.mp h)⟩, rfl⟩

/-- The nonzero covectors are the elements of an open interval of the big face lattice. -/
noncomputable def cellOrderIso (M : OrientedMatroid E) :
    (Set.univ : Set M.Cell) ≃o Set.Ioo (⊥ : M.FaceLattice) ⊤ :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun X => ⟨((X.1.1 : M.Covector) : M.FaceLattice), Cell.bot_lt_coe X.1, WithTop.coe_lt_top _⟩)
      fun _ _ => WithTop.coe_le_coe) fun ⟨_, h1, h2⟩ =>
    let ⟨X, hX⟩ := exists_coe_cell_eq h1 h2.ne
    ⟨⟨X, Set.mem_univ _⟩, Subtype.ext hX⟩

/-- The proper nonzero faces of a covector are the elements of an open interval of the big face
lattice. -/
noncomputable def cellIioOrderIso (T : M.Cell) :
    Set.Iio T ≃o Set.Ioo (⊥ : M.FaceLattice) ((T.1 : M.Covector) : M.FaceLattice) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun X => ⟨((X.1.1 : M.Covector) : M.FaceLattice), Cell.bot_lt_coe X.1,
      WithTop.coe_lt_coe.mpr X.2⟩)
      fun _ _ => WithTop.coe_le_coe) fun ⟨_, h1, h2⟩ =>
    let ⟨X, hX⟩ := exists_coe_cell_eq h1 h2.ne_top
    ⟨⟨X, WithTop.coe_lt_coe.mp (hX ▸ h2)⟩, Subtype.ext hX⟩

@[simp]
theorem faceRank_bot (M : OrientedMatroid E) : M.faceRank ⊥ = 0 := M.corank_zero

/-- **The sphere of an oriented matroid**: the nonempty chains of nonzero covectors of an oriented
matroid of rank `d + 1` form a combinatorial sphere of dimension `d`. -/
theorem isCombinatorialSphere_cells (hr : M.rank = d + 1) :
    IsCombinatorialSphere (chainComplex (Set.univ : Set M.Cell)) d :=
  isCombinatorialSphere_chainComplex_of_isThinPoset M.isThinPoset_faceLattice
    (by simp [hr]) bot_le M.cellOrderIso
    (isShellable_chainComplex_iff.mpr ((Order.OrderIso.isShellable_orderComplex_iff
      OrderIso.Set.univ).mpr (M.isShellable_orderComplex_cell hr)))

omit [DecidableEq M.Cell] in
/-- **The sphere of an oriented matroid**: the order complex of the poset of the nonzero covectors
of an oriented matroid of rank `d + 1` is homeomorphic to the sphere of dimension `d`. -/
theorem nonempty_homeomorph_sphere (M : OrientedMatroid E) (hr : M.rank = d + 1) :
    Nonempty ((TauCeti.AbstractSimplicialComplex.orderComplex M.Cell).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  refine AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization ?_
  have h := isCombinatorialSphere_cells hr
  convert h using 1
  refine SetLike.ext fun σ => ?_
  rw [mem_chainComplex, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
  simp

/-- **The boundary of a cell is a sphere**: the proper nonzero faces of a covector of corank `d + 2`
form a combinatorial sphere of dimension `d`. -/
theorem isCombinatorialSphere_Iio (T : M.Cell) (hr : M.corank T.1.1 = d + 2) :
    IsCombinatorialSphere (chainComplex (Set.Iio T)) d :=
  isCombinatorialSphere_chainComplex_of_isThinPoset M.isThinPoset_faceLattice
    (y := ((T.1 : M.Covector) : M.FaceLattice))
    (by simp [hr]) bot_le (cellIioOrderIso T)
    (isShellable_chainComplex_iff.mpr (isShellable_orderComplex_Iio T hr))

/-- **The cells are balls**: the nonzero faces of a covector of corank `d + 1` form a combinatorial
ball of dimension `d`. -/
theorem isCombinatorialBall_Iic (T : M.Cell) (hr : M.corank T.1.1 = d + 1) :
    IsCombinatorialBall (chainComplex (Set.Iic T)) d := by
  rcases d with _ | d
  · have h : Set.Iio T = ∅ := Set.eq_empty_of_forall_notMem fun X hX => by
      obtain ⟨h1, h2⟩ := Cell.lt_iff.mp hX
      have h3 := corank_lt T.1.2 h1 h2
      exact X.ne_zero ((corank_eq_zero_iff X.1.2).mp (by omega))
    rw [chainComplex_Iic, h, chainComplex_empty, disjJoin_bot_right, ← simplex_singleton]
    exact isCombinatorialBall_simplex (Finset.card_singleton T)
  · rw [chainComplex_Iic]
    exact IsCombinatorialSphere.disjJoin_point (fun h =>
      lt_irrefl T ((mem_chainComplex.mp h).2.2 (by simp)))
      (isCombinatorialSphere_Iio T hr)

/-- The boundary of the ball formed by the faces of a covector consists of the proper faces. -/
theorem pseudomanifoldBoundary_Iic (T : M.Cell) (hr : M.corank T.1.1 = d + 2) :
    (chainComplex (Set.Iic T)).pseudomanifoldBoundary (d + 1) = chainComplex (Set.Iio T) := by
  rw [chainComplex_Iic]
  exact IsCombinatorialSphere.pseudomanifoldBoundary_disjJoin_point (isCombinatorialSphere_Iio T hr)
    fun h =>
      lt_irrefl T ((mem_chainComplex.mp h).2.2 (by simp))

/-- **Lower sets of topes generate balls.** The faces of the topes in a nonempty proper lower set of
a poset of topes form a combinatorial ball. -/
theorem isCombinatorialBall_facesOf (hr : M.rank = d + 1) (hB : B ∈ M.topes)
    {s : Set (E → SignType)} (hs : M.IsTopeIdeal B s) (hne : s.Nonempty) (hs' : s ≠ M.topes) :
    IsCombinatorialBall (chainComplex (M.facesOf s)) d := by
  have h := shellingExtends_topeIdeal hB (M.isTopeIdeal_empty B) hs (Set.empty_subset _) (by omega)
  rw [facesOf_empty, chainComplex_empty, hr] at h
  have hT0 : ∀ {T}, T ∈ M.topes → T ≠ 0 := fun hT => ne_zero_of_corank (M := M) (by
    have := (mem_topes_iff_corank hT.1).mp hT
    omega)
  have hchain : ∀ {T : E → SignType} (hT : T ∈ M.topes) {S : Set M.Cell},
      ({Cell.mk hT.1 (hT0 hT)} : Finset M.Cell) ∈ chainComplex S ↔ Cell.mk hT.1 (hT0 hT) ∈ S :=
    fun hT S => by simp [mem_chainComplex]
  refine h.isCombinatorialBall (isCombinatorialSphere_cells hr)
    (lt_of_le_of_ne (chainComplex_mono (Set.subset_univ _)) fun h' => hs' ?_) fun h' => ?_
  · refine hs.1.antisymm fun T hT => ?_
    obtain ⟨R, hR, hTR⟩ := (hchain hT).mp (h' ▸ (hchain hT).mpr (Set.mem_univ _))
    have h1 : T = R := Conforms.eq_of_zeros_subset hTR (zeros_eq_of_mem_topes hT (hs.1 hR)).le
    exact h1 ▸ hR
  · obtain ⟨T, hT⟩ := hne
    have h1 := (hchain (hs.1 hT)).mpr
      (show Cell.mk _ _ ∈ M.facesOf s from ⟨T, hT, Conforms.refl T⟩)
    rw [h'] at h1
    exact h1

end OrientedMatroid

end TopComb

module

public import TopComb.OrientedMatroid.InvolutionCircuits
public import TopComb.OrientedMatroid.Pseudosphere
public import TopComb.CellShelling.Pseudomanifolds
public import TopComb.FaceNumbers.SimplicialSphere

/-!
# The arrangement of subspheres of an oriented matroid

Let `M` be an oriented matroid of rank `r` on a finite set. The nonzero covectors are the cells of
a sphere of dimension `r - 1`. The closed side of `e` with the sign `s` consists of the cells with
the value `0` or `s` at `e`. This file places these sides as closed subsets into the standard sphere
`S^{r-1}`, the unit sphere of `ℝ^r`:

* `OrientedMatroid.exists_sides_in_sphere`: there are closed subsets `H e s` of `S^{r-1}` such that
  `S_e = H e 1 ∩ H e (-1)` and `H e 1 ∪ H e (-1) = S^{r-1}`; every intersection `S_A` of the sets
  `S_e`, `e ∈ A`, is homeomorphic to the sphere of dimension `r - rk A - 1`; and if `e` is not in
  the closure of `A`, then `S_A ∩ H e s` is homeomorphic to a ball of the same dimension.
* `InvolutionOrientedMatroid.exists_hemispheres`: the same for the oriented matroids `(E, *, 𝒞)` of
  `TopComb.InvolutionOrientedMatroid`. Moreover the circuits are the minimal sets `A ⊆ E` with
  `A ∩ A* = ∅` whose hemispheres cover the sphere, if the rank is not zero.

This is the combinatorial part of the topological representation theorem of J. Folkman and
J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236. The theorem says in
addition that `S_A ∩ S_e` is embedded in `S_A` as an equator is in the standard sphere. This is not
proved here; the statement on the sides says that both sides are balls.

The combinatorial facts about the cells are `OrientedMatroid.isCombinatorialSphere_vanishingCells`
and `OrientedMatroid.isCombinatorialBall_closedSide`.
-/

@[expose] public section

noncomputable section

namespace TopComb

open SignVector Set Metric

namespace OrientedMatroid

variable {E : Type*} {M : OrientedMatroid E} {A : Set E} {e : E} {Y : E → SignType}

/-! ### Circuits below a sign vector -/

/-- **A circuit or a covector.** Either there is a circuit that conforms to the sign vector `Y`, or
there is a covector with the values `-Y e` at all `e` with `Y e ≠ 0`. -/
theorem exists_circuit_or_covector [Finite E] (M : OrientedMatroid E) (Y : E → SignType) :
    (∃ C ∈ M.circuits, C ≤ₛ Y) ∨ ∃ X ∈ M.covectors, ∀ e, Y e ≠ 0 → X e = -Y e := by
  refine or_iff_not_imp_left.2 fun hcon => ?_
  push Not at hcon
  obtain ⟨Z, hZ, h⟩ := exists_mem_eqOn (L := M.covectors) (X := -Y) M.zero_mem M.comp_mem
    (T := {e | Y e ≠ 0}) (toFinite _) fun f hf _ => by
      rcases M.isSignedCircuitSet_circuits.strongElim.exists_or_exists (σ := Y) (e := f)
        (P := {g | Y g ≠ 0}) (Z := {g | Y g = 0}) hf (fun _ h => h)
        (disjoint_left.2 fun _ h h' => h h') hf with ⟨C, hC, h1, h2, h3⟩ | ⟨X, hX, h1, h2, -⟩
      · refine absurd (fun g hg => ?_) (hcon C hC)
        by_cases h0 : Y g = 0
        · exact absurd (h3 g h0) hg
        · exact (h2 g h0).resolve_left hg
      · refine ⟨-X, M.neg_mem (mem_covectors_iff_forall_circuits.2 hX), by simp [h1], ?_⟩
        intro g hg
        exact (h2 g hg).imp (fun h => by simp [h]) fun h => by simp [h]
  exact ⟨Z, hZ, fun e he => h e he⟩

private theorem sign_aux : ∀ c x : SignType, c ≠ 0 → x = -c → c * x = -1 := by decide

/-- The two cases of `exists_circuit_or_covector` exclude each other. -/
theorem not_covector_of_circuit {C X : E → SignType} (hC : C ∈ M.circuits) (hCY : C ≤ₛ Y)
    (hX : X ∈ M.covectors) (h : ∀ e, Y e ≠ 0 → X e = -Y e) : False := by
  have h1 : ∀ e, C e ≠ 0 → C e * X e = -1 := fun e he => by
    have h2 := hCY e he
    exact sign_aux _ _ he (by rw [h e (h2 ▸ he), h2])
  obtain ⟨e, he⟩ := Function.ne_iff.1 hC.2.1
  obtain ⟨f, hf⟩ := (hC.1 X hX).symm.2 ⟨e, h1 e he⟩
  have hf0 : C f ≠ 0 := by
    rintro h0
    simp [h0] at hf
  rw [h1 f hf0] at hf
  exact absurd hf (by decide)

/-! ### The subsets of the sphere -/

variable [Finite E]

/-- The part of the space of all cells that consists of the chains of cells in `T`. -/
private def cellSpace (T : Set M.Cell) : Set (⊤ : AbstractSimplicialComplex M.Cell).Realization :=
  poly ⊤ (chainComplex T)

omit [Finite E] in
private theorem mem_cellSpace {T : Set M.Cell}
    {p : (⊤ : AbstractSimplicialComplex M.Cell).Realization}
    (hp : p ∈ cellSpace (M := M) univ) : p ∈ cellSpace T ↔ (p.1.support : Set M.Cell) ⊆ T :=
  ⟨fun h => h.2.2, fun h => ⟨hp.1, hp.2.1, h⟩⟩

omit [Finite E] in
private theorem cellSpace_mono {S T : Set M.Cell} (h : S ⊆ T) :
    cellSpace S ⊆ cellSpace T := fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans h⟩

omit [Finite E] in
private theorem isClosed_cellSpace (T : Set M.Cell) : IsClosed (cellSpace T) :=
  Nerve.isClosed_poly_top _

/-- The sphere of a combinatorial sphere of cells, for the dimension `n - 1`; for `n = 0` the set of
cells is empty. -/
private theorem nonempty_homeomorph_vanishingCells (M : OrientedMatroid E) (A : Set E) :
    Nonempty (cellSpace (M.vanishingCells A) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (M.rank - M.rk A))) 1) := by
  classical
  have hle := M.rk_le_rank A
  rcases Nat.eq_zero_or_pos (M.rank - M.rk A) with h0 | hpos
  · have h1 : M.vanishingCells A = ∅ := by
      refine eq_empty_of_forall_notMem fun X hX => ?_
      have hX0 : X.1.1 ≠ 0 := Covector.ne_bot_iff.1 X.2
      have h2 := M.corank_add_rk X.1.1
      have h3 := M.rk_mono (show A ⊆ zeros X.1.1 from hX)
      exact hX0 ((corank_eq_zero_iff X.1.2).1 (by omega))
    have : IsEmpty (cellSpace (M.vanishingCells A)) := by
      rw [h1]
      refine ⟨fun p => ?_⟩
      obtain ⟨v, hv⟩ := p.2.1
      exact p.2.2.2 hv
    rw [h0]
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun x => by
      have := x.2
      rw [mem_sphere, Subsingleton.elim x.1 0, dist_self] at this
      exact zero_ne_one this⟩
    exact ⟨Homeomorph.empty⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hd]
    exact FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
      (isCombinatorialSphere_vanishingCells (A := A) (by omega))

private theorem nonempty_homeomorph_closedSide (he : e ∉ M.toMatroid.closure A) {s : SignType}
    (hs : s ≠ 0) : Nonempty (cellSpace (M.closedSide A e s) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin (M.rank - M.rk A - 1))) 1) := by
  classical
  have hlt : M.rk A < M.rank := by
    obtain ⟨X, hX, hXA⟩ := M.exists_zeros_eq_closure A
    have h1 := M.rk_insert_zeros hX (e := e) (by
      intro h
      exact he (hXA ▸ h))
    rw [hXA, M.rk_closure] at h1
    have h2 := M.rk_le_rank (insert e (M.toMatroid.closure A))
    omega
  exact CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall
    (isCombinatorialBall_closedSide (d := M.rank - M.rk A - 1) (by omega) he hs)

/-- The nonzero covectors that are `0` or `s` at `e`. -/
private def side (M : OrientedMatroid E) (e : E) (s : SignType) : Set M.Cell :=
  {X | X.1.1 e = 0 ∨ X.1.1 e = s}

omit [Finite E] in
/-- A point of the space of the cells lies in a side if and only if the largest cell of its chain
does. -/
private theorem mem_side_iff {p : (⊤ : AbstractSimplicialComplex M.Cell).Realization}
    (hp : p ∈ cellSpace (M := M) univ) : ∃ X : M.Cell, ∀ e s,
      p ∈ cellSpace (M.side e s) ↔ (X.1.1 e = 0 ∨ X.1.1 e = s) := by
  obtain ⟨X, hX, hmax⟩ := p.1.support.exists_maximal hp.1
  refine ⟨X, fun e s => ⟨fun h => (mem_cellSpace hp).1 h hX, fun h => (mem_cellSpace hp).2 ?_⟩⟩
  intro Z hZ
  have hZX : Z ≤ X := (hp.2.1.total hZ hX).elim id fun h => hmax hZ h
  by_cases h0 : Z.1.1 e = 0
  · exact Or.inl h0
  · have h1 : Z.1.1 e = X.1.1 e := (show Z.1.1 ≤ₛ X.1.1 from hZX) e h0
    exact Or.inr (h1.trans (h.resolve_left fun h2 => h0 (h1.trans h2)))

/-- **The arrangement of subspheres of an oriented matroid.** Let `M` be an oriented matroid of
rank `r` on a finite set. There are closed subsets `H e s` of the unit sphere of `ℝ^r`, for `e` and
the signs `s`, with the following properties.

* `H e 1 ∪ H e (-1)` is the sphere.
* For every `A` the intersection of the sets `H e 1 ∩ H e (-1)`, `e ∈ A`, is homeomorphic to the
  unit sphere of `ℝ^{r - rk A}`.
* If `e` is not in the closure of `A`, then the intersection of this subsphere with `H e s`,
  `s ≠ 0`, is homeomorphic to the unit ball of `ℝ^{r - rk A - 1}`.
* If `e` is in the closure of `A`, then the subsphere is contained in all sets `H e s`.
* For every point there is a nonzero covector `X` such that the point lies in `H e s` if and only if
  `X e` is `0` or `s`; and every nonzero covector occurs. -/
theorem exists_sides_in_sphere (M : OrientedMatroid E) :
    ∃ H : E → SignType → Set (sphere (0 : EuclideanSpace ℝ (Fin M.rank)) 1),
      (∀ e s, IsClosed (H e s)) ∧ (∀ e, H e 1 ∪ H e (-1) = univ) ∧
      (∀ A : Set E, Nonempty ((⋂ e ∈ A, H e 1 ∩ H e (-1) : Set _) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (M.rank - M.rk A))) 1)) ∧
      (∀ (A : Set E) (e : E), e ∉ M.toMatroid.closure A → ∀ s ≠ 0,
        Nonempty (((⋂ f ∈ A, H f 1 ∩ H f (-1)) ∩ H e s : Set _) ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin (M.rank - M.rk A - 1))) 1)) ∧
      (∀ (A : Set E), ∀ e ∈ M.toMatroid.closure A, ∀ s,
        (⋂ f ∈ A, H f 1 ∩ H f (-1)) ⊆ H e s) ∧
      (∀ p, ∃ X ∈ M.covectors, X ≠ 0 ∧ ∀ e s, p ∈ H e s ↔ (X e = 0 ∨ X e = s)) ∧
      ∀ X ∈ M.covectors, X ≠ 0 → ∃ p, ∀ e s, p ∈ H e s ↔ (X e = 0 ∨ X e = s) := by
  classical
  obtain ⟨φ⟩ : Nonempty (cellSpace (M := M) univ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin M.rank)) 1) := by
    have h := nonempty_homeomorph_vanishingCells M ∅
    have h1 : M.rk ∅ = 0 := by
      have := M.coe_rk ∅
      simpa using this
    have h2 : M.vanishingCells ∅ = univ := by simp [vanishingCells]
    rwa [h1, h2, Nat.sub_zero] at h
  -- a subset of the sphere for each set of cells
  let F : Set M.Cell → Set (sphere (0 : EuclideanSpace ℝ (Fin M.rank)) 1) := fun T =>
    φ.symm ⁻¹' (Subtype.val ⁻¹' cellSpace T)
  have hF : ∀ T, Nonempty (F T ≃ₜ cellSpace T) := fun T => by
    have e1 : F T ≃ₜ (Subtype.val ⁻¹' cellSpace T : Set (cellSpace (M := M) univ)) :=
      φ.symm.subtype fun _ => Iff.rfl
    have e2 : (Subtype.val ⁻¹' cellSpace T : Set (cellSpace (M := M) univ)) ≃ₜ cellSpace T :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, cellSpace_mono (subset_univ T) x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨e1.trans e2⟩
  have hinter : ∀ A : Set E, (⋂ e ∈ A, F (M.side e 1) ∩ F (M.side e (-1))) =
      F (M.vanishingCells A) := by
    intro A
    ext q
    have hq := (φ.symm q).2
    simp only [F, mem_iInter, mem_inter_iff, mem_preimage, mem_cellSpace hq]
    constructor
    · intro h X hX f hf
      obtain ⟨h1, h2⟩ := h f hf
      have h1 : X.1.1 f = 0 ∨ X.1.1 f = 1 := h1 hX
      have h2 : X.1.1 f = 0 ∨ X.1.1 f = -1 := h2 hX
      generalize X.1.1 f = a at h1 h2 ⊢
      revert a
      decide
    · exact fun h f hf => ⟨fun X hX => Or.inl (h hX f hf), fun X hX => Or.inl (h hX f hf)⟩
  refine ⟨fun e s => F (M.side e s), fun e s => ?_, fun e => ?_, fun A => ?_, fun A e he s hs => ?_,
    fun A e he s => ?_, fun p => ?_, fun X hX hX0 => ?_⟩
  · exact ((isClosed_cellSpace _).preimage continuous_subtype_val).preimage φ.symm.continuous
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨X, hX⟩ := mem_side_iff (φ.symm q).2
    refine (?_ : X.1.1 e = 0 ∨ X.1.1 e = 1 ∨ X.1.1 e = -1).elim (fun h => Or.inl ?_) fun h =>
      h.imp (fun h => ?_) fun h => ?_
    · generalize X.1.1 e = a
      revert a
      decide
    · exact (hX e 1).2 (Or.inl h)
    · exact (hX e 1).2 (Or.inr h)
    · exact (hX e (-1)).2 (Or.inr h)
  · rw [hinter]
    exact ⟨(hF _).some.trans (nonempty_homeomorph_vanishingCells M A).some⟩
  · have h1 : (⋂ f ∈ A, F (M.side f 1) ∩ F (M.side f (-1))) ∩ F (M.side e s) =
        F (M.closedSide A e s) := by
      rw [hinter]
      ext q
      have hq := (φ.symm q).2
      simp only [F, mem_inter_iff, mem_preimage, mem_cellSpace hq]
      exact ⟨fun h X hX => ⟨h.1 hX, h.2 hX⟩, fun h => ⟨fun X hX => (h hX).1, fun X hX => (h hX).2⟩⟩
    rw [h1]
    exact ⟨(hF _).some.trans (nonempty_homeomorph_closedSide he hs).some⟩
  · rw [hinter]
    refine preimage_mono (preimage_mono (cellSpace_mono fun X hX => ?_))
    exact Or.inl (mem_closure_toMatroid.1 he X.1.1 X.1.2 hX)
  · obtain ⟨X, hX⟩ := mem_side_iff (φ.symm p).2
    exact ⟨X.1.1, X.1.2, Covector.ne_bot_iff.1 X.2, hX⟩
  · let v : M.Cell := Cell.mk hX hX0
    let x : (⊤ : AbstractSimplicialComplex M.Cell).Realization :=
      AbstractSimplicialComplex.vertex ⊤ v
    have hs : x.1.support = {v} := AbstractSimplicialComplex.support_vertex _ _
    have hx : x ∈ cellSpace (M := M) univ := by
      refine ⟨by rw [hs]; exact Finset.singleton_nonempty v, ?_, subset_univ _⟩
      rw [hs, Finset.coe_singleton]
      exact IsChain.singleton
    refine ⟨φ ⟨x, hx⟩, fun e s => ?_⟩
    simp only [F, mem_preimage, Homeomorph.symm_apply_apply, mem_cellSpace hx, hs,
      Finset.coe_singleton, singleton_subset_iff]
    rfl

end OrientedMatroid

/-! ### Oriented matroids with an involution -/

namespace InvolutionOrientedMatroid

variable {E : Type*} [Finite E] (O : InvolutionOrientedMatroid E)

private theorem sgn_aux : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide

private theorem cover_aux : ∀ a s : SignType, s ≠ 0 → (¬(a = 0 ∨ a = s) ↔ a = -s) := by decide

private theorem sgn_aux₂ : ∀ a s : SignType, a ≠ 0 → s ≠ 0 → a = s ∨ a = -s := by decide

/-- **The arrangement of hemispheres of an oriented matroid** `(E, *, 𝒞)` of rank `r`. There are
closed subsets `H x` of the unit sphere of `ℝ^r`, for `x ∈ E`, with the following properties, where
`S_A` is the intersection of the sets `H x ∩ H x*`, `x ∈ A`, and `Ā` is the set of the pairs
`{x, x*}` of the elements of `A`.

* `H x ∪ H x*` is the sphere.
* `S_A` is homeomorphic to the unit sphere of `ℝ^{r - rk Ā}`.
* If `x̄` is not in the closure of `Ā`, then `S_A ∩ H x` is homeomorphic to the unit ball of
  `ℝ^{r - rk Ā - 1}`. Moreover `S_A ⊆ H x` if and only if `x̄` is in the closure of `Ā`.
* If `r ≠ 0`, then the circuits are the minimal sets `A ⊆ E` with `A ∩ A* = ∅` such that the sets
  `H x`, `x ∈ A`, cover the sphere. -/
theorem exists_hemispheres : ∃ H : E → Set (sphere (0 : EuclideanSpace ℝ (Fin O.rank)) 1),
    (∀ x, IsClosed (H x)) ∧ (∀ x, H x ∪ H (O.star x) = univ) ∧
    (∀ A : Set E, Nonempty ((⋂ x ∈ A, H x ∩ H (O.star x) : Set _) ≃ₜ
      sphere (0 : EuclideanSpace ℝ
        (Fin (O.rank - O.toOrientedMatroid.rk (O.pair '' A)))) 1)) ∧
    (∀ (A : Set E) (x : E), O.pair x ∉ O.underlying.closure (O.pair '' A) →
      Nonempty (((⋂ y ∈ A, H y ∩ H (O.star y)) ∩ H x : Set _) ≃ₜ
        closedBall (0 : EuclideanSpace ℝ
          (Fin (O.rank - O.toOrientedMatroid.rk (O.pair '' A) - 1))) 1)) ∧
    (∀ (A : Set E) (x : E), (⋂ y ∈ A, H y ∩ H (O.star y)) ⊆ H x ↔
      O.pair x ∈ O.underlying.closure (O.pair '' A)) ∧
    (O.rank ≠ 0 → ∀ C : Set E,
      C ∈ O.circuits ↔ Minimal (fun A => A ∩ O.star '' A = ∅ ∧ ⋃ x ∈ A, H x = univ) C) := by
  unfold rank
  obtain ⟨H, h1, h2, h3, h4, h5, h6, h7⟩ := O.toOrientedMatroid.exists_sides_in_sphere
  have hS : ∀ x, H (O.pair x) (O.sgn x) ∩ H (O.pair (O.star x)) (O.sgn (O.star x)) =
      H (O.pair x) 1 ∩ H (O.pair x) (-1) := by
    intro x
    rw [O.pair_star, O.sgn_star]
    rcases sgn_aux _ (O.sgn_ne_zero x) with h | h
    · rw [h]
    · rw [h, neg_neg, inter_comm]
  have hSA : ∀ A : Set E, (⋂ x ∈ A, H (O.pair x) (O.sgn x) ∩ H (O.pair (O.star x))
      (O.sgn (O.star x))) = ⋂ e ∈ O.pair '' A, H e 1 ∩ H e (-1) := by
    intro A
    rw [biInter_image]
    exact iInter₂_congr fun x _ => hS x
  refine ⟨fun x => H (O.pair x) (O.sgn x), fun x => h1 _ _, fun x => ?_, fun A => ?_,
    fun A x hx => ?_, fun A x => ?_, fun hr C => ?_⟩ <;> beta_reduce
  · rw [O.pair_star, O.sgn_star]
    rcases sgn_aux _ (O.sgn_ne_zero x) with h | h
    · rw [h, h2]
    · rw [h, neg_neg, union_comm, h2]
  · rw [hSA]
    exact h3 _
  · rw [hSA]
    exact h4 _ _ hx _ (O.sgn_ne_zero x)
  · rw [hSA]
    refine ⟨fun h => OrientedMatroid.mem_closure_toMatroid.2 fun X hX h0 => ?_,
      fun hx => h5 _ _ hx _⟩
    by_contra hXx
    -- one of the covectors `X` and `-X` gives a point of `S_A` outside `H x`
    obtain ⟨Z, hZ, hZ0, hZx⟩ : ∃ Z ∈ O.toOrientedMatroid.covectors,
        (∀ e ∈ O.pair '' A, Z e = 0) ∧ Z (O.pair x) = -O.sgn x := by
      rcases sgn_aux₂ _ _ hXx (O.sgn_ne_zero x) with h | h
      · exact ⟨-X, O.toOrientedMatroid.neg_mem hX, fun e he => by
          rw [Pi.neg_apply, h0 e he]; decide, by rw [Pi.neg_apply, h]⟩
      · exact ⟨X, hX, h0, h⟩
    obtain ⟨p, hp⟩ := h7 Z hZ fun h => (cover_aux _ _ (O.sgn_ne_zero x)).2 hZx
      (Or.inl (by rw [h, Pi.zero_apply]))
    refine (cover_aux _ _ (O.sgn_ne_zero x)).2 hZx ((hp _ _).1 (h ?_))
    exact mem_iInter₂.2 fun e he => ⟨(hp _ _).2 (Or.inl (hZ0 e he)), (hp _ _).2 (Or.inl (hZ0 e he))⟩
  · -- the hemispheres of `A` cover the sphere if and only if `A` contains a circuit
    have key : ∀ A : Set E, A ∩ O.star '' A = ∅ →
        ((⋃ x ∈ A, H (O.pair x) (O.sgn x)) = univ ↔ ∃ D ∈ O.circuits, D ⊆ A) := by
      intro A hA
      obtain ⟨Y, rfl⟩ := O.exists_toSet_eq hA
      have hcov : (∃ X ∈ O.toOrientedMatroid.covectors, X ≠ 0 ∧ ∀ e, Y e ≠ 0 → X e = -Y e) ↔
          (⋃ x ∈ O.toSet Y, H (O.pair x) (O.sgn x)) ≠ univ := by
        rw [Ne, eq_univ_iff_forall, not_forall]
        constructor
        · rintro ⟨X, hX, hX0, h⟩
          obtain ⟨p, hp⟩ := h7 X hX hX0
          refine ⟨p, fun hpU => ?_⟩
          obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hpU
          have hx' : Y (O.pair x) = O.sgn x := hx
          refine (cover_aux _ _ (O.sgn_ne_zero x)).2 ?_ ((hp _ _).1 hpx)
          rw [← hx']
          exact h _ (hx' ▸ O.sgn_ne_zero x)
        · rintro ⟨p, hp⟩
          obtain ⟨X, hX, hX0, h⟩ := h6 p
          refine ⟨X, hX, hX0, fun e he => ?_⟩
          have he' : e ∈ (zeros Y)ᶜ := he
          rw [← O.pair_image_toSet] at he'
          obtain ⟨x, hx, rfl⟩ := he'
          rw [O.mem_toSet.1 hx]
          exact (cover_aux _ _ (O.sgn_ne_zero x)).1 fun h' =>
            hp (mem_iUnion₂.2 ⟨x, hx, (h _ _).2 h'⟩)
      have hconf : ∀ X : O.Pair → SignType, X ≤ₛ Y ↔ O.toSet X ⊆ O.toSet Y := by
        intro X
        constructor
        · intro h x hx
          have hx' : X (O.pair x) = O.sgn x := hx
          exact (h _ (hx' ▸ O.sgn_ne_zero x)).symm.trans hx'
        · intro h e he
          have he' : e ∈ (zeros X)ᶜ := he
          rw [← O.pair_image_toSet] at he'
          obtain ⟨x, hx, rfl⟩ := he'
          exact (O.mem_toSet.1 hx).trans (O.mem_toSet.1 (h hx)).symm
      constructor
      · intro hU
        rcases O.toOrientedMatroid.exists_circuit_or_covector Y with ⟨D, hD, hDY⟩ | ⟨X, hX, h⟩
        · exact ⟨_, O.mem_circuits_toOrientedMatroid.1 hD, (hconf D).1 hDY⟩
        · refine absurd hU (hcov.1 ?_)
          by_cases hX0 : X = 0
          · -- then `Y = 0`, and every nonzero covector does it
            obtain ⟨Z, hZ, hZ0⟩ := O.toOrientedMatroid.exists_zeros_eq_closure ∅
            have hZne : Z ≠ 0 := by
              rintro rfl
              have h8 := O.toOrientedMatroid.corank_add_rk 0
              rw [OrientedMatroid.corank_zero, hZ0, OrientedMatroid.rk_closure, zero_add] at h8
              have h9 := O.toOrientedMatroid.coe_rk ∅
              rw [Matroid.eRk_empty] at h9
              exact hr (h8.symm.trans (by exact_mod_cast h9))
            refine ⟨Z, hZ, hZne, fun e he => absurd ?_ he⟩
            by_contra hY
            have := h e hY
            rw [hX0, Pi.zero_apply] at this
            generalize Y e = a at hY this
            revert a
            decide
          · exact ⟨X, hX, hX0, h⟩
      · rintro ⟨D, hD, hDY⟩
        by_contra hU
        obtain ⟨X, hX, -, h⟩ := hcov.2 hU
        obtain ⟨Z, hZ, rfl⟩ := O.exists_signedCircuit hD
        exact OrientedMatroid.not_covector_of_circuit (O.mem_circuits_toOrientedMatroid.2 hZ)
          ((hconf Z).2 hDY) hX h
    constructor
    · intro hC
      have hC0 := O.inter_star C hC
      refine ⟨⟨hC0, (key C hC0).2 ⟨C, hC, subset_rfl⟩⟩, ?_⟩
      rintro A ⟨hA, hAU⟩ hAC
      obtain ⟨D, hD, hDA⟩ := (key A hA).1 hAU
      have : D = C := by
        by_contra hne
        exact O.clutter D hD C hC hne (hDA.trans hAC)
      exact this ▸ hDA
    · rintro ⟨⟨hC0, hCU⟩, hmin⟩
      obtain ⟨D, hD, hDC⟩ := (key C hC0).1 hCU
      have hD0 := O.inter_star D hD
      have h := hmin ⟨hD0, (key D hD0).2 ⟨D, hD, subset_rfl⟩⟩ hDC
      rwa [← subset_antisymm hDC h]

end InvolutionOrientedMatroid

end TopComb

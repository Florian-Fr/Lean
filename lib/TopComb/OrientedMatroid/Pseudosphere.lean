module

public import TopComb.OrientedMatroid.Sphere
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall

/-!
# The arrangement of pseudospheres of an oriented matroid

Let `M` be an oriented matroid of rank `r` on a finite set `E`. In the sphere of the nonzero
covectors every element `e` that is not a loop determines the subcomplex `S e` of the covectors `X`
with `X e = 0`, and its two closed sides, the subcomplexes of the covectors with `X e ∈ {0, 1}` and
with `X e ∈ {0, -1}`. These subcomplexes have the properties of an arrangement of pseudospheres:

* for `A ⊆ E` the intersection of the `S e` with `e ∈ A` is a sphere of dimension `r - 1 - rk A`
  (`OrientedMatroid.isCombinatorialSphere_vanishingCells`);
* if `e` is not in the closure of `A`, then the closed sides of `e` in this sphere are balls of the
  same dimension (`OrientedMatroid.isCombinatorialBall_closedSide`), they have the common boundary
  `S (A ∪ {e})` (`OrientedMatroid.pseudomanifoldBoundary_closedSide`), which is their intersection
  (`OrientedMatroid.chainComplex_closedSide_inf`), and their union is the whole sphere
  (`OrientedMatroid.chainComplex_closedSide_sup`).

This is the part of the topological representation theorem of Folkman and Lawrence that constructs
an arrangement from an oriented matroid; the covectors of `M` are the sign vectors of the cells, by
construction.

More generally, every intersection of closed sides that contains a tope is a ball
(`OrientedMatroid.isCombinatorialBall_halfspaces`).

## References

* J. Folkman, J. Lawrence, *Oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex

namespace TopComb

namespace OrientedMatroid

open SignVector

variable {E : Type*} {M : OrientedMatroid E} {X T B : E → SignType} {A : Set E} {e : E} {d : ℕ}

/-! ### Covectors that vanish on a set -/

/-- The nonzero covectors that vanish on `A`. -/
def vanishingCells (M : OrientedMatroid E) (A : Set E) : Set M.Cell := {X | ∀ f ∈ A, X.1.1 f = 0}

/-- The nonzero covectors that vanish on `A` and are `0` or `s` at `e`. -/
def closedSide (M : OrientedMatroid E) (A : Set E) (e : E) (s : SignType) : Set M.Cell :=
  {X | (∀ f ∈ A, X.1.1 f = 0) ∧ (X.1.1 e = 0 ∨ X.1.1 e = s)}

/-- The nonzero covectors of `M.loopContract A` are nonzero covectors of `M`. -/
def loopContractCell (M : OrientedMatroid E) (A : Set E) : (M.loopContract A).Cell ↪o M.Cell :=
  OrderEmbedding.ofMapLEIff (fun X => Cell.mk X.1.2.1 X.ne_zero) fun _ _ => Iff.rfl

@[simp]
theorem loopContractCell_coe (A : Set E) (X : (M.loopContract A).Cell) :
    (M.loopContractCell A X).1.1 = X.1.1 := rfl

theorem image_loopContractCell (A : Set E) (p : (E → SignType) → Prop) :
    M.loopContractCell A '' {X | p X.1.1} = {X | (∀ f ∈ A, X.1.1 f = 0) ∧ p X.1.1} := by
  ext X
  constructor
  · rintro ⟨X, h, rfl⟩
    exact ⟨X.1.2.2, h⟩
  · exact fun ⟨h, h'⟩ => ⟨Cell.mk (M := M.loopContract A) ⟨X.1.2, h⟩ X.ne_zero, h', rfl⟩

section Finite

variable [Finite E]

/-- The corank of a covector is the same in `M.loopContract A` and in `M`. -/
theorem corank_loopContract (hX : X ∈ (M.loopContract A).covectors) :
    (M.loopContract A).corank X = M.corank X := by
  induction h : M.corank X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases h0 : X = 0
    · rw [← h, h0, corank_zero, corank_zero]
    · have hlt : (⊥ : M.Covector) < ⟨X, hX.1⟩ := bot_lt_iff_ne_bot.mpr (Covector.ne_bot_iff.mpr h0)
      obtain ⟨Y, -, hYX⟩ := exists_le_covBy_of_lt hlt
      have hr : M.corank X = M.corank Y.1 + 1 := corank_eq_of_covBy hYX
      have hY : Y.1 ∈ (M.loopContract A).covectors :=
        ⟨Y.2, fun f hf => Conforms.zeros_subset hYX.le (hX.2 f hf)⟩
      have h1 := ih _ (by omega) hY rfl
      have hYX' : (⟨Y.1, hY⟩ : (M.loopContract A).Covector) ⋖ ⟨X, hX⟩ :=
        ⟨hYX.1, fun {Z} h1 h2 => hYX.2 (c := ⟨Z.1, Z.2.1⟩) h1 h2⟩
      have h2 : (M.loopContract A).corank X = (M.loopContract A).corank Y.1 + 1 :=
        corank_eq_of_covBy hYX'
      omega

/-- The rank of the contraction. -/
theorem rank_loopContract (M : OrientedMatroid E) (A : Set E) :
    (M.loopContract A).rank + M.rk A = M.rank := by
  obtain ⟨T, hT⟩ := (M.loopContract A).topes_nonempty
  obtain ⟨Y, hY, hYz⟩ := M.exists_zeros_eq_closure A
  have hA : A ⊆ M.toMatroid.closure A := M.toMatroid.subset_closure _ (Set.subset_univ _)
  have h1 : zeros T = M.toMatroid.closure A := by
    refine ((hT.2 Y ⟨hY, fun f hf => (hYz ▸ hA hf : f ∈ zeros Y)⟩).trans hYz.le).antisymm
      fun f hf => ?_
    exact mem_closure_toMatroid.mp hf T hT.1.1 hT.1.2
  rw [← (mem_topes_iff_corank hT.1).mp hT, corank_loopContract hT.1, ← M.rk_closure A, ← h1,
    corank_add_rk]

theorem rk_singleton (he : ¬M.toMatroid.IsLoop e) : M.rk {e} = 1 := by
  have h : M.toMatroid.IsNonloop e := (Matroid.not_isLoop_iff (Set.mem_univ e)).mp he
  rw [rk, h.eRk_eq, ENat.toNat_one]

theorem not_isLoop_loopContract (he : e ∉ M.toMatroid.closure A) :
    ¬(M.loopContract A).toMatroid.IsLoop e := by
  rw [mem_closure_toMatroid] at he
  push Not at he
  obtain ⟨X, hX, h1, h2⟩ := he
  exact fun h => h2 (isLoop_toMatroid_iff.mp h X ⟨hX, h1⟩)

/-! ### Halfspaces -/

omit [Finite E] in
/-- The topes that agree with `B` on `A` form a lower set in the poset of topes with base `B`. -/
theorem isTopeIdeal_halfspaces (hB : B ∈ M.topes) (A : Set E) :
    M.IsTopeIdeal B {T | T ∈ M.topes ∧ ∀ f ∈ A, T f = B f} := by
  refine ⟨fun _ h => h.1, fun T hT R hR h => ⟨hR, fun f hf => ?_⟩⟩
  by_cases h0 : B f = 0
  · exact ((zeros_eq_of_mem_topes hB hR).le h0 : R f = 0).trans h0.symm
  · have h1 : f ∉ sep B T := fun h' => by
      have h2 := h'.2
      rw [hT.2 f hf] at h2
      exact Set.notMem_empty f (sep_self B ▸ ⟨h0, h2⟩)
    exact (eq_of_notMem_sep (fun h' => h1 (h h')) h0
      fun h' => h0 ((zeros_eq_of_mem_topes hB hR).ge h')).symm

omit [Finite E] in
/-- The faces of the topes that agree with `B` on `A`. -/
theorem facesOf_halfspaces (hB : B ∈ M.topes) (A : Set E) :
    M.facesOf {T | T ∈ M.topes ∧ ∀ f ∈ A, T f = B f} =
      {X | ∀ f ∈ A, X.1.1 f = 0 ∨ X.1.1 f = B f} := by
  ext X
  constructor
  · rintro ⟨T, ⟨-, hT⟩, hXT⟩ f hf
    exact or_iff_not_imp_left.mpr fun h => (hXT f h).trans (hT f hf)
  · refine fun h => ⟨X.1.1 ∘ₛ B, ⟨comp_mem_topes X.1.2 hB, fun f hf => ?_⟩, conforms_comp _ _⟩
    by_cases h0 : X.1.1 f = 0
    · exact comp_of_eq_zero h0
    · exact (comp_of_ne_zero h0).trans ((h f hf).resolve_left h0)

/-- **Intersections of halfspaces are balls.** Let `M` have rank `d + 1`, let `B` be a tope, and let
`A` contain an element that is not a loop. The nonzero covectors that conform to `B` on `A` form a
combinatorial ball of dimension `d`. -/
theorem isCombinatorialBall_halfspaces [DecidableEq M.Cell] (hr : M.rank = d + 1)
    (hB : B ∈ M.topes) (he : e ∈ A) (heB : B e ≠ 0) :
    IsCombinatorialBall (chainComplex {X : M.Cell | ∀ f ∈ A, X.1.1 f = 0 ∨ X.1.1 f = B f}) d := by
  rw [← facesOf_halfspaces hB]
  refine isCombinatorialBall_facesOf hr hB (isTopeIdeal_halfspaces hB A) ⟨B, hB, fun _ _ => rfl⟩
    fun h => ?_
  have h1 : -B ∈ {T | T ∈ M.topes ∧ ∀ f ∈ A, T f = B f} := h.ge (neg_mem_topes hB)
  exact aux _ heB (h1.2 e he)
where
  aux : ∀ a : SignType, a ≠ 0 → -a ≠ a := by decide

private theorem eq_or_eq_neg : ∀ a s : SignType, a ≠ 0 → s ≠ 0 → a = s ∨ -a = s := by decide

/-- If `e` is not a loop, then there is a tope with a given sign at `e`. -/
theorem exists_tope_apply_eq (he : ¬M.toMatroid.IsLoop e) {s : SignType} (hs : s ≠ 0) :
    ∃ B ∈ M.topes, B e = s := by
  rw [isLoop_toMatroid_iff] at he
  push Not at he
  obtain ⟨X, hX, h0⟩ := he
  obtain ⟨T, hT, hXT⟩ := exists_tope_ge hX
  have hT0 : T e ≠ 0 := hXT e h0 ▸ h0
  rcases eq_or_eq_neg (T e) s hT0 hs with h | h
  exacts [⟨T, hT, h⟩, ⟨-T, neg_mem_topes hT, h⟩]

/-! ### Pseudospheres and their sides -/

omit [Finite E] in
private theorem vanishingCells_eq (M : OrientedMatroid E) (A : Set E) :
    M.vanishingCells A = M.loopContractCell A '' Set.univ := by
  have h := M.image_loopContractCell A fun _ => True
  simp only [and_true] at h
  exact h.symm

omit [Finite E] in
private theorem closedSide_eq (M : OrientedMatroid E) (A : Set E) (e : E) (s : SignType) :
    M.closedSide A e s = M.loopContractCell A '' {X | X.1.1 e = 0 ∨ X.1.1 e = s} :=
  (M.image_loopContractCell A fun X => X e = 0 ∨ X e = s).symm

variable [DecidableEq M.Cell]

/-- **Intersections of pseudospheres are spheres**: if the rank of `M` is `rk A + d + 1`, then the
nonzero covectors that vanish on `A` form a combinatorial sphere of dimension `d`. -/
theorem isCombinatorialSphere_vanishingCells (hr : M.rank = M.rk A + d + 1) :
    IsCombinatorialSphere (chainComplex (M.vanishingCells A)) d := by
  classical
  have h1 := M.rank_loopContract A
  rw [vanishingCells_eq, ← map_chainComplex]
  exact (isCombinatorialSphere_cells (by omega)).map _ (M.loopContractCell A).injective

/-- **The sides of a pseudosphere are balls**: let the rank of `M` be `rk A + d + 1`, let `e` be
not in the closure of `A`, and let `s` be a sign. The nonzero covectors that vanish on `A` and are
`0` or `s` at `e` form a combinatorial ball of dimension `d`. -/
theorem isCombinatorialBall_closedSide (hr : M.rank = M.rk A + d + 1)
    (he : e ∉ M.toMatroid.closure A) {s : SignType} (hs : s ≠ 0) :
    IsCombinatorialBall (chainComplex (M.closedSide A e s)) d := by
  classical
  have h1 := M.rank_loopContract A
  obtain ⟨B, hB, rfl⟩ := exists_tope_apply_eq (not_isLoop_loopContract he) hs
  rw [closedSide_eq, ← map_chainComplex]
  have h2 := isCombinatorialBall_halfspaces (d := d) (by omega) hB (Set.mem_singleton e) hs
  simp only [Set.mem_singleton_iff, forall_eq] at h2
  exact h2.map _ (M.loopContractCell A).injective

omit [Finite E] [DecidableEq M.Cell] in
/-- The two closed sides of a pseudosphere cover the sphere. -/
theorem chainComplex_closedSide_sup (M : OrientedMatroid E) (A : Set E) (e : E) :
    chainComplex (M.closedSide A e 1) ⊔ chainComplex (M.closedSide A e (-1)) =
      chainComplex (M.vanishingCells A) := by
  refine le_antisymm (sup_le (chainComplex_mono fun _ h => h.1) (chainComplex_mono fun _ h => h.1))
    fun σ ⟨h1, h2, h3⟩ => ?_
  obtain ⟨X, hX, hmax⟩ := σ.exists_maximal h1
  have hle : ∀ Y ∈ σ, Y.1.1 ≤ₛ X.1.1 := fun Y hY =>
    (h2.total hY hX).elim id fun h => hmax hY h
  have key : ∀ s, (X.1.1 e = 0 ∨ X.1.1 e = s) → σ ∈ chainComplex (M.closedSide A e s) :=
    fun s hs => ⟨h1, h2, fun Y hY => ⟨h3 hY, or_iff_not_imp_left.mpr fun h => by
      have h4 := hle Y hY e h
      exact h4.trans (hs.resolve_left (h4 ▸ h))⟩⟩
  rcases aux (X.1.1 e) with h | h
  exacts [Or.inl (key 1 h), Or.inr (key (-1) h)]
where
  aux : ∀ a : SignType, (a = 0 ∨ a = 1) ∨ (a = 0 ∨ a = -1) := by decide

omit [Finite E] [DecidableEq M.Cell] in
/-- The two closed sides of a pseudosphere meet in the pseudosphere. -/
theorem chainComplex_closedSide_inf (M : OrientedMatroid E) (A : Set E) (e : E) :
    chainComplex (M.closedSide A e 1) ⊓ chainComplex (M.closedSide A e (-1)) =
      chainComplex (M.vanishingCells (insert e A)) := by
  refine le_antisymm (fun σ h => ?_) (le_inf (chainComplex_mono fun X h => ?_)
    (chainComplex_mono fun X h => ?_))
  · obtain ⟨⟨h1, h2, h3⟩, -, -, h4⟩ := mem_inf.mp h
    refine ⟨h1, h2, fun X hX => Set.forall_mem_insert.mpr ⟨?_, (h3 hX).1⟩⟩
    exact aux _ (h3 hX).2 (h4 hX).2
  all_goals
    obtain ⟨h1, h2⟩ := Set.forall_mem_insert.mp h
    exact ⟨h2, Or.inl h1⟩
where
  aux : ∀ a : SignType, (a = 0 ∨ a = 1) → (a = 0 ∨ a = -1) → a = 0 := by decide

/-- **The boundary of a side of a pseudosphere is the pseudosphere.** -/
theorem pseudomanifoldBoundary_closedSide (hr : M.rank = M.rk A + d + 2)
    (he : e ∉ M.toMatroid.closure A) {s : SignType} (hs : s ≠ 0) :
    (chainComplex (M.closedSide A e s)).pseudomanifoldBoundary (d + 1) =
      chainComplex (M.vanishingCells (insert e A)) := by
  have hball := isCombinatorialBall_closedSide (d := d + 1) (by omega) he hs
  have hS := isCombinatorialSphere_vanishingCells (M := M) (A := A) (d := d + 1) (by omega)
  have hrk : M.rk (insert e A) = M.rk A + 1 := by
    have h1 := M.toMatroid.eRk_insert_eq_add_one (e := e) (X := A) ⟨Set.mem_univ e, he⟩
    rw [← coe_rk, ← coe_rk] at h1
    exact_mod_cast h1
  have hS' := isCombinatorialSphere_vanishingCells (M := M) (A := insert e A) (d := d) (by omega)
  refine (eq_of_le_of_isCombinatorialSphere ?_ hS'
    (IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hball (by omega))).symm
  rw [← inf_eraseFacets_eq_pseudomanifoldBoundary (by omega) hS hball.isCombinatorialManifold
    (chainComplex_mono fun _ h => h.1)]
  refine le_inf (fun σ ⟨h1, h2, h3⟩ => ?_) (chainComplex_mono fun X h => ?_)
  swap
  · obtain ⟨h1, h2⟩ := Set.forall_mem_insert.mp h
    exact ⟨h2, Or.inl h1⟩
  -- a chain of covectors that vanish at `e` can be extended by a covector on the other side
  obtain ⟨X, hX, hmax⟩ := σ.exists_maximal h1
  have hle : ∀ Y ∈ σ, Y ≤ X := fun Y hY => (h2.total hY hX).elim id fun h => hmax hY h
  obtain ⟨hXe, hXA⟩ := Set.forall_mem_insert.mp (h3 hX)
  obtain ⟨B, hB, hBe⟩ := exists_tope_apply_eq (not_isLoop_loopContract he) (neg_ne hs)
  let T : M.Cell := Cell.mk (M.comp_mem X.1.2 hB.1.1) fun h => X.ne_zero (by
    funext f
    exact (comp_eq_zero_iff.mp (congrFun h f)).1)
  have hTX : X ≤ T := conforms_comp _ _
  have hT : insert T σ ∈ chainComplex (M.vanishingCells A) := by
    refine ⟨by simp, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact h2.insert fun Y hY _ => Or.inr ((hle Y hY).trans hTX)
    · rw [Finset.coe_insert]
      refine Set.insert_subset (fun f hf => comp_eq_zero_iff.mpr ⟨hXA f hf, hB.1.2 f hf⟩)
        fun Y hY => (Set.forall_mem_insert.mp (h3 hY)).2
  obtain ⟨F, hF, hTF, hFc⟩ := hS.isPure.exists_coface hT
  refine mem_sdiffFacets_iff.mpr ⟨h1, F, hF, hFc, fun hF' => ?_,
    (Finset.subset_insert T σ).trans hTF⟩
  have h4 := ((mem_chainComplex.mp hF').2.2 (hTF (Finset.mem_insert_self T σ))).2
  have h5 : T.1.1 e = -s := (comp_of_eq_zero hXe).trans hBe
  rw [h5] at h4
  exact aux s hs h4
where
  neg_ne : ∀ {s : SignType}, s ≠ 0 → -s ≠ 0 := by decide
  aux : ∀ s : SignType, s ≠ 0 → ¬(-s = 0 ∨ -s = s) := by decide

end Finite

end OrientedMatroid

end TopComb

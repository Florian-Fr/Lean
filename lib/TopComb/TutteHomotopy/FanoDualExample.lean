module

public import TopComb.TutteHomotopy.PointTheorem

/-!
# The Tutte graph of the dual of the Fano matroid

For the dual of the Fano matroid and the point `0`, the triangles and squares of corank at most
three do not suffice for the homotopy theorem: there are two walks of length two with the same ends
that are not homotopic. The proof uses a function on the edges with values in `ZMod 2` whose sum
vanishes on the boundaries of these cells.

* `TopComb.TutteHomotopy.edgeSum_eq_of_homotopic`: sums over the edges of a walk are invariant under
  homotopies.
* `TopComb.TutteHomotopy.exists_not_homotopic_fano_dual`: the two walks.
-/

@[expose] public section

open Set SimpleGraph Matroid TopComb.PolygonComplexes TopComb.MatroidGeometry

namespace TopComb.TutteHomotopy

/-! ### Sums over the edges of a walk -/

section EdgeSum

variable {V : Type*} {G : SimpleGraph V} (g : Sym2 V → ZMod 2)

/-- The sum of a function over the edges of a walk. -/
def edgeSum {u v : V} (p : G.Walk u v) : ZMod 2 := (p.edges.map g).sum

theorem edgeSum_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    edgeSum g (p.append q) = edgeSum g p + edgeSum g q := by
  simp [edgeSum, Walk.edges_append]

/-- Two cycles with the same edges have the same sum. -/
theorem edgeSum_eq_of_isCycle {u v : V} {p : G.Walk u u} {q : G.Walk v v} (hp : p.IsCycle)
    (hq : q.IsCycle) (h : p.toSubgraph = q.toSubgraph) : edgeSum g p = edgeSum g q := by
  classical
  unfold edgeSum
  rw [← List.sum_toFinset _ hp.edges_nodup, ← List.sum_toFinset _ hq.edges_nodup]
  congr 1
  ext e
  rw [List.mem_toFinset, List.mem_toFinset, ← Walk.mem_edges_toSubgraph, h,
    Walk.mem_edges_toSubgraph]

/-- **Sums over the edges are invariant under homotopies** if they vanish on the boundaries of the
cells. -/
theorem edgeSum_eq_of_homotopic {𝒞 : Set G.Subgraph}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.toSubgraph = C ∧ edgeSum g w = 0)
    {u v : V} {p q : G.Walk u v} (h : WalkHomotopic (CellLoop 𝒞) p q) :
    edgeSum g p = edgeSum g q := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel _ _ h =>
    obtain ⟨p, r, q, hr⟩ := h
    suffices h : edgeSum g r = 0 by simp [edgeSum_append, h]
    cases hr with
    | backtrack h => simp [edgeSum, Sym2.eq_swap, CharTwo.add_self_eq_zero]
    | cycle w hw h =>
      obtain ⟨v, w', hw', e, h₀⟩ := h𝒞 _ h
      rw [edgeSum_eq_of_isCycle g hw hw' e.symm, h₀]

end EdgeSum

/-! ### Flats of the dual of the Fano matroid -/

/-- The copoints of the dual of the Fano matroid that do not contain the point `0`, in terms of the
rank function. -/
def IsFanoDualCopoint (S : Finset (Fin 7)) : Prop :=
  fanoDualRank S = 3 ∧ 0 ∉ S ∧ ∀ e, e ∉ S → fanoDualRank (insert e S) ≠ 3

instance : DecidablePred IsFanoDualCopoint := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Adjacency in the Tutte graph, in terms of the rank function. -/
def IsFanoDualEdge (S T : Finset (Fin 7)) : Prop :=
  fanoDualRank (S ∩ T) = 2 ∧ ∃ e, e ≠ 0 ∧ e ∉ S ∧ e ∉ T

instance (S T : Finset (Fin 7)) : Decidable (IsFanoDualEdge S T) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The copoints without the point `0`. -/
def fanoDualCopoint : Fin 7 → Finset (Fin 7) :=
  ![{1, 3, 2, 6}, {1, 3, 4, 5}, {2, 6, 4, 5}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {1, 5, 6}]

set_option maxRecDepth 20000 in
theorem exists_eq_fanoDualCopoint :
    ∀ S, IsFanoDualCopoint S → ∃ i, S = fanoDualCopoint i := by
  decide

/-- The value of the function on the edges. -/
def fanoDualWeight (S T : Finset (Fin 7)) : ZMod 2 := ((S ∩ T ∩ {1, 5, 6}).card : ZMod 2)

theorem fanoDualWeight_comm (S T : Finset (Fin 7)) :
    fanoDualWeight S T = fanoDualWeight T S := by
  rw [fanoDualWeight, fanoDualWeight, Finset.inter_comm S]

theorem no_fanoDual_triangle : ∀ i j k,
    IsFanoDualEdge (fanoDualCopoint i) (fanoDualCopoint j) →
    IsFanoDualEdge (fanoDualCopoint j) (fanoDualCopoint k) →
    ¬ IsFanoDualEdge (fanoDualCopoint k) (fanoDualCopoint i) := by
  decide

set_option maxRecDepth 20000 in
theorem fanoDualWeight_square : ∀ i j k l,
    IsFanoDualEdge (fanoDualCopoint i) (fanoDualCopoint j) →
    IsFanoDualEdge (fanoDualCopoint j) (fanoDualCopoint k) →
    IsFanoDualEdge (fanoDualCopoint k) (fanoDualCopoint l) →
    IsFanoDualEdge (fanoDualCopoint l) (fanoDualCopoint i) →
    fanoDualRank (fanoDualCopoint i ∩ fanoDualCopoint j ∩ fanoDualCopoint k ∩
      fanoDualCopoint l) = 1 →
    fanoDualWeight (fanoDualCopoint i) (fanoDualCopoint j) +
      (fanoDualWeight (fanoDualCopoint j) (fanoDualCopoint k) +
        (fanoDualWeight (fanoDualCopoint k) (fanoDualCopoint l) +
          fanoDualWeight (fanoDualCopoint l) (fanoDualCopoint i))) = 0 := by
  decide

theorem isFlat_fano_dual {S : Finset (Fin 7)}
    (h : ∀ e, e ∉ S → fanoDualRank (insert e S) ≠ fanoDualRank S) : (fano✶).IsFlat S := by
  rw [isFlat_iff_closure_eq]
  refine ((fano✶).subset_closure _ (subset_univ _)).antisymm' fun e he => ?_
  by_contra heS
  refine h e heS ?_
  have h₁ : (fano✶).eRk (insert e S : Finset (Fin 7)) = (fano✶).eRk S := by
    rw [Finset.coe_insert]
    refine le_antisymm ?_ ((fano✶).eRk_mono (subset_insert _ _))
    rw [← (fano✶).eRk_closure_eq (S : Set (Fin 7))]
    exact (fano✶).eRk_mono (insert_subset he ((fano✶).subset_closure _ (subset_univ _)))
  rw [fano_dual_eRk, fano_dual_eRk] at h₁
  exact_mod_cast h₁

/-- The finite set of the elements of a flat. -/
noncomputable def flatFinset (F : Flats (fano✶)) : Finset (Fin 7) :=
  (F : Set (Fin 7)).toFinite.toFinset

@[simp] theorem mem_flatFinset {F : Flats (fano✶)} {e : Fin 7} :
    e ∈ flatFinset F ↔ e ∈ (F : Set (Fin 7)) := by simp [flatFinset]

@[simp] theorem coe_flatFinset (F : Flats (fano✶)) : (flatFinset F : Set (Fin 7)) = F := by
  ext
  simp

theorem flatFinset_inf (F G : Flats (fano✶)) :
    flatFinset (F ⊓ G) = flatFinset F ∩ flatFinset G := by
  ext
  simp

theorem rk_flat_fano_dual (F : Flats (fano✶)) : rk F = fanoDualRank (flatFinset F) := by
  rw [rk, height_flats, ← coe_flatFinset, fano_dual_eRk]
  simp

theorem rk_top_fano_dual : rk (⊤ : Flats (fano✶)) = 4 := by
  have : flatFinset (⊤ : Flats (fano✶)) = Finset.univ := by
    ext
    simp
  rw [rk_flat_fano_dual, this]
  decide

theorem fanoDualRank_singleton (e : Fin 7) : fanoDualRank {e} = 1 := by
  revert e
  decide

/-- The points of the dual of the Fano matroid. -/
def fanoDualPoint (e : Fin 7) : Flats (fano✶) := ⟨(fano✶).closure {e}, (fano✶).isFlat_closure _⟩

theorem isAtom_fanoDualPoint (e : Fin 7) : IsAtom (fanoDualPoint e) :=
  isAtom_closure_singleton (by
    rw [← indep_singleton, indep_iff_eRk_eq_encard_of_finite (finite_singleton e),
      ← Finset.coe_singleton, fano_dual_eRk, fanoDualRank_singleton,
      encard_coe_eq_coe_finsetCard, Finset.card_singleton])

theorem fanoDualPoint_le_iff {e : Fin 7} {F : Flats (fano✶)} :
    fanoDualPoint e ≤ F ↔ e ∈ flatFinset F := by
  rw [mem_flatFinset]
  exact ⟨fun h => h ((fano✶).mem_closure_self e (mem_univ e)),
    fun h => closure_subset_of_subset_flat F.2 (singleton_subset_iff.2 h)⟩

theorem exists_eq_fanoDualPoint {p : Flats (fano✶)} (hp : IsAtom p) :
    ∃ e, p = fanoDualPoint e := by
  obtain ⟨e, hep, -⟩ := Set.exists_of_ssubset
    (show ((⊥ : Flats (fano✶)) : Set (Fin 7)) ⊂ p from hp.bot_lt)
  exact ⟨e, ((hp.le_iff.1 (fanoDualPoint_le_iff.2 (mem_flatFinset.2 hep))).resolve_left
    (isAtom_fanoDualPoint e).1).symm⟩

/-- A flat that is given by its set of elements. -/
def mkFlat (S : Finset (Fin 7))
    (h : ∀ e, e ∉ S → fanoDualRank (insert e S) ≠ fanoDualRank S) : Flats (fano✶) :=
  ⟨S, isFlat_fano_dual h⟩

@[simp] theorem flatFinset_mkFlat {S : Finset (Fin 7)}
    (h : ∀ e, e ∉ S → fanoDualRank (insert e S) ≠ fanoDualRank S) :
    flatFinset (mkFlat S h) = S := by
  ext
  rw [mem_flatFinset]
  rfl

theorem fanoDualPoint_injective : Function.Injective fanoDualPoint := by
  intro e f h
  have hS : ∀ e : Fin 7, ∀ f, f ∉ ({e} : Finset (Fin 7)) →
      fanoDualRank (insert f {e}) ≠ fanoDualRank {e} := by decide
  have h₁ : fanoDualPoint f ≤ mkFlat {e} (hS e) :=
    h ▸ fanoDualPoint_le_iff.2 (by rw [flatFinset_mkFlat]; exact Finset.mem_singleton_self e)
  rw [fanoDualPoint_le_iff, flatFinset_mkFlat, Finset.mem_singleton] at h₁
  exact h₁.symm

theorem isFanoDualCopoint (X : PointCopoint (fanoDualPoint 0)) :
    ∃ i, flatFinset X.1 = fanoDualCopoint i := by
  have hr := isCoatom_iff_rk.1 X.2.1
  rw [rk_top_fano_dual, rk_flat_fano_dual] at hr
  refine exists_eq_fanoDualCopoint _ ⟨by omega, fun h => X.2.2 (fanoDualPoint_le_iff.2 h),
    fun e he h₁ => ?_⟩
  have h₂ := rk_of_covBy (covBy_sup_atom (isAtom_fanoDualPoint e)
    fun h => he (fanoDualPoint_le_iff.1 h))
  rw [rk_flat_fano_dual X.1] at h₂
  have h₃ : (rk (X.1 ⊔ fanoDualPoint e) : ℕ∞) = fanoDualRank (insert e (flatFinset X.1)) := by
    have h₄ : ((X.1 ⊔ fanoDualPoint e : Flats (fano✶)) : Set (Fin 7)) =
        (fano✶).closure (insert e (flatFinset X.1) : Finset (Fin 7)) := by
      rw [coe_sup_flats, Finset.coe_insert, coe_flatFinset, ← union_singleton]
      exact closure_union_closure_right_eq ..
    rw [rk_flat_fano_dual, ← fano_dual_eRk, coe_flatFinset, h₄, eRk_closure_eq, fano_dual_eRk]
  have h₅ : rk (X.1 ⊔ fanoDualPoint e) = 3 := by rw [← h₁]; exact_mod_cast h₃
  omega

theorem adj_fano_dual_iff {X Y : PointCopoint (fanoDualPoint 0)} (hne : X ≠ Y) :
    (pointGraph (fanoDualPoint 0)).Adj X Y ↔
      IsFanoDualEdge (flatFinset X.1) (flatFinset Y.1) := by
  have hr : rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : Flats (fano✶)) ↔
      fanoDualRank (flatFinset X.1 ∩ flatFinset Y.1) = 2 := by
    rw [rk_top_fano_dual, rk_flat_fano_dual, flatFinset_inf]
    omega
  refine ⟨fun h => ⟨hr.1 h.2.1, ?_⟩, fun h => ⟨hne, hr.2 h.1, ?_⟩⟩
  · obtain ⟨p, hp, hp₀, hX, hY⟩ := h.2.2
    obtain ⟨e, rfl⟩ := exists_eq_fanoDualPoint hp
    exact ⟨e, fun h => hp₀ (h ▸ rfl), fun h => hX (fanoDualPoint_le_iff.2 h),
      fun h => hY (fanoDualPoint_le_iff.2 h)⟩
  · obtain ⟨e, he, hX, hY⟩ := h.2
    exact ⟨_, isAtom_fanoDualPoint e, fanoDualPoint_injective.ne he,
      fun h => hX (fanoDualPoint_le_iff.1 h), fun h => hY (fanoDualPoint_le_iff.1 h)⟩

/-- The function on the edges of the Tutte graph. -/
noncomputable def fanoDualEdgeWeight : Sym2 (PointCopoint (fanoDualPoint 0)) → ZMod 2 :=
  Sym2.lift ⟨fun X Y => fanoDualWeight (flatFinset X.1) (flatFinset Y.1),
    fun _ _ => fanoDualWeight_comm _ _⟩

theorem fanoDualEdgeWeight_planarCycles (C : (pointGraph (fanoDualPoint 0)).Subgraph)
    (hC : C ∈ planarCycles (fanoDualPoint 0)) :
    ∃ v, ∃ w : (pointGraph (fanoDualPoint 0)).Walk v v, w.IsCycle ∧ w.toSubgraph = C ∧
      edgeSum fanoDualEdgeWeight w = 0 := by
  have edge : ∀ {X Y : PointCopoint (fanoDualPoint 0)},
      (pointGraph (fanoDualPoint 0)).Adj X Y → IsFanoDualEdge (flatFinset X.1) (flatFinset Y.1) :=
    fun h => (adj_fano_dual_iff h.1).1 h
  rcases hC with ⟨X, Y, Z, h₁, h₂, h₃, -, rfl⟩ | ⟨X, Y, Z, T, h₁, h₂, h₃, h₄, hXZ, hYT, hr, rfl⟩
  · obtain ⟨i, hi⟩ := isFanoDualCopoint X
    obtain ⟨j, hj⟩ := isFanoDualCopoint Y
    obtain ⟨k, hk⟩ := isFanoDualCopoint Z
    have e₁ := edge h₁
    have e₂ := edge h₂
    have e₃ := edge h₃
    rw [hi, hj] at e₁
    rw [hj, hk] at e₂
    rw [hk, hi] at e₃
    exact absurd e₃ (no_fanoDual_triangle i j k e₁ e₂)
  · refine ⟨X, _, (isCycle_square_iff h₁ h₂ h₃ h₄).2 ⟨hXZ, hYT⟩, rfl, ?_⟩
    obtain ⟨i, hi⟩ := isFanoDualCopoint X
    obtain ⟨j, hj⟩ := isFanoDualCopoint Y
    obtain ⟨k, hk⟩ := isFanoDualCopoint Z
    obtain ⟨l, hl⟩ := isFanoDualCopoint T
    have e₁ := edge h₁
    have e₂ := edge h₂
    have e₃ := edge h₃
    have e₄ := edge h₄
    have r := hr.1
    rw [rk_top_fano_dual, rk_flat_fano_dual, flatFinset_inf, flatFinset_inf, flatFinset_inf, hi, hj,
      hk, hl] at r
    rw [hi, hj] at e₁
    rw [hj, hk] at e₂
    rw [hk, hl] at e₃
    rw [hl, hi] at e₄
    have := fanoDualWeight_square i j k l e₁ e₂ e₃ e₄ (by omega)
    simpa [edgeSum, PolygonComplexes.square, fanoDualEdgeWeight, hi, hj, hk, hl] using this

/-- **The squares of corank four are needed**: for the dual of the Fano matroid and the point `0`
there are two walks with the same ends in the Tutte graph that are not homotopic with respect to the
triangles and squares of corank at most three. -/
theorem exists_not_homotopic_fano_dual : ∃ (X Y : PointCopoint (fanoDualPoint 0))
    (p q : (pointGraph (fanoDualPoint 0)).Walk X Y),
    ¬ WalkHomotopic (CellLoop (planarCycles (fanoDualPoint 0))) p q := by
  have hflat : ∀ i e, e ∉ fanoDualCopoint i →
      fanoDualRank (insert e (fanoDualCopoint i)) ≠ fanoDualRank (fanoDualCopoint i) := by decide
  have hrk : ∀ i, fanoDualRank (fanoDualCopoint i) = 3 ∧ 0 ∉ fanoDualCopoint i := by decide
  have hinj : ∀ i j, fanoDualCopoint i = fanoDualCopoint j → i = j := by decide
  let v : Fin 7 → PointCopoint (fanoDualPoint 0) := fun i =>
    ⟨mkFlat _ (hflat i), isCoatom_iff_rk.2 (by
      rw [rk_top_fano_dual, rk_flat_fano_dual, flatFinset_mkFlat, (hrk i).1]),
      fun h => (hrk i).2 (by rwa [fanoDualPoint_le_iff, flatFinset_mkFlat] at h)⟩
  have hv : ∀ i, flatFinset (v i).1 = fanoDualCopoint i := fun i =>
    flatFinset_mkFlat (hflat i)
  have hadj : ∀ i j, i ≠ j → IsFanoDualEdge (fanoDualCopoint i) (fanoDualCopoint j) →
      (pointGraph (fanoDualPoint 0)).Adj (v i) (v j) := by
    intro i j hij h
    refine (adj_fano_dual_iff fun e => hij (hinj i j ?_)).2 (by rwa [hv, hv])
    rw [← hv, ← hv, e]
  refine ⟨v 0, v 1, .cons (hadj 0 4 (by decide) (by decide)) (.cons (hadj 4 1 (by decide)
    (by decide)) .nil), .cons (hadj 0 6 (by decide) (by decide)) (.cons (hadj 6 1 (by decide)
    (by decide)) .nil), fun h => ?_⟩
  have := edgeSum_eq_of_homotopic _ fanoDualEdgeWeight_planarCycles h
  simp only [edgeSum, fanoDualEdgeWeight, Walk.edges_cons, Walk.edges_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Sym2.lift_mk, hv] at this
  revert this
  decide

end TopComb.TutteHomotopy

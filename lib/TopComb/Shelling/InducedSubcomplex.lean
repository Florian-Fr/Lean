module

public import Mathlib.Order.WellFounded
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TopComb.Shelling.SimplicialComplex

@[expose] public section

/-!
# Shellings of induced subcomplexes

Let `F₁, …, F_t` be a shelling, not necessarily pure, of a complex `Δ` with set of vertices `V`, let
`S ⊆ V` and let `Δ[S]` be the induced subcomplex, which consists of the simplices with all vertices
in `S` (`TopComb.FaceLabeling.induced`). The simplices of `Δ[S]` are the faces of the *traces*
`F_j ∩ S` (`TopComb.FaceLabeling.trace`).

* `TopComb.FaceLabeling.IsShelling.isShelling_induced`: if for each maximal simplex `σ` of `Δ` the
  trace `σ ∩ S` is maximal in `Δ[S]`, the list of the traces `F₁ ∩ S, …, F_t ∩ S`, without the
  repetitions, is a shelling of `Δ[S]`.
* `TopComb.FaceLabeling.IsShellable.induced`: `Δ[S]` is shellable under the following weaker
  condition (`TopComb.FaceLabeling.HasExchange`): if `σ` and `τ` are maximal simplices of `Δ` such
  that `τ` contains the face of `σ` opposite to a vertex `x ∈ S`, then `τ` has at least as many
  vertices in `S` as `σ`, or `x` is the only vertex of `σ` in `S`. The shelling consists of the
  traces that are not contained in another one, and larger traces come first.

The second statement applies to rank selections of graded posets and graded acyclic categories in
which maximal chains may have different lengths, see `TopComb.Shelling.RankSelection`.

## Proof of the second statement

Order the indices by the number of vertices of the trace, larger numbers first, and then by the
given order. Let `i` come before `j` in this order and let `σ` be a common face of the traces. If
the restriction set of `F_j` has a vertex `x` outside `σ`, the face of `F_j` opposite to `x` lies in
an earlier simplex `F_k`, and the condition implies that `k` comes before `j` in the new order as
well. Otherwise `σ` lies in no simplex `F_l` with `l < j`. So `j < i`, and the trace of `F_i` has
more vertices than that of `F_j`. Take the least index `i > j` with `σ ≤ F_i` and this property. By
the shelling there are `l < i` and a vertex `x ∉ σ` of `F_i` such that `F_l` contains the face of
`F_i` opposite to `x`. Then `j ≤ l`, and by the choice of `i` the trace of `F_l` has exactly one
vertex less than that of `F_i`. The condition implies that `x` is the only vertex of `F_i` in `S`,
so that the trace of `F_j` is empty, which is excluded.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 12.5, p. 214.
-/

universe u v w

namespace TopComb

namespace FaceLabeling

variable {P : Type u} {V : Type v} [PartialOrder P] (L : FaceLabeling P V) (S : Set V)
  {I : Type w} [LinearOrder I]

/-! ### Traces -/

open Classical in
/-- The set of the vertices of `τ` that lie in `S`. -/
noncomputable def traceVert (τ : P) : Finset V := (L.vert τ).filter (· ∈ S)

variable {L S}

@[simp]
theorem mem_traceVert {τ : P} {x : V} : x ∈ L.traceVert S τ ↔ x ∈ L.vert τ ∧ x ∈ S := by
  classical
  exact Finset.mem_filter

theorem traceVert_subset {τ : P} : L.traceVert S τ ⊆ L.vert τ := fun _ hx => (mem_traceVert.mp hx).1

theorem coe_traceVert_subset {τ : P} : (L.traceVert S τ : Set V) ⊆ S := fun _ hx =>
  (mem_traceVert.mp hx).2

variable (L S) in
/-- The **trace** of a simplex `τ` on `S`: the face spanned by the vertices in `S`, if there are
any. -/
noncomputable def trace (τ : P) (h : (L.traceVert S τ).Nonempty) :
    {σ : P // (L.vert σ : Set V) ⊆ S} :=
  ⟨L.faceOn τ _ h traceVert_subset, by
    rw [vert_faceOn]
    exact coe_traceVert_subset⟩

theorem vert_trace {τ : P} (h : (L.traceVert S τ).Nonempty) :
    L.vert (L.trace S τ h).1 = L.traceVert S τ :=
  vert_faceOn h traceVert_subset

theorem trace_le {τ : P} (h : (L.traceVert S τ).Nonempty) : (L.trace S τ h).1 ≤ τ :=
  faceOn_le h traceVert_subset

/-- The faces of `τ` with all vertices in `S` are the faces of the trace. -/
theorem le_trace_iff {σ τ : P} (h : (L.traceVert S τ).Nonempty) (hσ : (L.vert σ : Set V) ⊆ S) :
    σ ≤ (L.trace S τ h).1 ↔ σ ≤ τ :=
  ⟨fun h' => h'.trans (trace_le h), fun h' => (le_faceOn_iff h traceVert_subset h').mpr fun _ hx =>
    mem_traceVert.mpr ⟨L.vert_mono h' hx, hσ hx⟩⟩

theorem traceVert_nonempty_of_le {σ τ : P} (h : σ ≤ τ) (hσ : (L.vert σ : Set V) ⊆ S) :
    (L.traceVert S τ).Nonempty :=
  let ⟨x, hx⟩ := L.vert_nonempty σ
  ⟨x, mem_traceVert.mpr ⟨L.vert_mono h hx, hσ hx⟩⟩

variable (L S) in
/-- The index `j` is **relevant** for `S` if `F j` has vertices in `S` and its trace is not a face
of an earlier simplex `F i`. -/
def IsRelevant (F : I → P) (j : I) : Prop :=
  ∃ h : (L.traceVert S (F j)).Nonempty, ∀ i < j, ¬ (L.trace S (F j) h).1 ≤ F i

variable (L S) in
/-- The list of the traces of the simplices `F j`, without those that are faces of earlier ones. -/
noncomputable def traces (F : I → P) (j : {j // L.IsRelevant S F j}) :
    {σ : P // (L.vert σ : Set V) ⊆ S} := L.trace S (F j.1) j.2.1

variable {F : I → P}

/-- If a simplex with vertices in `S` is a face of some `F k`, it is a face of the trace of `F j`
for a relevant index `j ≤ k`. -/
theorem exists_isRelevant [WellFoundedLT I] {σ : P} (hσ : (L.vert σ : Set V) ⊆ S) {k : I}
    (hk : σ ≤ F k) : ∃ j ≤ k, L.IsRelevant S F j ∧ σ ≤ F j := by
  obtain ⟨j, hj, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I)) {j | σ ≤ F j} ⟨k, hk⟩
  have hne := traceVert_nonempty_of_le hj hσ
  exact ⟨j, le_of_not_gt (hmin k hk), ⟨hne, fun i hi h =>
    hmin i (((le_trace_iff hne hσ).mpr hj).trans h) hi⟩, hj⟩

/-- **A criterion for the list of the traces to be a shelling** of the induced subcomplex: no trace
is contained in another one, and the conditions on pairs hold with simplices `F k` for which `k`
need not be relevant. -/
theorem isShelling_traces [WellFoundedLT I] (h₂ : ∀ σ, ∃ j, σ ≤ F j)
    (h₁ : ∀ i j, L.traces S F i ≤ L.traces S F j → i = j)
    (h₃ : ∀ ⦃i j⦄, i < j → L.IsRelevant S F i → L.IsRelevant S F j → ∃ k < j,
      ∃ x ∈ L.traceVert S (F j), ∀ σ ≤ F j, (L.vert σ : Set V) ⊆ S → x ∉ L.vert σ → σ ≤ F k)
    (h₄ : ∀ ⦃i j⦄, i < j → L.IsRelevant S F i → L.IsRelevant S F j → ∀ σ ≤ F j, σ ≤ F i →
      (L.vert σ : Set V) ⊆ S → ∃ k < j, ∃ x ∈ L.traceVert S (F j), x ∉ L.vert σ ∧
        ∀ σ ≤ F j, (L.vert σ : Set V) ⊆ S → x ∉ L.vert σ → σ ≤ F k) :
    (L.induced S).IsShelling (L.traces S F) := by
  classical
  -- replace an index `k` by a relevant one
  have key : ∀ (i j : {j // L.IsRelevant S F j}) (k : I) (x : V), i < j → k < j.1 →
      x ∈ L.traceVert S (F j.1) →
      (∀ σ ≤ F j.1, (L.vert σ : Set V) ⊆ S → x ∉ L.vert σ → σ ≤ F k) →
      ∃ k < j, (L.induced S).OppositeLE (L.traces S F j) x (L.traces S F k) := by
    intro i j k x hij hk hx h
    rcases ((L.traceVert S (F j.1)).erase x).eq_empty_or_nonempty with he | hne
    · refine ⟨i, hij, fun σ hσ hxσ => ?_⟩
      obtain ⟨y, hy⟩ := L.vert_nonempty σ.1
      have hy' : y ∈ L.traceVert S (F j.1) := by
        rw [← vert_trace j.2.1]
        exact L.vert_mono (show σ.1 ≤ (L.trace S (F j.1) j.2.1).1 from hσ) hy
      exact (Finset.eq_empty_iff_forall_notMem.mp he y (Finset.mem_erase.mpr
        ⟨fun e => hxσ (show x ∈ L.vert σ.1 from e ▸ hy), hy'⟩)).elim
    · have hsub : (L.traceVert S (F j.1)).erase x ⊆ L.vert (F j.1) :=
        (Finset.erase_subset _ _).trans traceVert_subset
      have hS : (L.vert (L.faceOn (F j.1) _ hne hsub) : Set V) ⊆ S := by
        rw [vert_faceOn]
        exact (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans coe_traceVert_subset
      obtain ⟨l, hl, hl', hle⟩ := exists_isRelevant hS (h _ (faceOn_le hne hsub) hS (by
        rw [vert_faceOn]
        exact Finset.notMem_erase _ _))
      refine ⟨⟨l, hl'⟩, hl.trans_lt hk, fun σ hσ hxσ => ?_⟩
      have hσ : σ.1 ≤ (L.trace S (F j.1) j.2.1).1 := hσ
      refine (le_trace_iff hl'.1 σ.2).mpr
        (((le_faceOn_iff hne hsub (hσ.trans (trace_le _))).mpr ?_).trans hle)
      refine Finset.subset_erase.mpr ⟨?_, hxσ⟩
      rw [← vert_trace j.2.1]
      exact L.vert_mono hσ
  refine isShelling_iff_exists_opposite.mpr ⟨h₁, fun σ => ?_, fun i j hij => ?_,
    fun i j hij σ hσj hσi => ?_⟩
  · obtain ⟨k, hk⟩ := h₂ σ.1
    obtain ⟨j, -, hj, hσ⟩ := exists_isRelevant σ.2 hk
    exact ⟨⟨j, hj⟩, (le_trace_iff hj.1 σ.2).mpr hσ⟩
  · obtain ⟨k, hk, x, hx, h⟩ := h₃ (show i.1 < j.1 from hij) i.2 j.2
    obtain ⟨l, hl, hl'⟩ := key i j k x hij hk hx h
    refine ⟨l, hl, x, ?_, hl'⟩
    change x ∈ L.vert (L.trace S (F j.1) j.2.1).1
    rwa [vert_trace]
  · obtain ⟨k, hk, x, hx, hxσ, h⟩ := h₄ (show i.1 < j.1 from hij) i.2 j.2 σ.1
      ((le_trace_iff j.2.1 σ.2).mp hσj) ((le_trace_iff i.2.1 σ.2).mp hσi) σ.2
    obtain ⟨l, hl, hl'⟩ := key i j k x hij hk hx h
    refine ⟨l, hl, x, ?_, hxσ, hl'⟩
    change x ∈ L.vert (L.trace S (F j.1) j.2.1).1
    rwa [vert_trace]

/-! ### Traces that are maximal simplices -/

theorem IsRelevant.mem_of_oppositeLE {j k : I} (hj : L.IsRelevant S F j) (hk : k < j) {x : V}
    (h : L.OppositeLE (F j) x (F k)) : x ∈ S := by
  by_contra hx
  refine hj.2 k hk (h _ (trace_le _) fun h' => hx ?_)
  rw [vert_trace] at h'
  exact (mem_traceVert.mp h').2

/-- If the list of the traces of a shelling, without those that are faces of earlier ones, contains
no trace that is a face of another one, it is a shelling of the induced subcomplex. -/
theorem IsShelling.isShelling_traces [WellFoundedLT I] (hF : L.IsShelling F)
    (h : ∀ i j, L.traces S F i ≤ L.traces S F j → i = j) :
    (L.induced S).IsShelling (L.traces S F) := by
  obtain ⟨-, h₂, h₃, h₄⟩ := isShelling_iff_exists_opposite.mp hF
  refine FaceLabeling.isShelling_traces h₂ h (fun i j hij _ hj => ?_)
    fun i j hij _ hj σ hσj hσi _ => ?_
  · obtain ⟨k, hk, x, hx, ho⟩ := h₃ hij
    exact ⟨k, hk, x, mem_traceVert.mpr ⟨hx, hj.mem_of_oppositeLE hk ho⟩, fun σ hσ _ => ho σ hσ⟩
  · obtain ⟨k, hk, x, hx, hxσ, ho⟩ := h₄ hij σ hσj hσi
    exact ⟨k, hk, x, mem_traceVert.mpr ⟨hx, hj.mem_of_oppositeLE hk ho⟩, hxσ,
      fun σ hσ _ => ho σ hσ⟩

variable (L S) in
/-- The trace of every maximal simplex of the complex is a maximal simplex of the induced
subcomplex: a simplex with vertices in `S` that contains the trace of a maximal simplex `τ` is a
face of `τ`. If `τ` has no vertices in `S`, this says that no simplex has all its vertices in `S`.
-/
def TracesMaximal : Prop := ∀ ⦃τ⦄, IsMax τ → ∀ ρ, (L.vert ρ : Set V) ⊆ S →
  (∀ σ ≤ τ, (L.vert σ : Set V) ⊆ S → σ ≤ ρ) → ρ ≤ τ

theorem TracesMaximal.isMax_trace (h : L.TracesMaximal S) {τ : P} (hτ : IsMax τ)
    (hne : (L.traceVert S τ).Nonempty) : IsMax (L.trace S τ hne) := fun ρ hρ =>
  (le_trace_iff hne ρ.2).mpr (h hτ ρ.1 ρ.2 fun _ hσ hσS => ((le_trace_iff hne hσS).mpr hσ).trans hρ)

/-- `TracesMaximal` in terms of the traces. -/
theorem tracesMaximal_iff : L.TracesMaximal S ↔ ∀ ⦃τ⦄, IsMax τ →
    (∀ h, IsMax (L.trace S τ h)) ∧ (¬ (L.traceVert S τ).Nonempty →
      IsEmpty {σ : P // (L.vert σ : Set V) ⊆ S}) := by
  refine ⟨fun h τ hτ => ⟨h.isMax_trace hτ, fun hne => ⟨fun ρ => hne ?_⟩⟩, fun h τ hτ ρ hρ hle => ?_⟩
  · exact traceVert_nonempty_of_le (h hτ ρ.1 ρ.2 fun σ hσ hσS =>
      (hne (traceVert_nonempty_of_le hσ hσS)).elim) ρ.2
  · by_cases hne : (L.traceVert S τ).Nonempty
    · exact (le_trace_iff hne hρ).mp (((h hτ).1 hne) (b := ⟨ρ, hρ⟩)
        (hle _ (trace_le hne) (L.trace S τ hne).2))
    · exact (((h hτ).2 hne).false ⟨ρ, hρ⟩).elim

/-- For a shelling `F`, if the traces of the maximal simplices are maximal, an index `j` is relevant
if and only if `F j` has a vertex in `S` and its trace is not the trace of an earlier `F i`: the
irrelevant indices are the repetitions. -/
theorem IsShelling.isRelevant_iff (hF : L.IsShelling F) (h : L.TracesMaximal S) {j : I} :
    L.IsRelevant S F j ↔ ∃ hj : (L.traceVert S (F j)).Nonempty,
      ∀ i < j, ∀ hi, L.trace S (F i) hi ≠ L.trace S (F j) hj := by
  refine exists_congr fun hj => forall₂_congr fun i _ => ⟨fun h' hi e => h' ?_, fun h' hle => ?_⟩
  · exact e ▸ trace_le hi
  · have hS := (L.trace S (F j) hj).2
    have hi := traceVert_nonempty_of_le hle hS
    exact h' hi ((h.isMax_trace (hF.isMax_iff.mpr ⟨j, rfl⟩) hj).eq_of_le
      (show L.trace S (F j) hj ≤ L.trace S (F i) hi from (le_trace_iff hi hS).mpr hle)).symm

/-- **Induced subcomplexes.** Let `F` be a shelling such that the trace on `S` of every maximal
simplex is a maximal simplex of the induced subcomplex. Then the list of the traces, in the given
order and without the repetitions, is a shelling of the induced subcomplex. -/
theorem IsShelling.isShelling_induced [WellFoundedLT I] (hF : L.IsShelling F)
    (h : L.TracesMaximal S) : (L.induced S).IsShelling (L.traces S F) := by
  refine hF.isShelling_traces fun i j hij => ?_
  have he := (h.isMax_trace (hF.isMax_iff.mpr ⟨i, rfl⟩) i.2.1).eq_of_le hij
  have hij' : (L.trace S (F i) i.2.1).1 ≤ F j := (show (L.trace S (F i) i.2.1).1 ≤ _ from hij).trans
    (trace_le j.2.1)
  have hji' : (L.trace S (F j) j.2.1).1 ≤ F i := by
    have := congrArg Subtype.val he
    exact (show (L.trace S (F j) j.2.1).1 = (L.trace S (F i) i.2.1).1 from this.symm).le.trans
      (trace_le i.2.1)
  exact Subtype.ext (le_antisymm (le_of_not_gt fun hlt => i.2.2 _ hlt hij')
    (le_of_not_gt fun hlt => j.2.2 _ hlt hji'))

/-! ### The exchange condition -/

variable (L S) in
/-- The **exchange condition** for a set `S` of vertices: if `ρ` and `τ` are maximal simplices and
`ρ` contains the face of `τ` opposite to a vertex `x ∈ S`, then `ρ` has at least as many vertices in
`S` as `τ`, or `x` is the only vertex of `τ` in `S`. -/
def HasExchange : Prop := ∀ ⦃τ ρ⦄, IsMax τ → IsMax ρ → ∀ x ∈ L.traceVert S τ,
  L.OppositeLE τ x ρ → L.traceVert S τ = {x} ∨ (L.traceVert S τ).card ≤ (L.traceVert S ρ).card

/-- If the face of `τ` opposite to `x` lies in `ρ`, all vertices of `τ` in `S` other than `x` are
vertices of `ρ`. -/
theorem OppositeLE.erase_subset [DecidableEq V] {τ ρ : P} {x : V} (h : L.OppositeLE τ x ρ) :
    (L.traceVert S τ).erase x ⊆ L.traceVert S ρ := fun _ hy =>
  have hy' := Finset.mem_erase.mp hy
  have hy'' := mem_traceVert.mp hy'.2
  mem_traceVert.mpr ⟨h.mem_vert hy''.1 hy'.1, hy''.2⟩

/-- The exchange condition holds if the traces of the maximal simplices are maximal. -/
theorem TracesMaximal.hasExchange (h : L.TracesMaximal S) : L.HasExchange S := by
  classical
  intro τ ρ hτ hρ x hx ho
  by_contra hcon
  rw [not_or, not_le] at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  have hsub := ho.erase_subset (S := S)
  have hcard := Finset.card_erase_add_one hx
  have he : (L.traceVert S τ).erase x = L.traceVert S ρ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hle : (L.traceVert S ρ) ⊆ L.vert τ := he ▸ (Finset.erase_subset _ _).trans traceVert_subset
  have hτ' : (L.traceVert S τ).Nonempty := ⟨x, hx⟩
  have hne : ((L.traceVert S τ).erase x).Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun e => h₁ ?_
    rw [← Finset.insert_erase hx, e]
    rfl
  have hne' : (L.traceVert S ρ).Nonempty := he ▸ hne
  have hsub' : (L.traceVert S τ).erase x ⊆ L.vert τ :=
    (Finset.erase_subset _ _).trans traceVert_subset
  -- the trace of `ρ` is a proper face of the trace of `τ`
  have key : (L.trace S ρ hne').1 = L.faceOn τ _ hne hsub' := by
    refine eq_of_vert_eq (L := L) (trace_le hne') (ho _ (faceOn_le hne hsub') ?_) ?_
    · rw [vert_faceOn]
      exact Finset.notMem_erase _ _
    · rw [vert_trace, vert_faceOn, he]
  have hlt : L.trace S ρ hne' ≤ L.trace S τ hτ' := by
    refine (le_trace_iff hτ' (L.trace S ρ hne').2).mpr ?_
    rw [key]
    exact faceOn_le hne hsub'
  have := L.vert_mono (h.isMax_trace hρ hne' hlt)
  rw [vert_trace, vert_trace, ← he] at this
  exact Finset.notMem_erase _ _ (this hx)

/-- The combinatorial step in the proof of `TopComb.FaceLabeling.IsShellable.induced`. Here `Q k`
says that a given face, which has the vertices `T`, is a face of `F k`. -/
theorem IsShelling.exists_opposite_of_hasExchange [WellFoundedLT I] (hF : L.IsShelling F)
    (hS : L.HasExchange S) {i j : I} {Q : I → Prop} {T : Finset V}
    (hj : (L.traceVert S (F j)).Nonempty)
    (hrel : ∀ k, (L.traceVert S (F j)).card < (L.traceVert S (F k)).card ∨
      (L.traceVert S (F j)).card = (L.traceVert S (F k)).card ∧ k < j →
        ¬ (L.trace S (F j) hj).1 ≤ F k)
    (hij : (L.traceVert S (F j)).card < (L.traceVert S (F i)).card ∨
      (L.traceVert S (F j)).card = (L.traceVert S (F i)).card ∧ i < j)
    (hQ : Q i) (hT : ¬ L.restriction F j ⊆ T ∨ ∀ k < j, ¬ Q k)
    (hQj : ∀ k, j < k → Q k → ∃ l < k, Q l ∧ ∃ x ∈ L.vert (F k), L.OppositeLE (F k) x (F l)) :
    ∃ k, ((L.traceVert S (F j)).card < (L.traceVert S (F k)).card ∨
      (L.traceVert S (F j)).card = (L.traceVert S (F k)).card ∧ k < j) ∧
      ∃ x ∈ L.traceVert S (F j), x ∉ T ∧
        ∀ σ ≤ F j, (L.vert σ : Set V) ⊆ S → x ∉ L.vert σ → σ ≤ F k := by
  classical
  have hmax : ∀ k, IsMax (F k) := fun k => hF.isMax_iff.mpr ⟨k, rfl⟩
  -- the number of vertices drops by at most one, and it does not drop if `x` is outside of `S`
  have hdrop : ∀ {k l : I} {x : V}, L.OppositeLE (F k) x (F l) →
      (L.traceVert S (F k)).card ≤ (L.traceVert S (F l)).card + 1 := fun ho =>
    Nat.le_add_of_sub_le (Finset.pred_card_le_card_erase.trans
      (Finset.card_le_card (ho.erase_subset (S := S))))
  have hdrop' : ∀ {k l : I} {x : V}, L.OppositeLE (F k) x (F l) → x ∉ L.traceVert S (F k) →
      (L.traceVert S (F k)).card ≤ (L.traceVert S (F l)).card := fun ho hx => by
    have := Finset.card_le_card (ho.erase_subset (S := S))
    rwa [Finset.erase_eq_of_notMem hx] at this
  rcases hT with hT | hT
  · obtain ⟨x, hx, hxT⟩ := Finset.not_subset.mp hT
    obtain ⟨hxj, k, hk, ho⟩ := mem_restriction.mp hx
    by_cases hxS : x ∈ L.traceVert S (F j)
    · rcases hS (hmax j) (hmax k) x hxS ho with h | h
      · refine ⟨i, hij, x, hxS, hxT, fun σ hσ hσS hxσ => ?_⟩
        obtain ⟨y, hy⟩ := L.vert_nonempty σ
        have : y ∈ L.traceVert S (F j) := mem_traceVert.mpr ⟨L.vert_mono hσ hy, hσS hy⟩
        rw [h, Finset.mem_singleton] at this
        exact (hxσ (this ▸ hy)).elim
      · exact ⟨k, h.lt_or_eq.imp id fun e => ⟨e, hk⟩, x, hxS, hxT, fun σ hσ _ => ho σ hσ⟩
    · refine (hrel k ((hdrop' ho hxS).lt_or_eq.imp id fun e => ⟨e, hk⟩)
        (ho _ (trace_le hj) fun h => hxS ?_)).elim
      rwa [vert_trace] at h
  · exfalso
    have hi : (L.traceVert S (F j)).card < (L.traceVert S (F i)).card :=
      hij.resolve_right fun h => hT i h.2 hQ
    have hji : j < i := lt_of_not_ge fun h => (h.lt_or_eq.elim (fun h => hT i h hQ)
      fun e => (e ▸ hi).false)
    -- the least index with these properties
    obtain ⟨m, ⟨hm₁, hm₂, hm₃⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I))
      {k | j < k ∧ Q k ∧ (L.traceVert S (F j)).card < (L.traceVert S (F k)).card} ⟨i, hji, hQ, hi⟩
    obtain ⟨l, hl, hQl, x, hx, ho⟩ := hQj m hm₁ hm₂
    have hjl : j ≤ l := le_of_not_gt fun h => hT l h hQl
    have hle : (L.traceVert S (F l)).card ≤ (L.traceVert S (F j)).card := by
      rcases hjl.lt_or_eq with h | rfl
      · exact le_of_not_gt fun h' => hmin l ⟨h, hQl, h'⟩ hl
      · exact le_rfl
    have hxS : x ∈ L.traceVert S (F m) := by
      by_contra h
      have := hdrop' ho h
      omega
    rcases hS (hmax m) (hmax l) x hxS ho with h | h
    · rw [h, Finset.card_singleton] at hm₃
      exact hj.ne_empty (Finset.card_eq_zero.mp (by omega))
    · omega

/-- **Induced subcomplexes, the general statement.** If a complex is shellable and the set `S` of
vertices satisfies the exchange condition, the induced subcomplex on `S` is shellable. -/
theorem IsShellable.induced (hL : L.IsShellable) (hS : L.HasExchange S) :
    (L.induced S).IsShellable := by
  classical
  obtain ⟨t, F, hF⟩ := hL
  obtain ⟨-, h₂, h₃, h₄⟩ := isShelling_iff_exists_opposite.mp hF
  -- the new order of the indices
  let κ : Fin t → ℕᵒᵈ ×ₗ Fin t := fun j =>
    toLex (OrderDual.toDual (L.traceVert S (F j)).card, j)
  have hκ : Function.Injective κ := fun i j h => congrArg (fun p => (ofLex p).2) h
  let e := Equiv.ofInjective κ hκ
  have hlt : ∀ i j : Set.range κ, i < j ↔
      (L.traceVert S (F (e.symm j))).card < (L.traceVert S (F (e.symm i))).card ∨
        (L.traceVert S (F (e.symm j))).card = (L.traceVert S (F (e.symm i))).card ∧
          e.symm i < e.symm j := by
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply, e.symm_apply_apply]
    refine (Prod.Lex.lt_iff (x := κ i) (y := κ j)).trans (or_congr Iff.rfl (and_congr_left' ?_))
    exact OrderDual.toDual_inj.trans eq_comm
  have : Finite (Set.range κ) := _root_.Finite.of_equiv _ e
  have : WellFoundedLT (Set.range κ) := Finite.to_wellFoundedLT
  let G : Set.range κ → P := F ∘ e.symm
  have hrel : ∀ {j}, L.IsRelevant S G j → ∃ hj : (L.traceVert S (F (e.symm j))).Nonempty,
      ∀ k, (L.traceVert S (F (e.symm j))).card < (L.traceVert S (F k)).card ∨
        (L.traceVert S (F (e.symm j))).card = (L.traceVert S (F k)).card ∧ k < e.symm j →
          ¬ (L.trace S (F (e.symm j)) hj).1 ≤ F k := fun {j} hj => ⟨hj.1, fun k hk => by
    have := hj.2 (e k) ((hlt _ _).mpr (by rwa [e.symm_apply_apply]))
    rwa [show G (e k) = F k from congrArg F (e.symm_apply_apply k)] at this⟩
  have hG : (L.induced S).IsShelling (L.traces S G) := by
    refine FaceLabeling.isShelling_traces (fun σ => ?_) (fun i j hij => ?_)
      (fun i j hij hi hj => ?_) fun i j hij hi hj σ hσj hσi hσS => ?_
    · obtain ⟨j, hj⟩ := h₂ σ
      exact ⟨e j, hj.trans (congrArg F (e.symm_apply_apply j)).ge⟩
    · have hij : (L.trace S (G i) i.2.1).1 ≤ (L.trace S (G j) j.2.1).1 := hij
      refine Subtype.ext (le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_))
      · exact i.2.2 _ h (hij.trans (trace_le _))
      · have hc : (L.traceVert S (G j)).card ≤ (L.traceVert S (G i)).card :=
          ((hlt _ _).mp h).elim le_of_lt fun h => h.1.le
        have hv := L.vert_mono hij
        rw [vert_trace, vert_trace] at hv
        have he := eq_of_le_of_vert_subset (L := L) hij (by
          rw [vert_trace, vert_trace, Finset.eq_of_subset_of_card_le hv hc])
        exact j.2.2 _ h (he ▸ trace_le _)
    · obtain ⟨hne, hrel⟩ := hrel hj
      obtain ⟨k, hk, x, hx, -, h⟩ := hF.exists_opposite_of_hasExchange hS (Q := fun _ => True)
        (T := ∅) hne hrel ((hlt _ _).mp hij) trivial (by
          by_cases h : L.restriction F (e.symm j) ⊆ ∅
          · right
            exact fun k hk =>
              ((hF.restriction_nonempty hk).ne_empty (Finset.subset_empty.mp h)).elim
          · exact Or.inl h)
        (fun k hk _ => let ⟨l, hl, x, hx, ho⟩ := h₃ hk
          ⟨l, hl, trivial, x, hx, ho⟩)
      exact ⟨e k, (hlt _ _).mpr (by rwa [e.symm_apply_apply]), x, hx, fun σ hσ hσS hxσ =>
        (h σ hσ hσS hxσ).trans (congrArg F (e.symm_apply_apply k)).ge⟩
    · obtain ⟨hne, hrel⟩ := hrel hj
      obtain ⟨k, hk, x, hx, hxσ, h⟩ := hF.exists_opposite_of_hasExchange hS (Q := fun k => σ ≤ F k)
        (T := L.vert σ) hne hrel ((hlt _ _).mp hij) hσi (by
          by_cases h : L.restriction F (e.symm j) ⊆ L.vert σ
          · exact Or.inr fun k hk hσk => (hF.exists_lt_iff hσj).mp ⟨k, hk, hσk⟩ h
          · exact Or.inl h)
        (fun k hk hσk => let ⟨l, hl, x, hx, hxσ, ho⟩ := h₄ hk σ hσk hσj
          ⟨l, hl, ho σ hσk hxσ, x, hx, ho⟩)
      exact ⟨e k, (hlt _ _).mpr (by rwa [e.symm_apply_apply]), x, hx, hxσ, fun σ hσ hσS hxσ =>
        (h σ hσ hσS hxσ).trans (congrArg F (e.symm_apply_apply k)).ge⟩
  have : Finite {j // L.IsRelevant S G j} := Subtype.finite
  exact hG.isShellable

end FaceLabeling

/-! ### Abstract simplicial complexes -/

section Abstract

open TauCeti.SetLike PreAbstractSimplicialComplex

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {S : Set ι}

open Classical in
theorem map_subtype_face (σ : {σ : Face K // ((faceLabeling K).vert σ : Set ι) ⊆ S}) :
    (σ.1.1.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = σ.1.1 :=
  Finset.subtype_map_of_mem fun _ hx => σ.2 hx

open Classical in
variable (K S) in
/-- The faces of the restriction of `K` to `S` are the faces of `K` with all vertices in `S`. -/
noncomputable def restrictFaceIso :
    {σ : Face K // ((faceLabeling K).vert σ : Set ι) ⊆ S} ≃o Face (K.restrict S) where
  toFun σ := ⟨σ.1.1.subtype (· ∈ S), (mem_restrict_iff_map _ _ _).mpr
    ((map_subtype_face σ).symm ▸ σ.1.2)⟩
  invFun σ := ⟨⟨_, (mem_restrict_iff_map _ _ _).mp σ.2⟩, fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.2⟩
  left_inv σ := Subtype.ext (Subtype.ext (map_subtype_face σ))
  right_inv σ := Subtype.ext (Finset.map_injective (Function.Embedding.subtype (· ∈ S))
    (Finset.subtype_map_of_mem fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact y.2))
  map_rel_iff' {σ τ} := ⟨fun h x hx => Finset.mem_subtype.mp (h (Finset.mem_subtype (p := (· ∈ S))
    (a := ⟨x, σ.2 hx⟩) |>.mpr hx)), fun h => Finset.subtype_mono h⟩

theorem card_vert_restrictFaceIso (σ : {σ : Face K // ((faceLabeling K).vert σ : Set ι) ⊆ S}) :
    ((faceLabeling (K.restrict S)).vert (restrictFaceIso K S σ)).card =
      (((faceLabeling K).induced S).vert σ).card := by
  classical
  exact (Finset.card_map _).symm.trans (congrArg Finset.card (map_subtype_face σ))

/-- The restriction of `K` to `S` is shellable if and only if the poset of the faces of `K` with all
vertices in `S` is. -/
theorem isNonpureShellable_restrict_iff :
    IsNonpureShellable (K.restrict S) ↔ ((faceLabeling K).induced S).IsShellable :=
  isNonpureShellable_iff_isShellable.trans
    (FaceLabeling.isShellable_iff_of_orderIso _ card_vert_restrictFaceIso).symm

theorem isMax_face_iff {σ : Face K} : IsMax σ ↔ ∀ τ ∈ K, σ.1 ⊆ τ → τ ⊆ σ.1 :=
  ⟨fun h τ hτ hle => h (b := ⟨τ, hτ⟩) hle, fun h τ hle => h τ.1 τ.2 hle⟩

/-- **Induced subcomplexes of abstract simplicial complexes.** Let `K` be shellable, not necessarily
pure, and let `S` be a set of vertices such that a facet `ρ` that contains all vertices of a facet
`τ` with the exception of `x ∈ S` has at least as many vertices in `S` as `τ`, or `τ ∩ S = {x}`.
Then the induced subcomplex of `K` on `S` is shellable. -/
theorem IsNonpureShellable.restrict (hK : IsNonpureShellable K)
    (hS : ∀ τ ∈ K, ∀ ρ ∈ K, (∀ σ ∈ K, τ ⊆ σ → σ ⊆ τ) → (∀ σ ∈ K, ρ ⊆ σ → σ ⊆ ρ) → ∀ x ∈ τ, x ∈ S →
      (τ : Set ι) \ {x} ⊆ ρ → (τ ∩ S : Set ι) = {x} ∨
        (τ ∩ S : Set ι).ncard ≤ (ρ ∩ S : Set ι).ncard) :
    IsNonpureShellable (K.restrict S) := by
  classical
  refine isNonpureShellable_restrict_iff.mpr ((isNonpureShellable_iff_isShellable.mp hK).induced
    fun τ ρ hτ hρ x hx ho => ?_)
  have hc : ∀ τ : Face K, ((faceLabeling K).traceVert S τ : Set ι) = (τ.1 ∩ S : Set ι) :=
    fun τ => by
    ext y
    exact FaceLabeling.mem_traceVert
  obtain ⟨hx, hxS⟩ := FaceLabeling.mem_traceVert.mp hx
  have := hS _ τ.2 _ ρ.2 (isMax_face_iff.mp hτ) (isMax_face_iff.mp hρ) x hx hxS
    (oppositeLE_faceLabeling_iff.mp ho)
  rwa [← hc, ← hc, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.coe_eq_singleton] at this

/-- **Induced subcomplexes, facets with maximal traces.** If `K` is shellable, not necessarily pure,
and for each facet `τ` the set `τ ∩ S` is maximal among the faces with vertices in `S`, the induced
subcomplex of `K` on `S` is shellable. If `τ ∩ S` is empty, the condition says that there are no
such faces. -/
theorem IsNonpureShellable.restrict_of_maximal (hK : IsNonpureShellable K)
    (hS : ∀ τ ∈ K, (∀ σ ∈ K, τ ⊆ σ → σ ⊆ τ) → ∀ ρ ∈ K, (ρ : Set ι) ⊆ S → (τ ∩ S : Set ι) ⊆ ρ →
      ρ ⊆ τ) : IsNonpureShellable (K.restrict S) := by
  classical
  refine isNonpureShellable_restrict_iff.mpr ((isNonpureShellable_iff_isShellable.mp hK).induced
    (FaceLabeling.TracesMaximal.hasExchange fun τ hτ ρ hρ hle => ?_))
  refine hS _ τ.2 (isMax_face_iff.mp hτ) _ ρ.2 hρ fun x hx => ?_
  have h₁ : ({x} : Finset ι) ⊆ τ.1 := Finset.singleton_subset_iff.mpr hx.1
  exact hle ⟨{x}, (K.isRelLowerSet_faces τ.2).2 h₁ (Finset.singleton_nonempty x)⟩ h₁
    (by simpa using hx.2) (Finset.mem_singleton_self x)

/-- **Shellings of induced subcomplexes, by restriction and omitting repetitions.** Let `F` be a
shelling of an abstract simplicial complex, not necessarily pure, such that no nonempty set
`F i ∩ S` is properly contained in another one. Then the sets `F j ∩ S`, without the empty set and
without those that are equal to an earlier one, form a shelling in the given order. -/
theorem IsNonpureShellingOrder.filter {I : Type w} [LinearOrder I] [WellFoundedLT I]
    [DecidablePred (· ∈ S)] {F : I → Finset ι} (hF : IsNonpureShellingOrder F)
    (hS : ∀ i j, ((F i).filter (· ∈ S)).Nonempty → (F i).filter (· ∈ S) ⊆ (F j).filter (· ∈ S) →
      (F i).filter (· ∈ S) = (F j).filter (· ∈ S)) :
    IsNonpureShellingOrder fun j : {j // ((F j).filter (· ∈ S)).Nonempty ∧
      ∀ i < j, (F i).filter (· ∈ S) ≠ (F j).filter (· ∈ S)} => (F j.1).filter (· ∈ S) := by
  refine ⟨fun j => j.2.1, fun i j h => ?_, fun i j hij => ?_⟩
  · have e := hS _ _ i.2.1 h
    exact Subtype.ext (le_antisymm (le_of_not_gt fun hlt => i.2.2 _ hlt e.symm)
      (le_of_not_gt fun hlt => j.2.2 _ hlt e))
  · obtain ⟨k, hk, x, hx, hxi, hsub⟩ := hF.2.2 (show i.1 < j.1 from hij)
    have hsub' : ∀ y ∈ (F j.1).filter (· ∈ S), y ≠ x → y ∈ (F k).filter (· ∈ S) := fun y hy hyx =>
      have hy := Finset.mem_filter.mp hy
      Finset.mem_filter.mpr ⟨hsub ⟨hy.1, hyx⟩, hy.2⟩
    have hxS : x ∈ S := by
      by_contra hxS
      refine j.2.2 k hk (hS _ _ j.2.1 fun y hy => hsub' y hy ?_).symm
      rintro rfl
      exact hxS (Finset.mem_filter.mp hy).2
    have hx' : x ∈ (F j.1).filter (· ∈ S) := Finset.mem_filter.mpr ⟨hx, hxS⟩
    have hxi' : x ∉ (F i.1).filter (· ∈ S) := fun h => hxi (Finset.mem_filter.mp h).1
    by_cases hne : ((F k).filter (· ∈ S)).Nonempty
    · obtain ⟨l, hl, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I))
        {l | (F l).filter (· ∈ S) = (F k).filter (· ∈ S)} ⟨k, rfl⟩
      have hl : (F l).filter (· ∈ S) = (F k).filter (· ∈ S) := hl
      refine ⟨⟨l, hl ▸ hne, fun m hm e => hmin m (e.trans hl) hm⟩,
        (le_of_not_gt (hmin k rfl)).trans_lt hk, x, hx', hxi', fun y hy => ?_⟩
      exact hl.superset (hsub' y hy.1 hy.2)
    · exact ⟨i, hij, x, hx', hxi', fun y hy => (hne ⟨y, hsub' y hy.1 hy.2⟩).elim⟩

end Abstract

end TopComb

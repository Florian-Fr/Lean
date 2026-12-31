module

public import Mathlib.Topology.Coherent
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# Products of increasing unions of compact sets

Let `X` be a Hausdorff space with an increasing sequence of compact subsets `A 0 ⊆ A 1 ⊆ ⋯` whose
union is `X`, and suppose that `X` carries the topology coherent with these subsets. Spaces of this
type are called `k_ω`-spaces. If `Y` with `B 0 ⊆ B 1 ⊆ ⋯` is a second one, then the product topology
of `X × Y` is coherent with the compact subsets `A n × B n`
(`Topology.IsCoherentWith.prod_of_isCompact`). No local compactness is assumed.

## References

* J. Milnor, *Construction of universal bundles I*, Ann. of Math. 63 (1956), 272–284, Lemma 2.1.
* S. P. Franklin, B. V. Smith Thomas, *A survey of `k_ω`-spaces*, Topology Proc. 2 (1977), 111–124.
-/

open Set Topology

namespace Topology.IsCoherentWith

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

/-- In a Hausdorff space a compact subset `C` of a compact set `K` has an open neighbourhood `U`
such that `closure U ∩ K` is contained in a given open neighbourhood `U₀` of `C`. -/
theorem _root_.IsCompact.exists_isOpen_closure_inter_subset {C K U₀ : Set X} (hC : IsCompact C)
    (hK : IsCompact K) (hU₀ : IsOpen U₀) (h : C ⊆ U₀) :
    ∃ U, IsOpen U ∧ C ⊆ U ∧ closure U ∩ K ⊆ U₀ := by
  obtain ⟨U, U', hU, hU', hCU, hKU, hd⟩ := SeparatedNhds.of_isCompact_isCompact hC
    (hK.diff hU₀) (disjoint_left.2 fun x hx hx' ↦ hx'.2 (h hx))
  refine ⟨U, hU, hCU, fun x hx ↦ by_contra fun hx' ↦ ?_⟩
  exact disjoint_left.1 (hd.closure_left hU') hx.1 (hKU ⟨hx.2, hx'⟩)

/-- One step of the construction of a neighbourhood in the product. -/
theorem exists_isOpen_prod_subset {K C : Set X} {L D : Set Y} {t : Set (X × Y)} (hK : IsCompact K)
    (hL : IsCompact L) (ht : IsOpen ((↑) ⁻¹' t : Set ↥(K ×ˢ L))) (hC : IsCompact C)
    (hD : IsCompact D) (hCK : C ⊆ K) (hDL : D ⊆ L) (h : C ×ˢ D ⊆ t) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ C ⊆ U ∧ D ⊆ V ∧ (closure U ∩ K) ×ˢ (closure V ∩ L) ⊆ t := by
  obtain ⟨W, hW, hWt⟩ := isOpen_induced_iff.1 ht
  have hWt' {p : X × Y} (hp : p ∈ K ×ˢ L) : p ∈ W ↔ p ∈ t :=
    Set.ext_iff.1 hWt ⟨p, hp⟩
  obtain ⟨U₀, V₀, hU₀, hV₀, hCU, hDV, hUV⟩ := generalized_tube_lemma hC hD hW
    fun p hp ↦ (hWt' ⟨hCK hp.1, hDL hp.2⟩).2 (h hp)
  obtain ⟨U, hU, hCU', hUK⟩ := hC.exists_isOpen_closure_inter_subset hK hU₀ hCU
  obtain ⟨V, hV, hDV', hVL⟩ := hD.exists_isOpen_closure_inter_subset hL hV₀ hDV
  exact ⟨U, V, hU, hV, hCU', hDV', fun p hp ↦
    (hWt' ⟨hp.1.2, hp.2.2⟩).1 (hUV ⟨hUK hp.1, hVL hp.2⟩)⟩

omit [T2Space X] in
/-- A union of an increasing sequence of sets `C n ⊆ A (n + N)`, each of which is contained in the
interior of the next one relative to the next stage, is open in the coherent topology. -/
theorem isOpen_iUnion_of_stages {A : ℕ → Set X} (hA : Monotone A)
    (hAc : IsCoherentWith (range A)) {N : ℕ} {C U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    (hCU : ∀ n, C n ⊆ U n) (hUC : ∀ n, U n ∩ A (N + (n + 1)) ⊆ C (n + 1)) (hC : Monotone C) :
    IsOpen (⋃ n, C n) := by
  refine hAc.isOpen_iff.2 (forall_mem_range.2 fun m ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  have hx' : (x : X) ∈ U (max n m) := hCU _ (hC (le_max_left n m) hn)
  filter_upwards [((hU (max n m)).preimage continuous_subtype_val).mem_nhds hx'] with y hy
  exact mem_iUnion.2 ⟨_, hUC (max n m) ⟨hy, hA (by omega) y.2⟩⟩

/-- **Products of `k_ω`-spaces.** Let the Hausdorff spaces `X` and `Y` carry the topologies coherent
with increasing sequences `A n` and `B n` of compact subsets which cover them. Then the product
topology of `X × Y` is coherent with the subsets `A n × B n`. -/
theorem prod_of_isCompact {A : ℕ → Set X} {B : ℕ → Set Y} (hA : Monotone A) (hB : Monotone B)
    (hAk : ∀ n, IsCompact (A n)) (hBk : ∀ n, IsCompact (B n)) (hAc : IsCoherentWith (range A))
    (hBc : IsCoherentWith (range B)) (hAX : ⋃ n, A n = univ) (hBY : ⋃ n, B n = univ) :
    IsCoherentWith (range fun n ↦ A n ×ˢ B n) := by
  refine ⟨fun t ht ↦ isOpen_iff_mem_nhds.2 fun ⟨x, y⟩ hxy ↦ ?_⟩
  obtain ⟨n₁, h₁⟩ := mem_iUnion.1 (hAX ▸ mem_univ x)
  obtain ⟨n₂, h₂⟩ := mem_iUnion.1 (hBY ▸ mem_univ y)
  let N := max n₁ n₂
  -- The pairs of compact subsets of the stage `N + n` with product contained in `t`.
  let P (n : ℕ) := {q : Set X × Set Y // IsCompact q.1 ∧ IsCompact q.2 ∧ q.1 ⊆ A (N + n) ∧
    q.2 ⊆ B (N + n) ∧ q.1 ×ˢ q.2 ⊆ t}
  have hstep (n : ℕ) (q : P n) : ∃ U V, IsOpen U ∧ IsOpen V ∧ q.1.1 ⊆ U ∧ q.1.2 ⊆ V ∧
      (closure U ∩ A (N + (n + 1))) ×ˢ (closure V ∩ B (N + (n + 1))) ⊆ t :=
    exists_isOpen_prod_subset (hAk _) (hBk _) (ht _ (mem_range_self (N + (n + 1)))) q.2.1 q.2.2.1
      (q.2.2.2.1.trans (hA (by omega))) (q.2.2.2.2.1.trans (hB (by omega))) q.2.2.2.2.2
  choose U V hU hV hCU hDV hUV using hstep
  let next (n : ℕ) (q : P n) : P (n + 1) :=
    ⟨(closure (U n q) ∩ A (N + (n + 1)), closure (V n q) ∩ B (N + (n + 1))),
      (hAk _).inter_left isClosed_closure, (hBk _).inter_left isClosed_closure,
      inter_subset_right, inter_subset_right, hUV n q⟩
  let q₀ : P 0 := ⟨({x}, {y}), isCompact_singleton, isCompact_singleton,
    singleton_subset_iff.2 (hA (by omega) h₁), singleton_subset_iff.2 (hB (by omega) h₂),
    by rwa [singleton_prod_singleton, singleton_subset_iff]⟩
  let q (n : ℕ) : P n := Nat.rec q₀ next n
  have hC : Monotone fun n ↦ (q n).1.1 := monotone_nat_of_le_succ fun n ↦
    subset_inter ((hCU n (q n)).trans subset_closure) ((q n).2.2.2.1.trans (hA (by omega)))
  have hD : Monotone fun n ↦ (q n).1.2 := monotone_nat_of_le_succ fun n ↦
    subset_inter ((hDV n (q n)).trans subset_closure) ((q n).2.2.2.2.1.trans (hB (by omega)))
  have hCo : IsOpen (⋃ n, (q n).1.1) := isOpen_iUnion_of_stages hA hAc (fun n ↦ hU n (q n))
    (fun n ↦ hCU n (q n)) (fun n ↦ inter_subset_inter_left _ subset_closure) hC
  have hDo : IsOpen (⋃ n, (q n).1.2) := isOpen_iUnion_of_stages hB hBc (fun n ↦ hV n (q n))
    (fun n ↦ hDV n (q n)) (fun n ↦ inter_subset_inter_left _ subset_closure) hD
  refine Filter.mem_of_superset ((hCo.prod hDo).mem_nhds
    ⟨mem_iUnion.2 ⟨0, rfl⟩, mem_iUnion.2 ⟨0, rfl⟩⟩) fun p hp ↦ ?_
  obtain ⟨m, hm⟩ := mem_iUnion.1 hp.1
  obtain ⟨n, hn⟩ := mem_iUnion.1 hp.2
  exact (q (max m n)).2.2.2.2.2 ⟨hC (le_max_left m n) hm, hD (le_max_right m n) hn⟩

end Topology.IsCoherentWith

import SphericalRips.RipsTightCode
import TopComb.Planar.TopologicalMinors
import TopComb.Planar.Minors

/-!
# `K_{3,3}` minors from the leaf certificates

Manuscript, Appendix A, property (4): the bipartite double cover of the tight graph is planar.
A leaf certificate `LC.k33 bs` of the graph enumeration (`RipsTightCode`) lists six branch sets
of the double cover (on the vertices `0, …, 2q-1`); `k33B` checks that they are disjoint,
connected (every vertex after the first is joined to an earlier one) and that each of the first
three is joined to each of the last three. Then `K_{3,3}` is a minor of the double cover
(`isMinorOf_k33`), and of every graph that receives the double cover injectively, so such a
graph is not planar (Kuratowski, easy half: `TopComb.not_isMinorOf_completeBipartite`).
-/

namespace SphericalRips.TightEnum

open Set SimpleGraph

/-- The bipartite double cover of the graph `b`, as a graph on `ℕ` (the vertices `≥ 2q` are
isolated). -/
def covG (q : ℕ) (b : ℕ → Bool) : SimpleGraph ℕ where
  Adj u v := covAdj q b u v = true
  symm := ⟨fun u v h => by
    change covAdj q b u v = true at h
    unfold covAdj at h ⊢
    rw [Bool.or_comm]; exact h⟩
  loopless := ⟨fun u h => by
    change covAdj q b u u = true at h
    simp only [covAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega⟩

theorem connB_reach {q : ℕ} {b : ℕ → Bool} {s : Set ℕ} (v₀ : ℕ) (hv₀ : v₀ ∈ s) :
    ∀ (l pre : List ℕ), connB q b pre l = true → ∀ (hs : ∀ x ∈ pre ++ l, x ∈ s),
      (∀ x (hx : x ∈ pre), ((covG q b).induce s).Reachable ⟨v₀, hv₀⟩
        ⟨x, hs x (List.mem_append_left _ hx)⟩) →
      ∀ x (hx : x ∈ pre ++ l), ((covG q b).induce s).Reachable ⟨v₀, hv₀⟩ ⟨x, hs x hx⟩
  | [], pre, _, hs, hpre, x, hx => hpre x (by simpa using hx)
  | v :: l, pre, h, hs, hpre, x, hx => by
    simp only [connB, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨u, hu, huv⟩, h⟩ := h
    have hvs : v ∈ s := hs v (by simp)
    have hv : ((covG q b).induce s).Reachable ⟨v₀, hv₀⟩ ⟨v, hvs⟩ := by
      refine (hpre u hu).trans (Adj.reachable ?_)
      simp only [comap_adj, Function.Embedding.coe_subtype]
      exact huv
    have hs' : ∀ y ∈ (pre ++ [v]) ++ l, y ∈ s := fun y hy => hs y (by simpa using hy)
    exact connB_reach v₀ hv₀ l (pre ++ [v]) h hs'
      (fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · exact hpre y hy
        · simp only [List.mem_singleton] at hy; subst hy; exact hv)
      x (by simpa using hx)

/-- A branch set certified by `branchB` induces a connected subgraph of the double cover. -/
theorem connected_of_branchB {q : ℕ} {b : ℕ → Bool} {B : List ℕ} (h : branchB q b B = true) :
    ((covG q b).induce {x | x ∈ B}).Connected := by
  cases B with
  | nil => simp [branchB] at h
  | cons v₀ l =>
    simp only [branchB] at h
    have hv₀ : v₀ ∈ {x | x ∈ v₀ :: l} := by simp
    have hall : ∀ y : {x | x ∈ v₀ :: l},
        ((covG q b).induce {x | x ∈ v₀ :: l}).Reachable ⟨v₀, hv₀⟩ y := by
      rintro ⟨y, hy⟩
      exact connB_reach v₀ hv₀ l [v₀] h (fun x hx => by simpa using hx)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl) y (by simpa using hy)
    have : Nonempty {x | x ∈ v₀ :: l} := ⟨⟨v₀, hv₀⟩⟩
    exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

/-- The index of a vertex of `K_{3,3}` among the six branch sets. -/
def k33Idx : Fin 3 ⊕ Fin 3 → ℕ
  | Sum.inl i => i
  | Sum.inr j => 3 + j

theorem k33Idx_lt (w : Fin 3 ⊕ Fin 3) : k33Idx w < 6 := by
  cases w <;> simp only [k33Idx] <;> omega

theorem k33Idx_injective : Function.Injective k33Idx := by
  rintro (i | i) (j | j) h <;> simp only [k33Idx] at h <;> first | omega | (congr 1; omega)

theorem nodupB_iff' (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons x l ih => simp [nodupB, ih, List.nodup_cons]

/-- **A `K_{3,3}` minor from a leaf certificate.** If `k33B q b bs` holds and `φ` maps the double
cover of `b` injectively to a graph `H`, preserving edges, then `K_{3,3}` is a minor of `H`. -/
theorem isMinorOf_k33 {q : ℕ} {b : ℕ → Bool} {bs : List (List ℕ)} (h : k33B q b bs = true)
    {V : Type*} {H : SimpleGraph V} (φ : ℕ → V)
    (hφ : ∀ u < 2 * q, ∀ v < 2 * q, φ u = φ v → u = v)
    (hadj : ∀ u v, covAdj q b u v = true → H.Adj (φ u) (φ v)) :
    TopComb.IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) H := by
  simp only [k33B, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    nodupB_iff'] at h
  obtain ⟨⟨⟨hlen, hall⟩, hnd⟩, hcross⟩ := h
  let B : Fin 3 ⊕ Fin 3 → Set ℕ := fun w => {x | x ∈ bs.getD (k33Idx w) []}
  have hmem : ∀ w, bs.getD (k33Idx w) [] ∈ bs := fun w => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k33Idx_lt w)]
    exact List.getElem_mem _
  have hlt : ∀ w, ∀ x ∈ B w, x < 2 * q := fun w x hx => (hall _ (hmem w)).1 x hx
  refine TopComb.isMinorOf_of_injOn (G := covG q b) (B := B)
    (fun w => connected_of_branchB (hall _ (hmem w)).2) ?_ ?_ φ ?_ ?_
  · intro w w' hww'
    have hne : k33Idx w ≠ k33Idx w' := fun e => hww' (k33Idx_injective e)
    have hpw := (List.nodup_flatten.1 hnd).2
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    simp only [B, Set.mem_ofPred_eq] at hx hx'
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k33Idx_lt w)] at hx
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k33Idx_lt w')] at hx'
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact (List.pairwise_iff_getElem.1 hpw _ _ _ _ hl) hx hx'
    · exact (List.pairwise_iff_getElem.1 hpw _ _ _ _ hl) hx' hx
  · have key : ∀ i j : Fin 3, ∃ v ∈ B (Sum.inl i), ∃ v' ∈ B (Sum.inr j), (covG q b).Adj v v' := by
      intro i j
      have := hcross i (by fin_cases i <;> simp) (3 + j) (by fin_cases j <;> simp)
      simp only [crossB, List.any_eq_true] at this
      obtain ⟨v, hv, v', hv', hvv'⟩ := this
      exact ⟨v, hv, v', hv', hvv'⟩
    rintro (i | i) (j | j) hij
    · simp at hij
    · exact key i j
    · obtain ⟨v, hv, v', hv', hvv'⟩ := key j i
      exact ⟨v', hv', v, hv, hvv'.symm⟩
    · simp at hij
  · intro x hx y hy hxy
    obtain ⟨w, hxw⟩ := Set.mem_iUnion.1 hx
    obtain ⟨w', hyw⟩ := Set.mem_iUnion.1 hy
    exact hφ x (hlt w x hxw) y (hlt w' y hyw) hxy
  · intro x _ y _ hxy
    exact hadj x y hxy

end SphericalRips.TightEnum

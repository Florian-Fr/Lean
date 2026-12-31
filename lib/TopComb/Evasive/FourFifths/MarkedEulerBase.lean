module

public import TopComb.Evasive.FourFifths.MarkedCore
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

open TopComb Finset
namespace TopComb.Evasive.FiveBlocks

theorem mask_lor (n a b : ℕ) : mask n (a ||| b) = mask n a ∪ mask n b := by
  ext i
  simp [mask]

theorem graph_lor (a b : ℕ) : graph (a ||| b) = graph a ∪ graph b := by
  simp [graph, mask_lor, Finset.map_union]

@[simp] theorem graph_zero : graph 0 = ∅ := by decide

def signedTerms : List ℕ → List (ℕ × ℤ)
  | [] => [(0,1)]
  | g :: gs => signedTerms gs ++ (signedTerms gs).map (fun t => (g ||| t.1, -t.2))

def termSum (f : ℕ → ℤ) (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => t.2 * f t.1).sum

theorem termSum_cons (g : ℕ) (gs : List ℕ) (F : Finset E → ℤ) :
    termSum (fun a => F (graph a)) (signedTerms (g::gs)) =
      termSum (fun a => F (graph a)) (signedTerms gs) -
      termSum (fun a => F (graph g ∪ graph a)) (signedTerms gs) := by
  rw [signedTerms]
  unfold termSum
  rw [List.map_append, List.sum_append, List.map_map]
  have h : (List.map ((fun t : ℕ × ℤ => t.2 * F (graph t.1)) ∘
      fun t : ℕ × ℤ => (g ||| t.1, -t.2)) (signedTerms gs)).sum =
      -(List.map (fun t : ℕ × ℤ => t.2 * F (graph g ∪ graph t.1)) (signedTerms gs)).sum := by
    generalize signedTerms gs = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [Function.comp_def, graph_lor, neg_mul] at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring
  rw [h]
  ring

theorem signedTerms_sum (l : List ℕ) (hn : (l.map graph).Nodup) (F : Finset E → ℤ) :
    (∑ J ∈ (l.map graph).toFinset.powerset, (-1:ℤ)^J.card * F (J.biUnion id)) =
      termSum (fun a => F (graph a)) (signedTerms l) := by
  induction l generalizing F with
  | nil =>
    simp [signedTerms, termSum]
  | cons g gs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.toFinset_cons, Finset.sum_powerset_insert (by simpa using hn.1)]
    rw [ih hn.2 F, termSum_cons]
    have haux : (∑ J ∈ (gs.map graph).toFinset.powerset,
        (-1 : ℤ) ^ (insert (graph g) J).card * F ((insert (graph g) J).biUnion id)) =
      -(∑ J ∈ (gs.map graph).toFinset.powerset,
        (-1 : ℤ)^J.card * F (graph g ∪ J.biUnion id)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro J hJ
      have hnot : graph g ∉ J := by
        intro hh
        exact hn.1 (List.mem_toFinset.1 (Finset.mem_powerset.1 hJ hh))
      rw [Finset.card_insert_of_notMem hnot, Finset.biUnion_insert, pow_succ]
      simp only [id_eq]
      ring
    rw [haux, ih hn.2 (fun H => F (graph g ∪ H))]
    ring

theorem euler_from_orbits {v : Value} (h : MarkedAxioms v)
    (x : ℕ) (e : Equiv.Perm (Fin 5)) (l : List ℕ)
    (hX : (marks x).Nonempty) (hXp : marks x ≠ Finset.univ)
    (hpres : (marks x).map e.toEmbedding = marks x)
    (horb : orbitPerm e (l.map graph).toFinset)
    (hn : (l.map graph).Nodup) :
    termSum (fun g => if stateVal v (g,x) then 1 else 0) (signedTerms l) = 0 := by
  have he := h.euler (marks x) hX hXp e (l.map graph).toFinset hpres horb
  rw [signedTerms_sum l hn (fun H => if v H (marks x) then 1 else 0)] at he
  exact he

end TopComb.Evasive.FiveBlocks

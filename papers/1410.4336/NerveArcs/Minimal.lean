module

public import NerveArcs.DiscreteArcs

import Mathlib.Data.Finset.Sort

/-!
# Minimal nerves of finite circular arcs

Restricting a family of circular arcs to its opening endpoints preserves the nerve. For a minimal
nerve the opening endpoints are distinct. After ordering them, an arc with a strictly shorter
successor would contain that successor and give a dominated vertex. All lengths are therefore
equal, giving the complexes `N(n,k)` of arXiv:1410.4336, Proposition 9.2.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve TopComb.Nerve.Circular
open Fin.NatCast

namespace NerveArcs

variable {ι κ : Type*} {m : ℕ}

/-- Simplicial equivalences preserve domination. -/
theorem dominated_of_simplicialEquiv {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {i j : ι} (h : Dominated K i j) : Dominated L (e i) (e j) := by
  classical
  refine ⟨fun he => h.1 (e.toEquiv.injective he), fun s hs hi => ?_⟩
  let t := s.map e.toEquiv.symm.toEmbedding
  have ht : t ∈ K := (e.symm.map_mem_iff s).mpr hs
  have hit : i ∈ t := by
    exact Finset.mem_map.mpr ⟨e i, hi, e.toEquiv.symm_apply_apply i⟩
  have hmap : t.map e.toEquiv.toEmbedding = s := by
    ext v
    simp [t]
  have he := (e.map_mem_iff (insert j t)).mpr (h.2 t ht hit)
  rw [Finset.map_insert, hmap] at he
  exact he

theorem isMinimal_of_simplicialEquiv {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (h : IsMinimal L) : IsMinimal K := by
  intro i j hij
  exact h (e i) (e j) (dominated_of_simplicialEquiv e hij)

/-- Relabeling the members of an arc family relabels its nerve. -/
def discreteNerveEquiv [NeZero m] (e : ι ≃ κ) (a : κ → Fin m) (k : κ → ℕ) :
    SimplicialEquiv (discreteNerve (a ∘ e) (k ∘ e)).toPreAbstractSimplicialComplex
      (discreteNerve a k).toPreAbstractSimplicialComplex where
  toEquiv := e
  map_mem_iff' s := by
    classical
    change s.map e.toEmbedding ∈ discreteNerve a k ↔
      s ∈ discreteNerve (a ∘ e) (k ∘ e)
    rw [mem_discreteNerve, mem_discreteNerve]
    simp only [Finset.map_nonempty, Finset.forall_mem_map, Function.Embedding.coeFn_mk,
      Function.comp_apply]

/-- **Proposition 9.2 of arXiv:1410.4336, for discrete arcs.** A minimal nerve of nonempty
circular intervals is isomorphic to `N(n,k)`, with `n` the number of intervals and `k < n`. -/
theorem minimal_discreteNerve_card [Fintype ι] [Nonempty ι] [NeZero m]
    {a : ι → Fin m} {k : ι → ℕ} (hmin : IsMinimal (discreteNerve a k)) :
    ∃ hn : NeZero (Fintype.card ι), ∃ l < Fintype.card ι,
      Nonempty (SimplicialEquiv (discreteNerve a k).toPreAbstractSimplicialComplex
        (@nervePre (Fintype.card ι) l hn)) := by
  classical
  have ha := injective_start_of_minimal hmin
  let : LinearOrder ι := LinearOrder.lift' a ha
  let n := Fintype.card ι
  let : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e := (Fintype.orderIsoFinOfCardEq ι (rfl : Fintype.card ι = n)).toEquiv
  let f : Fin n → Fin m := a ∘ e
  have hf : StrictMono f := by
    intro i j hij
    exact (Fintype.orderIsoFinOfCardEq ι (rfl : Fintype.card ι = n)).strictMono hij
  choose l hln hl using fun i : Fin n => exists_restricted_length hf i (k (e i))
  have heq : discreteNerve f (k ∘ e) = discreteNerve (id : Fin n → Fin n) l := by
    apply SetLike.ext
    intro s
    rw [mem_discreteNerve_iff_start, mem_discreteNerve_iff_start]
    exact and_congr_right fun _ => exists_congr fun j => forall_congr' fun i =>
      forall_congr' fun _ => hl i j
  have hm : IsMinimal (discreteNerve (id : Fin n → Fin n) l) := by
    rw [← heq]
    exact isMinimal_of_simplicialEquiv (discreteNerveEquiv e a k) hmin
  have hlconst : l = fun _ => l 0 := by
    funext i
    exact length_eq_of_minimal hm i 0
  have hmodel : discreteNerve f (k ∘ e) = nerveComplex n (l 0) := by
    rw [heq, hlconst]
    exact discreteNerve_id_eq (hln 0)
  refine ⟨inferInstance, l 0, hln 0, ⟨{ toEquiv := e.symm, map_mem_iff' := ?_ }⟩⟩
  intro s
  change s.map e.symm.toEmbedding ∈ nerveComplex n (l 0) ↔ s ∈ discreteNerve a k
  rw [← hmodel]
  exact (discreteNerveEquiv e a k).symm.map_mem_iff s

theorem minimal_discreteNerve [Fintype ι] [Nonempty ι] [NeZero m]
    {a : ι → Fin m} {k : ι → ℕ} (hmin : IsMinimal (discreteNerve a k)) :
    ∃ n, ∃ hn : NeZero n, ∃ l < n,
      Nonempty (SimplicialEquiv (discreteNerve a k).toPreAbstractSimplicialComplex
        (@nervePre n l hn)) := by
  obtain ⟨hn, l, hl, e⟩ := minimal_discreteNerve_card hmin
  exact ⟨Fintype.card ι, hn, l, hl, e⟩

end NerveArcs

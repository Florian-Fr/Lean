module

public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Weak homotopy equivalences and compact subsets

Spheres and their homotopies have compact images. So a map `f : X → Y` is a weak homotopy
equivalence if arbitrarily large compact subsets of `X` and `Y` lie in subspaces `X'` and `Y'` for
which `f` restricts to a weak homotopy equivalence `X' → Y'`
(`TopComb.isWeakHomotopyEquivalence_of_isCompact`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1.
-/

@[expose] public section

open Set Topology
open scoped Topology.Homotopy unitInterval

namespace TopComb

universe u v

/-- A map whose image lies in the image of an embedding factors through the embedding. -/
theorem exists_comp_eq_of_range_subset {K Y Y' : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    [TopologicalSpace Y'] {j : C(Y', Y)} (hj : IsEmbedding j) (p : C(K, Y))
    (hp : range p ⊆ range j) : ∃ p' : C(K, Y'), j.comp p' = p := by
  choose g hg using fun z => hp (mem_range_self z)
  refine ⟨⟨g, hj.continuous_iff.2 ?_⟩, ContinuousMap.ext hg⟩
  exact (funext hg : j ∘ g = p) ▸ p.continuous

/-- A generalized loop whose image lies in the image of an embedding is the image of a generalized
loop. -/
theorem exists_genLoop_map_eq {Y Y' N : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    {j : C(Y', Y)} (hj : IsEmbedding j) {y : Y} {y' : Y'} (hy : j y' = y) (p : Ω^ N Y y)
    (hp : range p.1 ⊆ range j) : ∃ p' : Ω^ N Y' y', GenLoop.map j hy p' = p := by
  obtain ⟨p', hp'⟩ := exists_comp_eq_of_range_subset hj p.1 hp
  have h : ∀ z, j (p' z) = p.1 z := fun z => DFunLike.congr_fun hp' z
  exact ⟨⟨p', fun z hz => hj.injective ((h z).trans ((p.2 z hz).trans hy.symm))⟩,
    Subtype.ext (ContinuousMap.ext fun z => (GenLoop.map_apply j hy _ z).trans (h z))⟩

/-- **Weak homotopy equivalences are detected by compact subsets.** Let `f : X → Y` be a map such
that for all compact sets `s ⊆ X` and `t ⊆ Y` there are subspaces `X' → X` and `Y' → Y` that contain
`s` and `t`, and `f` restricts to a weak homotopy equivalence `X' → Y'`. Then `f` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_of_isCompact {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y))
    (h : ∀ (s : Set X) (t : Set Y), IsCompact s → IsCompact t →
      ∃ (X' : Type u) (_ : TopologicalSpace X') (Y' : Type v) (_ : TopologicalSpace Y')
        (i : C(X', X)) (j : C(Y', Y)) (f' : C(X', Y')), IsEmbedding i ∧ IsEmbedding j ∧
          f.comp i = j.comp f' ∧ s ⊆ range i ∧ t ⊆ range j ∧ f'.IsWeakHomotopyEquivalence) :
    f.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨X', _, Y', _, i, j, f', -, -, hc, -, ht, hf'⟩ := h ∅ {y} isCompact_empty
      isCompact_singleton
    obtain ⟨y', rfl⟩ := ht rfl
    obtain ⟨x', hx'⟩ := hf'.exists_joined y'
    refine ⟨i x', ?_⟩
    rw [show f (i x') = j (f' x') from DFunLike.congr_fun hc x']
    exact hx'.map j.continuous
  bijective n x := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h p => ?_
      induction b using Quotient.inductionOn with | h q => ?_
      rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at hab
      obtain ⟨H⟩ : (GenLoop.map f rfl p).1.HomotopicRel (GenLoop.map f rfl q).1
        (Cube.boundary (Fin n)) := Quotient.exact hab
      obtain ⟨X', _, Y', _, i, j, f', hi, hj, hc, hs, ht, hf'⟩ :=
        h ({x} ∪ range p.1 ∪ range q.1) (range H.toContinuousMap)
          ((isCompact_singleton.union (isCompact_range p.1.continuous)).union
            (isCompact_range q.1.continuous)) (isCompact_range H.toContinuousMap.continuous)
      obtain ⟨x', rfl⟩ := hs (Or.inl (Or.inl rfl))
      obtain ⟨p', rfl⟩ := exists_genLoop_map_eq hi (rfl : i x' = i x') p
        fun z hz => hs (Or.inl (Or.inr hz))
      obtain ⟨q', rfl⟩ := exists_genLoop_map_eq hi (rfl : i x' = i x') q
        fun z hz => hs (Or.inr hz)
      obtain ⟨H', hH'⟩ := exists_comp_eq_of_range_subset hj H.toContinuousMap ht
      have hH : ∀ z, j (H' z) = H z := fun z => DFunLike.congr_fun hH' z
      have hc' : ∀ z, f (i z) = j (f' z) := fun z => DFunLike.congr_fun hc z
      have hl : ∀ (r : Ω^ (Fin n) X' x') (z : Fin n → I),
          (GenLoop.map f rfl (GenLoop.map i rfl r)).1 z = j ((GenLoop.map f' rfl r).1 z) :=
        fun r z => by
          have h₁ := congrArg f (GenLoop.map_apply i rfl r z)
          have h₂ := congrArg j (GenLoop.map_apply f' rfl r z).symm
          exact (GenLoop.map_apply f rfl _ z).trans (h₁.trans ((hc' _).trans h₂))
      have key : (⟦p'⟧ : HomotopyGroup (Fin n) X' x') = ⟦q'⟧ := by
        refine (hf'.bijective n x').1 ?_
        rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
        refine Quotient.sound ⟨⟨⟨H', fun z => hj.injective ?_, fun z => hj.injective ?_⟩, ?_⟩⟩
        · exact (hH _).trans ((H.apply_zero z).trans (hl p' z))
        · exact (hH _).trans ((H.apply_one z).trans (hl q' z))
        · intro t z hz
          exact hj.injective ((hH _).trans ((H.eq_fst t hz).trans (hl p' z)))
      exact congrArg (HomotopyGroup.map i rfl) key
    · intro b
      induction b using Quotient.inductionOn with | h p => ?_
      obtain ⟨X', _, Y', _, i, j, f', hi, hj, hc, hs, ht, hf'⟩ :=
        h {x} (range p.1) isCompact_singleton (isCompact_range p.1.continuous)
      obtain ⟨x', rfl⟩ := hs rfl
      have hx : j (f' x') = f (i x') := (DFunLike.congr_fun hc x').symm
      obtain ⟨p', rfl⟩ := exists_genLoop_map_eq hj hx p ht
      obtain ⟨a, ha⟩ := (hf'.bijective n x').2 ⟦p'⟧
      refine ⟨HomotopyGroup.map i rfl a, ?_⟩
      have h1 := congrArg (HomotopyGroup.map j hx) ha
      rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_mk] at h1
      rw [HomotopyGroup.map_comp_apply, ← h1]
      exact HomotopyGroup.map_congr hc _ _ a

end TopComb

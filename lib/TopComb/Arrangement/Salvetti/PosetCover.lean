module

public import Mathlib.Topology.Metrizable.Basic
public import TopComb.Nerve.OpenGluing
public import TopComb.Nerve.UpperFiber

/-!
# Order complexes of stratifying posets

Let `P` be a finite poset, and let `U p`, for `p ∈ P`, be nonempty open subsets of a metrizable
space such that `U q ⊆ U p` for `p ≤ q`, and such that every point of `U p ∩ U q` lies in `U r` for
some `r ≥ p, q`. For a stratification with strata `S p`, these are the open stars
`U p = ⋃ q ≥ p, S q`. If all nonempty intersections of the sets `U p` are contractible, for example
if they are convex, then the union of the sets `U p` is homotopy equivalent to the order complex
of `P`.

The proof is an induction on the number of elements of `P`. By the nerve lemma the union is homotopy
equivalent to the nerve, which is the complex of the subsets of `P` that have an upper bound. The
upper bounds of a set `A` form a poset for the cover of `⋂ p ∈ A, U p`, so by induction their order
complex is contractible, and Quillen's fiber lemma compares the nerve with the order complex.

## Main results

* `TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_poset`: the theorem above.
* `TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_poset_convex`: the version for convex sets.
* `TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_upperBounds`: the comparison of the order complex
  of a finite poset with the complex of the subsets that have an upper bound.

## References

* M. C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*, Duke
  Math. J. 33 (1966), 465–474.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128.
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Nerve

universe u v

section Combinatorial

variable {P : Type v} [PartialOrder P] [Finite P]

/-- **The complex of the subsets with an upper bound.** Let `P` be a finite poset and let `K` be the
simplicial complex of the nonempty subsets of `P` that have an upper bound. If for every simplex
`A` of `K` the poset of the upper bounds of `A` has a contractible order complex, then the order
complex of `P` is homotopy equivalent to `K`. -/
theorem nonempty_homotopyEquiv_nerve_of_upperBounds (K : AbstractSimplicialComplex P)
    (hK : ∀ A : Finset P, A ∈ K ↔ A.Nonempty ∧ ∃ r, ∀ a ∈ A, a ≤ r)
    (hc : ∀ A ∈ K, ContractibleSpace (orderComplex {r : P // ∀ a ∈ A, a ≤ r}).Realization) :
    Nonempty ((orderComplex P).Realization ≃ₕ K.Realization) := by
  classical
  have := Fintype.ofFinite P
  let F := {A : Finset P // A ∈ K}
  let Z := {z : F × P // ∀ a ∈ z.1.1, a ≤ z.2}
  have : Finite F := Subtype.finite
  let α : Z →o F := ⟨fun z => z.1.1, fun _ _ h => h.1⟩
  let β : Z →o P := ⟨fun z => z.1.2, fun _ _ h => h.2⟩
  -- The set of all elements below `r`, with the upper bound `r`.
  have hdown : ∀ r : P, (Finset.univ.filter (· ≤ r) : Finset P) ∈ K := fun r =>
    (hK _).2 ⟨⟨r, by simp⟩, r, by simp⟩
  let top : P → Z := fun r => ⟨(⟨_, hdown r⟩, r), by simp⟩
  have htop : ∀ (r : P) (z : Z), z.1.2 ≤ r → z ≤ top r := fun r z h =>
    ⟨fun a ha => by simpa [top] using (z.2 a ha).trans h, h⟩
  obtain ⟨e₁, -⟩ := exists_homotopyEquiv_orderComplexMap β fun r =>
    contractibleSpace_realization_orderComplex_of_forall_le
      (⟨top r, le_refl r⟩ : {z : Z // β z ≤ r}) fun z => htop r z.1 z.2
  obtain ⟨e₂, -⟩ := exists_homotopyEquiv_orderComplexMap_of_ge α fun A => by
    have := hc A.1 A.2
    let γ : {z : Z // A ≤ α z} →o {r : P // ∀ a ∈ A.1, a ≤ r} :=
      ⟨fun z => ⟨z.1.1.2, fun a ha => z.1.2 a (z.2 ha)⟩, fun _ _ h => h.2⟩
    obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap γ fun r =>
      contractibleSpace_realization_orderComplex_of_forall_le
        (⟨⟨top r.1, fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ a, r.2 a ha⟩⟩, le_refl r⟩ :
          {z : {z : Z // A ≤ α z} // γ z ≤ r}) fun z => htop r.1 z.1.1 z.2
    exact e.contractibleSpace
  exact ⟨e₁.symm.trans (e₂.trans
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K).toHomotopyEquiv)⟩

end Combinatorial

variable {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]

/-- **The order complex of a stratifying poset.** Let `P` be a finite poset and let `U p`, `p ∈ P`,
be nonempty open subsets of a metrizable space with `U q ⊆ U p` for `p ≤ q`, such that every point
of `U p ∩ U q` lies in `U r` for some `r` above `p` and `q`. If all nonempty intersections of the
sets `U p` are contractible, then the order complex of `P` is homotopy equivalent to the union of
the sets `U p`. -/
theorem nonempty_homotopyEquiv_iUnion_of_poset {P : Type v} [PartialOrder P] [Finite P]
    {U : P → Set X} (hU : ∀ p, IsOpen (U p)) (hne : ∀ p, (U p).Nonempty) (hanti : Antitone U)
    (hbase : ∀ p q, ∀ x ∈ U p, x ∈ U q → ∃ r, p ≤ r ∧ q ≤ r ∧ x ∈ U r)
    (hcontr : ∀ J : Finset P, J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, U i)) :
    Nonempty ((orderComplex P).Realization ≃ₕ ↥(⋃ p, U p)) := by
  classical
  induction hn : Nat.card P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  subst hn
  -- Points in the intersection for `A` lie in `U r` for an upper bound `r` of `A`.
  have hbase' : ∀ A : Finset P, A.Nonempty → ∀ x ∈ ⋂ i ∈ A, U i,
      ∃ r, (∀ a ∈ A, a ≤ r) ∧ x ∈ U r := by
    intro A hA
    induction hA using Finset.Nonempty.cons_induction with
    | singleton a => exact fun x hx => ⟨a, by simp, by simpa using hx⟩
    | cons a A ha hA ih =>
      intro x hx
      rw [Finset.cons_eq_insert, Finset.set_biInter_insert] at hx
      obtain ⟨r, hr, hxr⟩ := ih x hx.2
      obtain ⟨t, h1, h2, h3⟩ := hbase a r x hx.1 hxr
      refine ⟨t, fun b hb => ?_, h3⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      exacts [h1, (hr b hb).trans h2]
  let U' : P → Set ↥(⋃ p, U p) := fun p => Subtype.val ⁻¹' U p
  have hsub : ∀ p, U p ⊆ ⋃ p, U p := subset_iUnion U
  have hne' : ∀ p, (U' p).Nonempty := fun p =>
    let ⟨x, hx⟩ := hne p
    ⟨⟨x, hsub p hx⟩, hx⟩
  have himage : ∀ J : Finset P, J.Nonempty →
      Subtype.val '' (⋂ i ∈ J, U' i) = ⋂ i ∈ J, U i := fun J ⟨j, hj⟩ => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [U'] using hy
    · intro hx
      exact ⟨⟨x, hsub j (mem_iInter₂.1 hx j hj)⟩, by simpa [U'] using hx, rfl⟩
  have := (Topology.IsEmbedding.subtypeVal (p := (· ∈ ⋃ p, U p))).metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric ↥(⋃ p, U p)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_nerve_of_isOpen_cover (U := U') hne'
    (fun p => (hU p).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x =>
      let ⟨p, hp⟩ := mem_iUnion.1 x.2
      mem_iUnion.2 ⟨p, hp⟩) fun J hJ h => by
      have h1 := himage J hJ
      have := hcontr J hJ (h1 ▸ h.image _)
      rw [← h1] at this
      exact (Topology.IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_nerve_of_upperBounds
    (AbstractSimplicialComplex.nerve U' hne') (fun A => by
      refine and_congr_right fun hA => ?_
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨r, hr, -⟩ := hbase' A hA x (himage A hA ▸ mem_image_of_mem _ hx)
        exact ⟨r, hr⟩
      · rintro ⟨r, hr⟩
        obtain ⟨x, hx⟩ := hne' r
        exact ⟨x, mem_iInter₂.2 fun a ha => hanti (hr a ha) hx⟩) fun A hA => by
      obtain ⟨hA, x₀, hx₀⟩ := hA
      -- The upper bounds of `A` are the index set of a cover of the intersection for `A`.
      let Q := {r : P // ∀ a ∈ A, a ≤ r}
      by_cases hall : ∀ r : P, ∀ a ∈ A, a ≤ r
      · obtain ⟨a, ha⟩ := hA
        let _ : OrderBot Q := { bot := ⟨a, hall a⟩, bot_le := fun r => r.2 a ha }
        exact
          PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_orderBot
      · push Not at hall
        obtain ⟨r, a, ha, har⟩ := hall
        have hcard : Nat.card Q < Nat.card P :=
          Finite.card_subtype_lt (x := r) fun h => har (h a ha)
        have hUQ : ⋃ r : Q, U r.1 = ⋂ i ∈ A, U i := by
          ext x
          rw [mem_iUnion]
          constructor
          · rintro ⟨r, hr⟩
            exact mem_iInter₂.2 fun a ha => hanti (r.2 a ha) hr
          · intro hx
            obtain ⟨r, hr, hxr⟩ := hbase' A hA x hx
            exact ⟨⟨r, hr⟩, hxr⟩
        obtain ⟨eQ⟩ := ih _ hcard (P := Q) (U := fun r => U r.1) (fun r => hU r.1)
          (fun r => hne r.1) (fun _ _ h => hanti h) (fun p q x hp hq => by
            obtain ⟨r, h1, h2, h3⟩ := hbase p.1 q.1 x hp hq
            exact ⟨⟨r, fun a ha => (p.2 a ha).trans h1⟩, h1, h2, h3⟩) (fun J hJ h => by
            have h1 : ⋂ i ∈ J, U i.1 = ⋂ i ∈ J.image Subtype.val, U i := by
              rw [Finset.set_biInter_finset_image]
            rw [h1] at h ⊢
            exact hcontr _ (hJ.image _) h) rfl
        have := hcontr A hA (himage A hA ▸ ⟨_, mem_image_of_mem _ hx₀⟩)
        rw [← hUQ] at this
        exact eQ.contractibleSpace
  exact ⟨e'.trans e.symm⟩

/-- **The order complex of a poset that stratifies a union of convex sets.** Let `P` be a finite
poset and let `U p`, `p ∈ P`, be nonempty convex open subsets of a real normed space with
`U q ⊆ U p` for `p ≤ q`, such that every point of `U p ∩ U q` lies in `U r` for some `r` above `p`
and `q`. Then the order complex of `P` is homotopy equivalent to the union of the sets `U p`. -/
theorem nonempty_homotopyEquiv_iUnion_of_poset_convex {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Type v} [PartialOrder P] [Finite P] {U : P → Set E}
    (hU : ∀ p, IsOpen (U p)) (hne : ∀ p, (U p).Nonempty) (hconv : ∀ p, Convex ℝ (U p))
    (hanti : Antitone U) (hbase : ∀ p q, ∀ x ∈ U p, x ∈ U q → ∃ r, p ≤ r ∧ q ≤ r ∧ x ∈ U r) :
    Nonempty ((orderComplex P).Realization ≃ₕ ↥(⋃ p, U p)) :=
  nonempty_homotopyEquiv_iUnion_of_poset hU hne hanti hbase fun _ _ h =>
    (convex_iInter₂ fun i _ => hconv i).contractibleSpace h

end TopComb.Nerve

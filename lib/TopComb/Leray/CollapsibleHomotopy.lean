module

public import TopComb.Leray.CollapsibilityNumber
public import TopComb.Morse.LinkDeletion
public import TopComb.Morse.SimplicialRealization
public import TopComb.Simplicial.Homology.CollapseHomology

@[expose] public section

/-!
# The homotopy type of a `d`-collapsible complex

Wegner's theorem: a `d`-collapsible complex, `d ≥ 1`, is homotopy equivalent to a finite CW complex
of dimension less than `d`. An elementary `d`-collapse removes the faces between two faces `σ ⊆ τ`.
If `σ ≠ τ`, they are matched by adding and removing a vertex of `τ` outside `σ`; if `σ = τ`, one
face with at most `d` vertices is removed. Together these pairs form an acyclic matching on the
faces.

* `TopComb.PosetMatching.intervalMatching`: the matching of a family of finite sets by adding an
  element.
* `TopComb.Leray.IsCollapsible.exists_isAcyclic`: the acyclic matching, whose critical faces have at
  most `d` vertices.
* `TopComb.Leray.IsCollapsible.exists_cwComplex_homotopyEquiv`: Wegner's theorem.

## References

* G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch. Math. 26 (1975), 317–321.
-/

open Finset Topology TauCeti.SetLike TopComb.SetChain
open scoped ContinuousMap

namespace TopComb

universe u

variable {α : Type u}

namespace PosetMatching

variable [DecidableEq α] {I : Finset α → Prop} {x : α}

/-- The matching of `ρ` with `insert x ρ` on the finite sets, for the sets `ρ` without `x` that
satisfy `I`. -/
noncomputable def intervalMatching (I : Finset α → Prop) (x : α) : PosetMatching (Finset α) :=
  ofPairs {p | x ∉ p.1 ∧ I p.1 ∧ p.2 = insert x p.1}
    (by
      rintro ⟨ρ, ρ'⟩ ⟨hx, -, h : ρ' = insert x ρ⟩
      exact h ▸ covBy_insert hx)
    (by
      rintro ⟨a, a'⟩ ⟨ha, -, h : a' = insert x a⟩ ⟨b, b'⟩ ⟨hb, -, h' : b' = insert x b⟩ y h1 h2
      have key : a = b := by
        have h3 : y.erase x = a := by
          rcases h1 with rfl | rfl
          · exact erase_eq_of_notMem ha
          · exact h ▸ erase_insert ha
        have h4 : y.erase x = b := by
          rcases h2 with rfl | rfl
          · exact erase_eq_of_notMem hb
          · exact h' ▸ erase_insert hb
        exact h3.symm.trans h4
      subst key
      rw [h, h'])

theorem mk_mem_pairs_intervalMatching {ρ ρ' : Finset α} : (ρ, ρ') ∈ (intervalMatching I x).pairs ↔
    x ∉ ρ ∧ I ρ ∧ ρ' = insert x ρ := by
  rw [intervalMatching, pairs_ofPairs]
  exact Iff.rfl

theorem mem_lower_intervalMatching {ρ : Finset α} :
    ρ ∈ (intervalMatching I x).lower ↔ x ∉ ρ ∧ I ρ :=
  ⟨fun h => let h' := mk_mem_pairs_intervalMatching.1 (mk_mem_pairs.2 ⟨h, rfl⟩); ⟨h'.1, h'.2.1⟩,
    fun h => (mk_mem_pairs.1 (mk_mem_pairs_intervalMatching.2 ⟨h.1, h.2, rfl⟩)).1⟩

theorem up_intervalMatching {ρ : Finset α} (h : ρ ∈ (intervalMatching I x).lower) :
    (intervalMatching I x).up ρ = insert x ρ :=
  (mk_mem_pairs_intervalMatching.1 (mk_mem_pairs.2 ⟨h, rfl⟩)).2.2

theorem mem_critical_intervalMatching {ρ : Finset α} : ρ ∈ (intervalMatching I x).critical ↔
    ¬ (x ∉ ρ ∧ I ρ) ∧ ¬ (x ∈ ρ ∧ I (ρ.erase x)) := by
  rw [mem_critical, mem_lower_intervalMatching]
  refine and_congr_right fun _ => not_congr ⟨?_, fun ⟨hx, h⟩ => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    rw [up_intervalMatching ha]
    have h := mem_lower_intervalMatching.1 ha
    exact ⟨mem_insert_self _ _, by rw [erase_insert h.1]; exact h.2⟩
  · have h1 : ρ.erase x ∈ (intervalMatching I x).lower :=
      mem_lower_intervalMatching.2 ⟨notMem_erase _ _, h⟩
    exact ⟨_, h1, (up_intervalMatching h1).trans (insert_erase hx)⟩

theorem isAcyclic_intervalMatching : (intervalMatching I x).IsAcyclic := by
  refine isAcyclic_of_monotone (f := fun ρ => ρ.erase x) (fun σ τ h => erase_subset_erase x h)
    (fun σ hσ => ?_) fun σ τ h e => h.2.2.1 ?_
  · rw [up_intervalMatching hσ, erase_insert_eq_erase]
  · simpa [erase_eq_of_notMem (mem_lower_intervalMatching.1 h.1).1,
      erase_eq_of_notMem (mem_lower_intervalMatching.1 h.2.1).1] using e

end PosetMatching

open PosetMatching

namespace Leray

/-- On the faces of a `d`-collapsible complex, `d ≥ 1`, there is an acyclic matching whose critical
faces have at most `d` vertices. The matching is given on the set of all finite sets, and the sets
in its pairs are nonempty faces. -/
theorem IsCollapsible.exists_isAcyclic {d : ℕ} (hd : 1 ≤ d) {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) :
    ∃ N : PosetMatching (Finset α), N.IsAcyclic ∧ (∀ σ, σ ∉ N.critical → σ ∈ S ∧ σ.Nonempty) ∧
      ∀ σ ∈ S, σ ∈ N.critical → #σ ≤ d := by
  classical
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨default, fun a ha => ?_, fun σ hσ => (hσ ⟨id, fun ⟨_, h, _⟩ => h⟩).elim, by simp⟩
    obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 ha
    exact hb.1
  | @head S S' hstep _ ih =>
    have hS' := hstep.isLowerSet hS
    obtain ⟨N, hN, hN1, hN2⟩ := ih hS'
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    by_cases hx : ∃ x ∈ τ, x ∉ σ
    · obtain ⟨x, hxτ, hxσ⟩ := hx
      let I : Finset α → Prop := fun ρ => σ ⊆ ρ ∧ ρ ⊆ τ ∧ ρ.Nonempty
      have hI : ∀ ρ, ρ ∉ (intervalMatching I x).critical → σ ⊆ ρ ∧ ρ ∈ S ∧ ρ.Nonempty := by
        intro ρ hρ
        rw [mem_critical_intervalMatching, ← not_or, not_not] at hρ
        rcases hρ with ⟨-, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
        · exact ⟨h1, hS h2 hτ, h3⟩
        · have h4 : ρ ⊆ τ := insert_erase h0 ▸ insert_subset hxτ h2
          exact ⟨h1.trans (erase_subset _ _), hS h4 hτ, ⟨x, h0⟩⟩
      obtain ⟨U, hU, hUc⟩ := exists_isAcyclic_union hN isAcyclic_intervalMatching hS'
        (fun ρ hρ => (hN1 ρ hρ).1) fun ρ hρ h => h.2 (hI ρ hρ).1
      refine ⟨U, hU, fun ρ hρ => ?_, fun ρ hρS hρ => ?_⟩
      · rw [hUc, Set.mem_inter_iff, not_and_or] at hρ
        rcases hρ with h | h
        · exact ⟨(hN1 ρ h).1.1, (hN1 ρ h).2⟩
        · exact (hI ρ h).2
      · rw [hUc] at hρ
        by_cases h : σ ⊆ ρ
        · obtain ⟨h1, h2⟩ := mem_critical_intervalMatching.1 hρ.2
          rcases ρ.eq_empty_or_nonempty with rfl | hne
          · simp
          have h3 : x ∈ ρ := by_contra fun h3 => h1 ⟨h3, h, hu ρ hρS h, hne⟩
          have h4 : ρ.erase x = ∅ := by
            by_contra h4
            exact h2 ⟨h3, subset_erase.2 ⟨h, hxσ⟩, (erase_subset _ _).trans (hu ρ hρS h),
              nonempty_iff_ne_empty.2 h4⟩
          rw [← card_erase_add_one h3, h4]
          simpa using hd
        · exact hN2 ρ ⟨hρS, h⟩ hρ.1
    · push Not at hx
      refine ⟨N, hN, fun ρ hρ => ⟨(hN1 ρ hρ).1.1, (hN1 ρ hρ).2⟩, fun ρ hρS hρ => ?_⟩
      by_cases h : σ ⊆ ρ
      · exact (card_le_card ((hu ρ hρS h).trans hx)).trans hc
      · exact hN2 ρ ⟨hρS, h⟩ hρ

/-- **Wegner's theorem.** If the faces of the complex `K`, together with the empty set, form a
`d`-collapsible complex, `d ≥ 1`, then the realization of `K` is homotopy equivalent to a finite CW
complex without cells of dimension `d` or more. -/
theorem IsCollapsible.exists_cwComplex_homotopyEquiv {d : ℕ} (hd : 1 ≤ d)
    {K : PreAbstractSimplicialComplex α} (h : IsCollapsible d (augFaces K)) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (Set.univ : Set W)),
      RelCWComplex.Finite (Set.univ : Set W) ∧ Nonempty (Nerve.Poly K ≃ₕ W) ∧
        ∀ m, d ≤ m → IsEmpty (RelCWComplex.cell (Set.univ : Set W) m) := by
  have hlow : IsLowerSet (augFaces K) := fun a b hba ha => augFaces_down K _ ha _ hba
  obtain ⟨N, hN, h1, h2⟩ := h.exists_isAcyclic hd hlow
  have hinv : N.IsInvariant {σ | σ ∈ K} := isInvariant_of_forall_notMem_critical fun σ hσ =>
    (h1 σ hσ).1.resolve_left (h1 σ hσ).2.ne_empty
  obtain ⟨W, i1, i2, i3, h3, h4, h5⟩ :=
    (hN.comap (OrderEmbedding.subtype (· ∈ {σ | σ ∈ K}))).exists_cwComplex_homotopyEquiv_poly
      (h.finite.subset fun σ hσ => .inr hσ)
  refine ⟨W, i1, i2, i3, h3, h4, fun m hm => ?_⟩
  obtain ⟨e⟩ := h5 m
  refine ⟨fun c => ?_⟩
  have h6 := h2 _ (.inr (e c).1.2) (hinv.mem_critical_restrict.1 (e c).2.1)
  have h7 := (e c).2.2
  omega

end Leray

end TopComb

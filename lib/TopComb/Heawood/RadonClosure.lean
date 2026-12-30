module

public import Mathlib.Order.Closure
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic

/-!
# Radon partitions and intersections of finite families

The argument of Levi that derives a Helly type theorem from a Radon type theorem, for an arbitrary
class of admissible subsets of a set `M`.  Let `r > m`.  Suppose that for every closure operator
`c` on `M` and every set `P` of `r` points such that `c S` is admissible for all nonempty `S ⊆ P`
with at most `m` points there are disjoint nonempty subsets of `P` whose closures intersect.  Then a
finite family of subsets of `M` for which the intersection of every nonempty proper subfamily is
empty or admissible has a common point, if every subfamily with fewer than `r` members has one
(`TopComb.Heawood.iInter_nonempty_of_radon`).
-/

@[expose] public section

open Set

namespace TopComb.Heawood

variable {M ι : Type*}

/-- The closure operator of a family of sets: `S` is mapped to the intersection of all members of
the family that contain `S`, and to the whole space if there are none. -/
def familyClosure (A : ι → Set M) : ClosureOperator (Set M) :=
  ClosureOperator.mk' (fun S => ⋂ (i) (_ : S ⊆ A i), A i)
    (fun _ _ h => iInter_mono fun _ => iInter_mono' fun h' => ⟨h.trans h', Subset.rfl⟩)
    (fun _ => subset_iInter₂ fun _ h => h)
    (fun S => by
      refine subset_iInter₂ fun i hi => ?_
      exact iInter₂_subset i (iInter₂_subset i hi))

theorem familyClosure_apply (A : ι → Set M) (S : Set M) :
    familyClosure A S = ⋂ (i) (_ : S ⊆ A i), A i := rfl

/-- **From Radon to Helly.**  See the introduction of this file. -/
theorem iInter_nonempty_of_radon (Q : Set M → Prop) {r m : ℕ} (hmr : m < r)
    (hradon : ∀ (c : ClosureOperator (Set M)) (P : Finset M), P.card = r →
      (∀ S ⊆ P, S.Nonempty → S.card ≤ m → Q (c (S : Set M))) →
      ∃ P₁ ⊆ P, ∃ P₂ ⊆ P, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
        (c (P₁ : Set M) ∩ c (P₂ : Set M)).Nonempty)
    [Finite ι] (A : ι → Set M)
    (hA : ∀ I : Set ι, I.Nonempty → I ≠ univ → (⋂ i ∈ I, A i).Nonempty → Q (⋂ i ∈ I, A i))
    (hr : ∀ I : Finset ι, I.card < r → (⋂ i ∈ I, A i).Nonempty) : (⋂ i, A i).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  by_contra hne
  -- a minimal subfamily without a common point
  obtain ⟨G, hG, hGmin⟩ : ∃ G : Finset ι, ¬ (⋂ i ∈ G, A i).Nonempty ∧
      ∀ G' ⊂ G, (⋂ i ∈ G', A i).Nonempty := by
    have hex : ∃ G : Finset ι, ¬ (⋂ i ∈ G, A i).Nonempty :=
      ⟨Finset.univ, by simpa using hne⟩
    obtain ⟨G, hG, hmin⟩ := exists_minimal_of_wellFoundedLT
      (fun G : Finset ι => ¬ (⋂ i ∈ G, A i).Nonempty) hex
    refine ⟨G, hG, fun G' hG' => ?_⟩
    by_contra h
    exact hG'.not_subset (hmin h hG'.subset)
  have hGr : r ≤ G.card := by
    by_contra h
    exact hG (hr G (not_le.1 h))
  have hy : ∀ g : G, (⋂ i ∈ G.erase g, A i).Nonempty := fun g =>
    hGmin _ (Finset.erase_ssubset g.2)
  choose y hy using hy
  have hyA : ∀ (g : G) (i : ι), i ∈ G → i ≠ g → y g ∈ A i := fun g i hi hig =>
    mem_iInter₂.1 (hy g) i (Finset.mem_erase.2 ⟨hig, hi⟩)
  have hyn : ∀ g : G, y g ∉ A g := fun g h => hG ⟨y g, mem_iInter₂.2 fun i hi => by
    by_cases hig : i = g
    · rw [hig]; exact h
    · exact hyA g i hi hig⟩
  have hinj : Function.Injective y := fun g g' h => by
    by_contra hgg'
    exact hyn g (h ▸ hyA g' g g.2 fun h' => hgg' (Subtype.ext h'))
  let B : G → Set M := fun g => A g
  obtain ⟨Y, hYs, hYc⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ.map ⟨y, hinj⟩).card by simpa using hGr)
  have hYy : ∀ p ∈ Y, ∃ g : G, y g = p := fun p hp => by
    simpa using hYs hp
  -- the closures of small sets are intersections of nonempty proper subfamilies
  have hQ : ∀ T ⊆ Y, T.Nonempty → T.card ≤ m → Q (familyClosure B (T : Set M)) := by
    intro T hT hTn hTc
    let I : Set ι := {i | i ∈ G ∧ (T : Set M) ⊆ A i}
    have hIeq : familyClosure B (T : Set M) = ⋂ i ∈ I, A i := by
      rw [familyClosure_apply]
      ext p
      simp only [mem_iInter, B, I, mem_ofPred_eq, Subtype.forall, and_imp]
    have hne' : (⋂ i ∈ I, A i).Nonempty := by
      rw [← hIeq]
      exact (Finset.coe_nonempty.2 hTn).mono ((familyClosure B).le_closure _)
    rw [hIeq]
    refine hA I ?_ ?_ hne'
    · obtain ⟨p, hp, hpT⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show T.card < Y.card by omega)
      obtain ⟨g, rfl⟩ := hYy p hp
      refine ⟨g, g.2, fun q hq => ?_⟩
      obtain ⟨g', rfl⟩ := hYy q (hT hq)
      exact hyA g' g g.2 fun h => hpT (by rw [Subtype.ext h]; exact hq)
    · obtain ⟨p, hp⟩ := hTn
      obtain ⟨g, rfl⟩ := hYy p (hT hp)
      intro h
      have hg : (g : ι) ∈ I := h ▸ mem_univ _
      exact hyn g (hg.2 hp)
  obtain ⟨P₁, h1, P₂, h2, hn1, hn2, hd, z, hz1, hz2⟩ := hradon (familyClosure B) Y hYc hQ
  -- a common point of the two closures lies in every member
  refine hG ⟨z, mem_iInter₂.2 fun i hi => ?_⟩
  have key : (P₁ : Set M) ⊆ A i ∨ (P₂ : Set M) ⊆ A i := by
    have hmem : ∀ p ∈ Y, p ≠ y ⟨i, hi⟩ → p ∈ A i := fun p hp hpi => by
      obtain ⟨g, rfl⟩ := hYy p hp
      exact hyA g i hi fun h => hpi (congrArg y (Subtype.ext h.symm))
    by_cases h : y ⟨i, hi⟩ ∈ P₁
    · exact Or.inr fun p hp => hmem p (h2 hp) fun h' =>
        Finset.disjoint_left.1 hd h (h' ▸ Finset.mem_coe.1 hp)
    · exact Or.inl fun p hp => hmem p (h1 hp) fun h' => h (h' ▸ Finset.mem_coe.1 hp)
  rcases key with h | h
  · exact mem_iInter₂.1 hz1 ⟨i, hi⟩ h
  · exact mem_iInter₂.1 hz2 ⟨i, hi⟩ h

end TopComb.Heawood

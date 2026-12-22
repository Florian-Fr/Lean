module

public import TopComb.TransformationGroups.OrbitTypeSets
import TopComb.TransformationGroups.FamilyExtension

/-!
# Relative induction on orbit types

For the extension theorem of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps*, Chapter 1, §1.3, only the orbit types outside the initial
closed invariant set need to be finite in number. At each step we take a maximal remaining
type under subconjugacy. Adjoining the corresponding closed saturation of the fixed set
adds exactly one entire relative stratum, so its orbit space carries the dimension bound
in the statement of Theorem 1.3.
-/

@[expose] public section

open Set MulAction

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {A : Set X}

/-- Induction by adjoining the saturation of a fixed set for a maximal remaining
stabilizer. The points with strictly larger isotropy type are already in the preceding
closed invariant set. -/
theorem orbitType_induction_maximal (hA : IsClosed A)
    (hAG : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (hfin : (orbitTypeOf G '' Aᶜ).Finite)
    (P : Set X → Prop) (hbase : P A)
    (hstep : ∀ B : Set X, IsClosed B → (∀ (g : G), ∀ x ∈ B, g • x ∈ B) →
      A ⊆ B → P B → ∀ x ∉ B, pointsOfTypeLT G (stabilizer G x) ⊆ B →
      (B ∪ pointsOfTypeLE G (stabilizer G x)) \ B = pointsOfType G (stabilizer G x) \ A →
      P (B ∪ pointsOfTypeLE G (stabilizer G x))) : P univ := by
  suffices ∀ B : Set X, IsClosed B → (∀ (g : G), ∀ x ∈ B, g • x ∈ B) → A ⊆ B → P B →
      (∀ x ∉ B, ∀ y ∉ A, orbitTypeOf G y = orbitTypeOf G x → y ∉ B) → P univ from
    this A hA hAG (Subset.refl _) hbase (fun _ _ _ hy _ => hy)
  intro B hB hBG hAB hPB hsat
  induction hn : (orbitTypeOf G '' Bᶜ).ncard using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    have hfinB : (orbitTypeOf G '' Bᶜ).Finite :=
      hfin.subset (image_mono (compl_subset_compl.mpr hAB))
    rcases Bᶜ.eq_empty_or_nonempty with he | hne
    · rwa [show B = univ by simpa using congrArg (·ᶜ) he] at hPB
    obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := hfinB.exists_maximal (hne.image _)
    let H := stabilizer G x
    let C := B ∪ (pointsOfTypeLE G H : Set X)
    have hlt : pointsOfTypeLT G H ⊆ B := by
      intro y hy
      by_contra hyB
      exact (not_le_of_gt hy) (hmax ⟨y, hyB, rfl⟩ (le_of_lt hy))
    have hd : C \ B = pointsOfType G H \ A := by
      ext y
      constructor
      · rintro ⟨hy, hyB⟩
        refine ⟨?_, fun hyA => hyB (hAB hyA)⟩
        rw [pointsOfType_eq_diff (isClosed_stabilizer' x)]
        exact ⟨hy.resolve_left hyB, fun h => hyB (hlt h)⟩
      · rintro ⟨hy, hyA⟩
        exact ⟨Or.inr (pointsOfType_subset_pointsOfTypeLE hy), hsat x hx y hyA hy⟩
    have hltcard : (orbitTypeOf G '' Cᶜ).ncard < n := by
      rw [← hn]
      apply ncard_lt_ncard _ hfinB
      refine (ssubset_iff_of_subset (image_mono (compl_subset_compl.mpr
        (show B ⊆ C from subset_union_left)))).mpr ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, he⟩
      exact hy (Or.inr he.ge)
    refine ih _ hltcard C (hB.union isClosed_pointsOfTypeLE) ?_ (hAB.trans subset_union_left)
      (hstep B hB hBG hAB hPB x hx hlt hd) ?_ rfl
    · intro g y hy
      exact hy.imp (hBG g y) (smul_mem_pointsOfTypeLE g)
    · intro u hu y hyA he
      rintro (hyB | hyH)
      · exact hsat u (fun h => hu (Or.inl h)) y hyA he hyB
      · exact hu (Or.inr (show OrbitType.mk H ≤ orbitTypeOf G u from he ▸
          (show OrbitType.mk H ≤ orbitTypeOf G y from hyH)))

/-- **Relative orbit-type induction** (Kushkuley and Balanov, Theorem 1.3).
Given finitely many orbit types outside a closed invariant subspace, to prove a property
of the whole space it suffices to pass from a closed invariant subspace to the next one
by adjoining a single relative orbit stratum. -/
theorem orbitType_induction (hA : IsClosed A)
    (hAG : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (hfin : (orbitTypeOf G '' Aᶜ).Finite)
    (P : Set X → Prop) (hbase : P A)
    (hstep : ∀ B : Set X, IsClosed B → (∀ (g : G), ∀ x ∈ B, g • x ∈ B) → A ⊆ B → P B →
      ∀ C : Set X, IsClosed C → (∀ (g : G), ∀ x ∈ C, g • x ∈ C) → B ⊆ C →
      ∀ H : Subgroup G, (∃ x ∈ C \ B, stabilizer G x = H) →
      (∀ x ∈ C \ B, IsOrbitOfType (orbit G x) H) → C \ B = pointsOfType G H \ A → P C) :
    P univ := by
  refine orbitType_induction_maximal hA hAG hfin P hbase ?_
  intro B hB hBG hAB hPB x hx _ hd
  refine hstep B hB hBG hAB hPB _ (hB.union isClosed_pointsOfTypeLE)
    (fun g y hy => hy.imp (hBG g y) (smul_mem_pointsOfTypeLE g)) subset_union_left
    (stabilizer G x) ⟨x, ⟨Or.inr (le_refl (orbitTypeOf G x)), hx⟩, rfl⟩ ?_ hd
  rw [hd]
  exact fun _ hy => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp hy.1

end TopComb

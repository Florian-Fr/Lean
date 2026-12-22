module

public import TopComb.TransformationGroups.HomotopyExpansion

/-!
# Prescribed values on an equivariant cylinder

In the comparison theorem of Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Chapter 2, §2.1, the two endpoint maps and their equivariant homotopy
on an invariant subspace form one equivariant map on the prescribed part of the cylinder.
-/

@[expose] public section

open Set unitInterval

namespace TopComb

variable {G M Y : Type*}

/-- The two ends of the cylinder and the cylinder on the prescribed subspace. -/
def cylinderDataSet (N : Set M) : Set (M × I) :=
  {p | p.1 ∈ N ∨ p.2 = 0 ∨ p.2 = 1}

variable {N : Set M}

/-- The prescribed cylinder subset is closed whenever the given subspace is closed. -/
theorem isClosed_cylinderDataSet [TopologicalSpace M] (hc : IsClosed N) :
    IsClosed (cylinderDataSet N) :=
  (hc.preimage continuous_fst).union ((isClosed_singleton.preimage continuous_snd).union
    (isClosed_singleton.preimage continuous_snd))

variable [Group G] [MulAction G M]

/-- The prescribed cylinder subset is invariant under the action fixing time. -/
theorem cylinderDataSet_invariant (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (g : G) (p : M × I) (hp : p ∈ cylinderDataSet N) :
    (g • p.1, p.2) ∈ cylinderDataSet N :=
  hp.imp (hN g p.1) id

variable [TopologicalSpace M] [TopologicalSpace Y] [MulAction G Y]

/-- **Cylinder data for the comparison principle** (Kushkuley and Balanov, Lemma 2.2).
The map on the closed prescribed subset has exactly the given values on both ends
and along the entire homotopy on N. -/
theorem exists_cylinder_data (hc : IsClosed N) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (φ ψ : C(M, Y)) (hφ : ∀ (g : G) x, φ (g • x) = g • φ x)
    (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x) (H : C(N × I, Y))
    (hH : ∀ (g : G) (a : N) t, H (⟨g • a.val, hN g a a.2⟩, t) = g • H (a, t))
    (h₀ : ∀ a : N, H (a, 0) = φ a) (h₁ : ∀ a : N, H (a, 1) = ψ a) :
    ∃ f : C(cylinderDataSet N, Y),
      (∀ (g : G) (p : cylinderDataSet N),
        f ⟨(g • p.val.1, p.val.2), cylinderDataSet_invariant hN g p p.2⟩ = g • f p) ∧
      (∀ x : M, f ⟨(x, 0), Or.inr (Or.inl rfl)⟩ = φ x) ∧
      (∀ x : M, f ⟨(x, 1), Or.inr (Or.inr rfl)⟩ = ψ x) ∧
      ∀ (a : N) t, f ⟨(a.val, t), Or.inl a.2⟩ = H (a, t) := by
  classical
  let B : Set I := {0, 1}
  have hb : IsClosed B := isClosed_singleton.union isClosed_singleton
  let k (p : M × I) := if p.2 = 0 then φ p.1 else ψ p.1
  have hk : ContinuousOn k (univ ×ˢ B) := by
    have h0 : ContinuousOn k (univ ×ˢ ({0} : Set I)) := by
      refine (φ.continuous.comp continuous_fst).continuousOn.congr fun p hp => ?_
      exact ite_eq_left hp.2
    have h1 : ContinuousOn k (univ ×ˢ ({1} : Set I)) := by
      refine (ψ.continuous.comp continuous_fst).continuousOn.congr fun p hp => ?_
      exact ite_eq_right (show p.2 ≠ 0 by rw [show p.2 = 1 from hp.2]; exact one_ne_zero)
    have hu := h0.union_of_isClosed h1 (isClosed_univ.prod isClosed_singleton)
      (isClosed_univ.prod isClosed_singleton)
    rwa [← prod_union] at hu
  have he (g : G) (x : M) (t : I) (_ : t ∈ B) : k (g • x, t) = g • k (x, t) := by
    by_cases ht : t = 0 <;> simp [k, ht, hφ, hψ]
  have ha (a : N) (t : I) (ht : t ∈ B) : H (a, t) = k (a.val, t) := by
    rcases ht with rfl | ht
    · simpa [k] using h₀ a
    · rw [show t = 1 from ht]
      simpa [k] using h₁ a
  obtain ⟨F, hF, hA, hB⟩ := exists_equivariant_homotopy_data hc hN hb H hH k hk he ha
  have hs : cylinderDataSet N ⊆ homotopyDomain N B :=
    fun p hp => hp.imp (fun h => ⟨h, mem_univ _⟩) (fun h => ⟨mem_univ _, h⟩)
  refine ⟨F.comp (ContinuousMap.inclusion hs), fun g p => hF g (inclusion hs p),
    fun x => ?_, fun x => ?_, fun a t => hA a t⟩
  · exact (hB x 0 (Or.inl rfl)).trans (ite_eq_left rfl)
  · exact (hB x 1 (Or.inr rfl)).trans (ite_eq_right one_ne_zero)

end TopComb

module

public import KushkuleyBalanov.Chapter3.ProtectedCylinder

/-!
# Chapter 3. Regular interpolation between sphere-valued maps

For two equivariant maps on a closed manifold with free action, linear
interpolation gives data on the ends of the cylinder. Apply the relative
extension in Lemma 3.8 to make the zeros regular. The case of the trivial
group applies to the submanifold fixed by the whole group.
-/

@[expose] public section

open Set Topology TopologicalSpace Module unitInterval TauCeti TopComb
open scoped Manifold ContDiff

namespace KushkuleyBalanov

attribute [local instance] cylinderChartedSpace

variable {E M V : Type} {G : Type*} [Group G] [Finite G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Case of Lemma 3.8** on a free cylinder with prescribed sphere-valued ends. -/
theorem exists_regular_cylinder_free
    (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hfree : ∀ x g, τ g x = x → g = 1)
    (φ ψ : C(M, V)) (heφ : ∀ g x, φ (τ g x) = ρ g (φ x))
    (heψ : ∀ g x, ψ (τ g x) = ρ g (ψ x))
    (hφ : ∀ x, ‖φ x‖ = 1) (hψ : ∀ x, ‖ψ x‖ = 1)
    (hdim : finrank ℝ E + 1 ≤ finrank ℝ V) :
    ∃ f : C(M × I, V), (∀ g x t, f (τ g x, t) = ρ g (f (x, t))) ∧
      (∀ x, f (x, 0) = φ x) ∧ (∀ x, f (x, 1) = ψ x) ∧ (∀ p, ‖f p‖ ≤ 1) ∧
      (f ⁻¹' {0}).Finite ∧ (finrank ℝ E + 1 < finrank ℝ V → ∀ p, f p ≠ 0) ∧
      ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        ∀ p, f p = 0 → f =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
          IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p) := by
  let K := cylinderDataSet (∅ : Set M)
  have hk : IsClosed K := isClosed_cylinderDataSet isClosed_empty
  have hi : ∀ g p, p ∈ K → (τ g p.1, p.2) ∈ K := by
    rintro g p (h | h)
    · exact h.elim
    · exact Or.inr h
  let A : C(M × I, V) :=
    ⟨fun p => (1 - (p.2 : ℝ)) • φ p.1 + (p.2 : ℝ) • ψ p.1, by fun_prop⟩
  have hA (g : G) (p : M × I) : A (τ g p.1, p.2) = ρ g (A p) := by
    simp [A, heφ, heψ, map_add, map_smul]
  have h0 (x : M) : A (x, 0) = φ x := by simp [A]
  have h1 (x : M) : A (x, 1) = ψ x := by simp [A]
  have hn : ∀ p ∈ K, ‖A p‖ = 1 := by
    rintro ⟨x, t⟩ (h | h | h)
    · exact h.elim
    · rw [show t = 0 from h, h0, hφ]
    · rw [show t = 1 from h, h1, hψ]
  have hz (p : K) : A p ≠ 0 := norm_pos_iff.mp ((hn p p.2).symm ▸ one_pos)
  obtain ⟨f, he, hf, hb, -, hfin, hlt, H, hH, hr⟩ :=
    lemma_3_8_cylinder_protected τ hτ ρ hρ (fun _ : Empty => ⊥) hk hi
      (fun p _ => hfree p.1) (A.restrict K) (fun g p => hA g p)
      (fun p => (hn p p.2).le) hdim (fun p _ => hz p) (fun _ => ∅)
      (fun _ => isClosed_empty) (fun i => i.elim)
  have hout (p) (h : f p = 0) : p ∉ K := fun hk => hz ⟨p, hk⟩ ((hf ⟨p, hk⟩).symm.trans h)
  exact ⟨f, he, fun x => (hf ⟨_, Or.inr (Or.inl rfl)⟩).trans (h0 x),
    fun x => (hf ⟨_, Or.inr (Or.inr rfl)⟩).trans (h1 x), hb,
    hfin.subset (fun p h => ⟨h, hout p h⟩), fun h p hp => hout p hp (hlt h hp),
    H, hH, fun p hp => hr p (hout p hp) hp⟩

/-- **Case of Lemma 3.8** with trivial group action. The interpolation has no
zeros in strict dimension deficit. -/
theorem exists_regular_cylinder (φ ψ : C(M, V)) (hφ : ∀ x, ‖φ x‖ = 1)
    (hψ : ∀ x, ‖ψ x‖ = 1) (hdim : finrank ℝ E + 1 ≤ finrank ℝ V) :
    ∃ f : C(M × I, V), (∀ x, f (x, 0) = φ x) ∧ (∀ x, f (x, 1) = ψ x) ∧
      (∀ p, ‖f p‖ ≤ 1) ∧ (f ⁻¹' {0}).Finite ∧
      (finrank ℝ E + 1 < finrank ℝ V → ∀ p, f p ≠ 0) ∧
      ∃ H : M × ℝ → V, ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) ∞ H ∧
        ∀ p, f p = 0 → f =ᶠ[𝓝 p] H ∘ cylinderIncl M ∧
          IsRegularPoint 𝓘(ℝ, E × ℝ) 𝓘(ℝ, V) H (cylinderIncl M p) := by
  obtain ⟨f, -, hf⟩ := exists_regular_cylinder_free (1 : Unit →* Equiv.Perm M)
    (fun _ => contMDiff_id) (1 : Unit →* (V ≃L[ℝ] V)) (fun _ _ => rfl)
    (fun _ _ _ => Subsingleton.elim _ _) φ ψ (fun _ _ => rfl) (fun _ _ => rfl) hφ hψ hdim
  exact ⟨f, hf⟩

end KushkuleyBalanov

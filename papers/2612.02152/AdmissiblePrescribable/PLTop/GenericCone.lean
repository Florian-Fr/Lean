module

public import AdmissiblePrescribable.PLTop.PolyBasic
public import AdmissiblePrescribable.PLTop.Codim

@[expose] public section

/-!
# Generic points and cones (Thm 6.1)

* `genericFilter E`: the sets containing the complement of finitely many affine subspaces of
  positive codimension. Finitely many genericity conditions combine (`Filter.Eventually.and`),
  and a generic point can be found in any nonempty open set (`genericFilter.exists_mem`).
* `coneOver a S`: the cone from `a` over `S`.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The filter of generic points: the sets containing the complement of finitely many affine
subspaces of positive codimension. -/
def genericFilter (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Filter E where
  sets := {S | ∃ (n : ℕ) (Q : Fin n → AffineSubspace ℝ E), (∀ i, (Q i).direction ≠ ⊤) ∧
    ∀ a, (∀ i, a ∉ Q i) → a ∈ S}
  univ_sets := ⟨0, Fin.elim0, fun i => i.elim0, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨n, Q, hQ, hS⟩ hST => ⟨n, Q, hQ, fun a ha => hST (hS a ha)⟩
  inter_sets := fun ⟨n, Q, hQ, hS⟩ ⟨m, Q', hQ', hT⟩ =>
    ⟨n + m, Fin.append Q Q', fun i => by
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hQ i
      | right i => rw [Fin.append_right]; exact hQ' i,
      fun a ha => ⟨hS a fun i => by simpa using ha (Fin.castAdd m i),
        hT a fun i => by simpa using ha (Fin.natAdd n i)⟩⟩

theorem mem_genericFilter {S : Set E} :
    S ∈ genericFilter E ↔ ∃ (n : ℕ) (Q : Fin n → AffineSubspace ℝ E),
      (∀ i, (Q i).direction ≠ ⊤) ∧ ∀ a, (∀ i, a ∉ Q i) → a ∈ S :=
  Iff.rfl

/-- A generic point avoids an affine subspace of positive codimension. -/
theorem eventually_genericFilter_not_mem (Q : AffineSubspace ℝ E) (hQ : Q.direction ≠ ⊤) :
    ∀ᶠ a in genericFilter E, a ∉ Q :=
  mem_genericFilter.2 ⟨1, fun _ => Q, fun _ => hQ, fun _ ha => ha 0⟩

/-- A generic point avoids a set of dimension `< dim E`. -/
theorem DimLE.eventually_genericFilter_not_mem [FiniteDimensional ℝ E] {S : Set E} {k : ℤ}
    (hS : DimLE S k) (hk : k < finrank ℝ E) : ∀ᶠ a in genericFilter E, a ∉ S := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  refine mem_genericFilter.2 ⟨n, P, fun i htop => ?_, fun a ha haS => ?_⟩
  · have h := hP i
    rw [htop, finrank_top] at h
    omega
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSP haS)
    exact ha i hi

/-- A generic point can be found in any nonempty open set. -/
theorem genericFilter.exists_mem [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O)
    (hne : O.Nonempty) {P : E → Prop} (h : ∀ᶠ a in genericFilter E, P a) : ∃ a ∈ O, P a := by
  obtain ⟨n, Q, hQ, hS⟩ := mem_genericFilter.1 h
  obtain ⟨c₀, hc₀⟩ := hne
  have hO' : ∀ v ∈ (⊤ : Submodule ℝ E), ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, c₀ + t • v ∈ O := by
    intro v _
    have hc : Continuous fun t : ℝ => c₀ + t • v := by fun_prop
    have hmem : (fun t : ℝ => c₀ + t • v) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hc₀)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    refine ⟨ε, hε, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  obtain ⟨c, hcO, hc⟩ := exists_mem_forall_not_mem hO' Q fun i htop =>
    hQ i (top_le_iff.1 htop)
  exact ⟨c, hcO, hS c hc⟩

end Generic

section Cone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The cone from `a` over `S`: the points `a + t (z - a)`, `z ∈ S`, `0 ≤ t ≤ 1`. -/
def coneOver (a : E) (S : Set E) : Set E :=
  {w | ∃ z ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, w = AffineMap.lineMap a z t}

theorem subset_coneOver (a : E) (S : Set E) : S ⊆ coneOver a S := fun z hz =>
  ⟨z, hz, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

theorem coneOver_mono (a : E) {S T : Set E} (h : S ⊆ T) : coneOver a S ⊆ coneOver a T :=
  fun _ ⟨z, hz, t, ht, hw⟩ => ⟨z, h hz, t, ht, hw⟩

end Cone

end AdmissiblePrescribable

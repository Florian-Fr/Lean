module

public import KushkuleyBalanov.Chapter1.Borsuk
public import TopComb.TransformationGroups.RelativeOrbitExtension

/-!
# Chapter 1, §1.3. The equivariant Kuratowski–Dugundji theorem

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorem 1.3 (pp. 25–26). Only orbit types outside the given closed subset occur in
the hypotheses. The global form uses compact ENR fixed sets. The local form works
with arbitrary ENR fixed sets, including the empty set, without connectivity bounds.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

section Sections

variable {X Z : Type*} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Z]
  {A : Set X} {n : ℕ}

/-- A compact ENR connected through dimension n−1 has the global extension property
over closed sections with relative dimension at most n. -/
theorem IsENR.extendsOnSections [CompactSpace Z] (hz : IsENR Z) (hc : IsConnBelow n Z) :
    ExtendsOnSections A univ Z n := by
  intro D P hD hP hp _ hd u
  let S : Set D := Subtype.val ⁻¹' P
  have hs : IsClosed S := hP.preimage continuous_subtype_val
  have hdim : HasCoveringDimLE (Sᶜ : Set D) n := by
    have h : IsEmbedding (fun x : ↥(Sᶜ : Set D) => (x.val : X)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact (h.codRestrict (D \ P) (fun x => ⟨x.val.2, x.2⟩)).hasCoveringDimLE hd
  let j : C(S, P) := ⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩
  have : Nonempty Z := hc.1
  obtain ⟨v, hv⟩ :=
    exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract
      hdim (isENR_iff.mp hz) hc hs (u.comp j)
  exact ⟨D, hD, Subset.rfl, hp, v, fun x => hv ⟨inclusion hp x, x.2⟩, by simp⟩

/-- For neighbourhood extension, the ENR condition suffices without compactness. -/
theorem IsENR.extendsOnSections_local (hz : IsENR Z) : ExtendsOnSections A A Z n := by
  intro D P hD hP hp hA _ u
  obtain ⟨U, ho, hu, v, hv⟩ := theorem_1_2_local hz hP u
  obtain ⟨V, hVo, hV, hVU⟩ := normal_exists_closure_subset hP ho hu
  have hk : P ⊆ D ∩ closure V := fun x hx => ⟨hp hx, subset_closure (hV hx)⟩
  let j : C(↥(D ∩ closure V), U) :=
    ⟨inclusion (inter_subset_right.trans hVU), continuous_inclusion _⟩
  refine ⟨_, hD.inter isClosed_closure, inter_subset_left, hk, v.comp j, hv, ?_⟩
  have hs : D \ (D ∩ closure V) ⊆ D ∩ Vᶜ :=
    fun x hx => ⟨hx.1, fun h => hx.2 ⟨hx.1, subset_closure h⟩⟩
  rw [disjoint_left]
  intro x ha hx
  have ht := closure_minimal hs (hD.inter hVo.isClosed_compl) hx
  exact ht.2 (hV (hA ⟨ht.1, ha⟩))

end Sections

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {A : Set X}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (ha : IsClosed A)
  (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A) (hfin : (orbitTypeOf G '' Aᶜ).Finite)

include hG ha hfin

/-- **Theorem 1.3**, global version. The dimension bound on each stratum in the
orbit space uses the connectivity of the corresponding fixed set. -/
theorem theorem_1_3
    (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)) n ∧
      CompactSpace (fixedSubMulAction H Y) ∧ IsENR (fixedSubMulAction H Y) ∧
      IsConnBelow n (fixedSubMulAction H Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, Y), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have h := hasExtensionNear_of_finite_orbitTypes hG ha hi hfin isClosed_univ
    (fun _ _ _ => mem_univ _) (fun H hx => by
      obtain ⟨n, hdim, hcomp, he, hc⟩ := hd H hx
      exact ⟨n, hdim, he.extendsOnSections hc⟩) hf
  obtain ⟨E, _, _, _, F, he, hv, hdis⟩ := h
  have hu (x : X) : x ∈ E :=
    Classical.byContradiction fun hn => disjoint_left.mp hdis (mem_univ x) (subset_closure ⟨mem_univ _, hn⟩)
  exact ⟨F.comp ⟨fun x => ⟨x, hu x⟩, by fun_prop⟩,
    fun g x => he g ⟨x, hu x⟩, fun a => hv a⟩

/-- **Theorem 1.3**, local version. A map extends over an invariant open
neighbourhood if the quotient strata are finite-dimensional and the fixed sets
are Euclidean neighbourhood retracts. -/
theorem theorem_1_3_local
    (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) →
      (∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)) n) ∧
      IsENR (fixedSubMulAction H Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set X) (_ : IsOpen U) (hu : A ⊆ U) (hiu : ∀ g : G, ∀ a ∈ U, g • a ∈ U)
      (F : C(U, Y)), (∀ g : G, ∀ x : U, F ⟨g • (x : X), hiu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F (inclusion hu a) = f a := by
  have h := hasExtensionNear_of_finite_orbitTypes hG ha hi hfin ha hi (fun H hx => by
    obtain ⟨⟨n, hdim⟩, he⟩ := hd H hx
    exact ⟨n, hdim, he.extendsOnSections_local⟩) hf
  obtain ⟨E, _, hiE, _, F, he, hv, hdis⟩ := h
  have hu : A ⊆ interior E := by
    rw [show univ \ E = Eᶜ by ext; simp, closure_compl] at hdis
    exact fun x hx => Classical.byContradiction fun hn => disjoint_left.mp hdis hx hn
  have hg (g : G) (a : X) (ha : a ∈ interior E) : g • a ∈ interior E := by
    have ho := (isOpen_interior (s := E)).preimage (continuous_const_smul (T := X) g⁻¹)
    refine interior_maximal (fun x hx => ?_) ho (by simpa)
    simpa using hiE g _ (interior_subset hx)
  exact ⟨_, isOpen_interior, hu, hg, F.comp ⟨inclusion interior_subset, continuous_inclusion _⟩,
    fun g x => he g (inclusion interior_subset x), fun a => hv a⟩

end KushkuleyBalanov

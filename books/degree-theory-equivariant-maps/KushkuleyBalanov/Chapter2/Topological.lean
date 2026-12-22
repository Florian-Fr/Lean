module

public import KushkuleyBalanov.Chapter2.FreePartition
public import KushkuleyBalanov.Chapter2.OrbitPieces
public import TopComb.TransformationGroups.CylinderData
public import TopComb.TransformationGroups.LargeFiniteSubgroups

/-!
# Chapter 2. Comparison for topological actions with free complement

For finite groups, the equivariant extension on the cylinder has a compact zero
set with a compact set of representatives. Its translates are pairwise disjoint.
Counting those translates gives the degree congruence. For infinite compact Lie
groups, restriction to finite subgroups gives equality of the degrees.

The sphere action is by homeomorphisms. The proof uses neither a linear action
on the target nor a differentiable structure on the source.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric TauCeti unitInterval TopComb
open TopComb.EquivHopf

namespace KushkuleyBalanov

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (hE : finrank ℝ E = m + 1)
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (hf : ∀ x ∉ N, ∀ g : G, g • x = x → g = 1)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)

include hE hφ hψ hf hH h₀ h₁

/-- **Lemma 2.2**, free complement, topological actions. The closed ball extension
agrees with all prescribed data, and every zero belongs to exactly one translate
of the compact set D. The translates use the action on the first coordinate. -/
theorem lemma_2_2_topological [Finite G] (hc : IsClosed N) :
    ∃ (F : C(M × I, V)) (D : Set (M × I)), (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ x, F (x, 0) = (φ x : V)) ∧ (∀ x, F (x, 1) = (ψ x : V)) ∧
      (∀ (x : N) t, F (x, t) = (H (x,t) : V)) ∧
      (∀ (g : G) x t, F (g • x, t) = radialHomeomorph (Homeomorph.smul g) (F (x,t))) ∧
      IsCompact D ∧ D ⊆ F ⁻¹' {0} ∧
      ∀ p, F p = 0 → ∃! g : G, (g⁻¹ • p.1, p.2) ∈ D := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  let _ : MulAction G (M × I) :=
    { smul := fun g p => (g • p.1, p.2)
      one_smul := fun p => Prod.ext (one_smul G p.1) rfl
      mul_smul := fun g k p => Prod.ext (mul_smul g k p.1) rfl }
  have : ContinuousConstSMul G (M × I) := ⟨fun g =>
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨f, fe, f0, f1, fN⟩ := exists_cylinder_data hc hN φ ψ hφ hψ H hH h₀ h₁
  have hl (p : M × I) (hp : p ∉ cylinderDataSet N) : IsLocallyEuclideanAt p (m + 1 + 1) :=
    isLocallyEuclideanAt_cylinder hE p.1 p.2
      (fun h => hp (Or.inr (Or.inl h))) (fun h => hp (Or.inr (Or.inr h)))
  obtain ⟨F, D, hB, hF, he, hD, hs, hu⟩ := exists_ball_map_partition Fact.out
    (isClosed_cylinderDataSet hc) (cylinderDataSet_invariant hN) hl
    (fun p hp g hg => hf p.1 (fun h => hp (Or.inl h)) g (congrArg Prod.fst hg)) f fe
  exact ⟨F, D, hB,
    fun x => (hF ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (congrArg Subtype.val (f0 x)),
    fun x => (hF ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (congrArg Subtype.val (f1 x)),
    fun x t => (hF ⟨(x.val, t), Or.inl x.2⟩).trans (congrArg Subtype.val (fN x t)),
    fun g x t => he g (x,t), hD, hs, hu⟩

variable [ConnectedSpace M] (o : HomologicalOrientation M E (m + 1))
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- **Theorem 2.1′** for topological actions, with free complement. For comparison,
only the restriction of the homotopy to the closed nonfree locus is needed. -/
theorem theorem_2_1_prime_topological [Finite G] :
    ∃ a : ℤ, o.degree oS hE ψ - o.degree oS hE φ = a * (Nat.card G : ℤ) := by
  let τ := MulAction.toPermHom G M
  have ht : ∀ g : G, Continuous (τ g) := fun g => continuous_const_smul g
  have hs : nonfreeSet τ ⊆ N := by
    rintro x ⟨g, hg, hx⟩
    exact Classical.byContradiction fun hn => hg (hf x hn g hx)
  let H' := H.comp (⟨Prod.map (inclusion hs) id, (continuous_inclusion _).prodMap continuous_id⟩ :
    C(nonfreeSet τ × I, N × I))
  obtain ⟨F, D, _, h0, h1, _, he, hc, hD, hp⟩ :=
    lemma_2_2_topological hE φ ψ hφ hψ (nonfreeSet_invariant τ)
      (fun x hx g hg => Classical.byContradiction fun hn => hx ⟨g, hn, hg⟩) H'
      (fun g x => hH g (inclusion hs x)) (fun x => h₀ (inclusion hs x))
      (fun x => h₁ (inclusion hs x)) (isClosed_nonfreeSet τ ht)
  let Q := G ⧸ (⊥ : Subgroup G)
  let e : Q ≃* G := QuotientGroup.quotientBot
  let R (a : Q) := {p : M × I | ((e a)⁻¹ • p.1, p.2) ∈ D}
  let K (_ : Unit) (a : Q) := cylι M ⁻¹' R a
  have hK (i : Unit) (a : Q) : IsCompact (K i a) := by
    have hrc : IsClosed (R a) := hc.isClosed.preimage
      (((continuous_const_smul (e a)⁻¹).comp continuous_fst).prodMk continuous_snd)
    apply (isOpenEmbedding_cylι M).isInducing.isCompact_preimage' hrc.isCompact
    rintro ⟨x,t⟩ hx
    have hz : F ((e a)⁻¹ • x, t) = 0 := hD hx
    have nz (v : sphere (0 : V) 1) : (v : V) ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; exact one_pos)
    rw [mem_range_cylι]
    exact ⟨fun ht => nz (φ _) ((h0 _).symm.trans (by rwa [show t = 0 from Subtype.ext ht] at hz)),
      fun ht => nz (ψ _) ((h1 _).symm.trans (by rwa [show t = 1 from Subtype.ext ht] at hz))⟩
  have hg (i : Unit) (g : G) (x : M) (t : ioo) :
      (τ g x, t) ∈ K i (↑g) ↔ (x,t) ∈ K i (↑(1 : G)) := by
    change (g⁻¹ • (g • x), _) ∈ D ↔ ((1 : G)⁻¹ • x, _) ∈ D
    rw [inv_smul_smul, inv_one, one_smul]
    rfl
  have hp' (p : M × ioo) (hz : F (cylι M p) = 0) :
      ∃! b : Σ _ : Unit, Q, p ∈ K b.1 b.2 := by
    obtain ⟨g, h, hu⟩ := hp _ hz
    refine ⟨⟨(), (↑g : Q)⟩, h, ?_⟩
    rintro ⟨⟨⟩, a⟩ ha
    exact congrArg (Sigma.mk ()) (e.injective (hu (e a) ha))
  obtain ⟨c, h⟩ := theorem_2_1_prime_of_partition_homeomorph o hE oS τ ht
    (fun g => radialHomeomorph (Homeomorph.smul g)) (fun _ => radialHomeomorph_zero _)
    φ ψ F h0 h1 he (fun _ : Unit => ⊥) K hK hg hp'
  exact ⟨c (), by simpa using h⟩

/-- **Theorem 2.1** on the free part of a closed topological manifold. -/
theorem theorem_2_1_topological [Finite G] :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  obtain ⟨a, ha⟩ := theorem_2_1_prime_topological hE φ ψ hφ hψ hN hf H hH h₀ h₁ o oS
  exact Int.modEq_iff_dvd.mpr ⟨a, ha.trans (mul_comm _ _)⟩

/-- For arbitrary topological actions, the degree difference is divisible by the
order of every finite subgroup acting freely off the homotopy set. -/
theorem finite_subgroup_card_dvd_topological (K : Subgroup G) (hK : Finite K) :
    (Nat.card K : ℤ) ∣ o.degree oS hE ψ - o.degree oS hE φ :=
  Int.modEq_iff_dvd.mp (theorem_2_1_topological (G := K) hE φ ψ
    (fun g => hφ g) (fun g => hψ g) (fun g => hN g)
    (fun x hx g hg => Subtype.ext (hf x hx g hg)) H (fun g => hH g) h₀ h₁ o oS)

/-- **Corollary 2.4** (p. 37). For arbitrary actions by homeomorphisms, degrees
are congruent modulo the order of the finite group, or equal for an infinite
compact Lie group, where the Lean modulus is zero. -/
theorem corollary_2_4_topological [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  cases finite_or_infinite G with
  | inl h => exact theorem_2_1_topological hE φ ψ hφ hψ hN hf H hH h₀ h₁ o oS
  | inr h =>
    have he := eq_zero_of_forall_finite_subgroup_card_dvd hG
      (finite_subgroup_card_dvd_topological hE φ ψ hφ hψ hN hf H hH h₀ h₁ o oS)
    exact Int.modEq_iff_dvd.mpr (he.symm ▸ dvd_zero _)

end KushkuleyBalanov

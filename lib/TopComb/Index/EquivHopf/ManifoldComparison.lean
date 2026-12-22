module

public import TopComb.Index.EquivHopf.ManifoldExtension
public import TopComb.Index.EquivHopf.ManifoldLocalDegree
public import TopComb.Index.EquivHopf.ManifoldOrientation
public import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# The comparison principle on the free part of a closed smooth manifold

For a finite group acting smoothly on the source and orthogonally on the target,
an equivariant homotopy on a closed invariant subset containing all nonfree points
implies congruence of the endpoint degrees modulo the order of the group. This is
the smooth free-part case of Kushkuley and Balanov, Theorem 2.1 and Corollary 2.4.
The maps and the homotopy themselves need only be continuous.
-/

@[expose] public section

noncomputable section

open Set Topology Metric TauCeti Module unitInterval
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {M E V : Type} {G : Type*} [Group G]

/-- Lift an action on the base to the open cylinder by leaving time fixed. -/
def cylinderAction (τ : G →* Equiv.Perm M) : G →* Equiv.Perm (M × ioo) where
  toFun g := Equiv.prodCongr (τ g) (Equiv.refl _)
  map_one' := by ext p <;> simp [Equiv.Perm.one_apply]
  map_mul' g h := by ext p <;> simp [Equiv.Perm.mul_apply]

variable [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- All small values lie on a compact part of the open cylinder on which the
action is free, provided every zero is interior and has trivial stabilizer. -/
theorem exists_free_cylinder_sublevel [Finite G]
    (τ : G →* Equiv.Perm M) (hτ : ∀ g, Continuous (τ g))
    (F : C(M × I, V)) (h0 : ∀ x, F (x, 0) ≠ 0) (h1 : ∀ x, F (x, 1) ≠ 0)
    (hf : ∀ x t, F (x, t) = 0 → ∀ g, τ g x = x → g = 1) :
    ∃ ε : ℝ, 0 < ε ∧ IsCompact {p | ‖F (cylι M p)‖ ≤ ε} ∧
      ∀ p, ‖F (cylι M p)‖ ≤ ε → ∀ g, cylinderAction τ g p = p → g = 1 := by
  let U : Set (M × I) := range (cylι M) ∩ ⋂ g : G, {p | τ g p.1 = p.1 → g = 1}
  have ho : IsOpen U := by
    refine (isOpenEmbedding_cylι M).isOpen_range.inter (isOpen_iInter_of_finite fun g => ?_)
    by_cases hg : g = 1
    · simp [hg]
    · simpa only [hg, imp_false, Function.comp_apply, ne_eq] using
        (isOpen_ne_fun ((hτ g).comp (continuous_fst (Y := I))) continuous_fst)
  have hz : ∀ p ∈ Uᶜ, 0 < ‖F p‖ := by
    rintro ⟨x, t⟩ hp
    refine norm_pos_iff.mpr fun he => hp ⟨?_, mem_iInter.mpr (hf x t he)⟩
    rw [mem_range_cylι]
    exact ⟨fun ht => h0 x (by rwa [show t = 0 from Subtype.ext ht] at he),
      fun ht => h1 x (by rwa [show t = 1 from Subtype.ext ht] at he)⟩
  obtain ⟨ε, hε, hs⟩ : ∃ ε : ℝ, 0 < ε ∧ {p | ‖F p‖ ≤ ε} ⊆ U := by
    rcases Uᶜ.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q _ => by
        by_contra hn
        exact Set.notMem_empty q (h ▸ (show q ∈ Uᶜ from hn))⟩
    obtain ⟨p, hp, hm⟩ := ho.isClosed_compl.isCompact.exists_isMinOn h F.continuous.norm.continuousOn
    refine ⟨‖F p‖ / 2, half_pos (hz p hp), fun q hq => ?_⟩
    by_contra hn
    exact (half_lt_self (hz p hp)).not_ge ((hm (show q ∈ Uᶜ from hn)).trans hq)
  have hc := (isClosed_le F.continuous.norm (continuous_const (y := ε))).isCompact
  refine ⟨ε, hε, (isOpenEmbedding_cylι M).isInducing.isCompact_preimage' hc
    (hs.trans inter_subset_left), fun p hp g hg => ?_⟩
  exact mem_iInter.mp (hs hp).2 g (congrArg Prod.fst hg)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [ConnectedSpace M]
  [FiniteDimensional ℝ V] {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  [Fintype G] (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)

include hτ hρ in
/-- A vector-valued equivariant homotopy all of whose zeros are free gives an integral
multiple of the group order as the difference of the degrees. -/
theorem card_dvd_degree_sub_of_free_zeros
    (φ ψ : C(M, sphere (0 : V) 1)) (F : C(M × I, V))
    (h0 : ∀ x, F (x, 0) = (φ x : V)) (h1 : ∀ x, F (x, 1) = (ψ x : V))
    (he : ∀ g x t, F (τ g x, t) = ρ g (F (x, t)))
    (hf : ∀ x t, F (x, t) = 0 → ∀ g, τ g x = x → g = 1) :
    (Fintype.card G : ℤ) ∣ o.degree oS hE ψ - o.degree oS hE φ := by
  have nz (v : sphere (0 : V) 1) : (v : V) ≠ 0 :=
    norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; exact one_pos)
  obtain ⟨δ, hd, hc, hfree⟩ := exists_free_cylinder_sublevel τ (fun g => (hτ g).continuous)
    F (fun x => (h0 x).symm ▸ nz (φ x)) (fun x => (h1 x).symm ▸ nz (ψ x)) hf
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  have : ContractibleSpace ioo :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  have : IsManifold 𝓘(ℝ, E × ℝ) ∞ (M × ioo) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod («I» := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) M ioo
  have ht (g : G) : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ (cylinderAction τ g) := by
    rw [modelWithCornersSelf_prod]
    exact ((hτ g).comp contMDiff_fst).prodMk contMDiff_snd
  have hP : finrank ℝ (E × ℝ) = m + 1 + 1 := by rw [finrank_prod, hE, finrank_self]
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  obtain ⟨oP⟩ := nonempty_cylinder_orientation o hE
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hV
  have hdvd := card_dvd_localDegree_of_free_sublevel oP oV hP hV (cylinderAction τ) ht ρ hρ
    (F.comp ⟨cylι M, continuous_cylι M⟩) (fun g p => he g _ _) hd hc hfree
  obtain ⟨s, hs, heq⟩ := localDegree_cylinder_eq o hE oP hP oV oS
  rw [heq φ ψ F h0 h1] at hdvd
  rcases hs with rfl | rfl <;> simpa only [one_mul, neg_one_mul, dvd_neg] using hdvd

include hτ hρ in
/-- **Equivariant degree comparison.** The maps agree up to equivariant homotopy
on a closed invariant subset containing every nonfree point. -/
theorem card_dvd_degree_sub_manifold
    (φ ψ : C(M, sphere (0 : V) 1))
    (hφ : ∀ g x, (φ (τ g x) : V) = ρ g (φ x))
    (hψ : ∀ g x, (ψ (τ g x) : V) = ρ g (ψ x))
    {N : Set M} (hc : IsClosed N) (hN : ∀ g x, x ∈ N → τ g x ∈ N)
    (hf : ∀ x ∉ N, ∀ g, τ g x = x → g = 1)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ g (x : N) t, (H (⟨τ g x, hN g x x.2⟩, t) : V) = ρ g (H (x, t) : V))
    (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x) :
    (Fintype.card G : ℤ) ∣ o.degree oS hE ψ - o.degree oS hE φ := by
  obtain ⟨F, h0, h1, he, h⟩ := exists_equivariant_cylinder_extension
    τ (fun g => (hτ g).continuous) ρ φ ψ hφ hψ hc hN H hH h₀ h₁
  refine card_dvd_degree_sub_of_free_zeros o hE oS τ hτ ρ hρ φ ψ F h0 h1 he
    (fun x t hz => hf x fun hx => ?_)
  have hv := h ⟨x, hx⟩ t
  have hn := mem_sphere_zero_iff_norm.mp (H (⟨x, hx⟩, t)).property
  rw [← hv] at hn
  change ‖F (x, t)‖ = 1 at hn
  simp [hz] at hn

end TopComb.EquivHopf

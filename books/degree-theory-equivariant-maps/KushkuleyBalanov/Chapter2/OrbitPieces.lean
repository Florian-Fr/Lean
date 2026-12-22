module

public import KushkuleyBalanov.Chapter2.Section1
public import TopComb.Index.EquivHopf.OrbitPieces
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Chapter 2, §2.1. Counting compact pieces of the zero set

The implication from a partition as in Lemma 2.2 to Theorem 2.1′ uses neither
smoothness nor freeness. It applies also to non-discrete compact zero sets.
-/

@[expose] public section

noncomputable section

open Set Module Metric TauCeti TopComb.EquivHopf unitInterval

namespace KushkuleyBalanov

variable {M E V : Type} {G : Type*} [Group G] [Finite G]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

variable
    (τ : G →* Equiv.Perm M) (hτ : ∀ g, Continuous (τ g))
    (ρ : G →* (V ≃L[ℝ] V)) (L : G → V ≃ₜ V) (hL : ∀ g, L g 0 = 0)
    (φ ψ : C(M, sphere (0 : V) 1)) (F : C(M × I, V))
    (h0 : ∀ x, F (x, 0) = (φ x : V)) (h1 : ∀ x, F (x, 1) = (ψ x : V))
    (he : ∀ g x t, F (τ g x, t) = ρ g (F (x, t)))
    (heL : ∀ g x t, F (τ g x, t) = L g (F (x, t)))
    {ι : Type*} [Fintype ι] (H : ι → Subgroup G)
    (K : ∀ i, G ⧸ H i → Set (M × ioo)) (hc : ∀ i a, IsCompact (K i a))
    (hK : ∀ i (g : G) x t, (τ g x, t) ∈ K i (g : G ⧸ H i) ↔ (x, t) ∈ K i (↑(1 : G)))
    (hp : ∀ p, F (cylι M p) = 0 → ∃! b : Σ i, G ⧸ H i, p ∈ K b.1 b.2)

include hτ h0 h1 hL heL hc hK hp in
/-- **Theorem 2.1′, counting step** (p. 32). Suppose the zeros of an equivariant
extension form a finite partition by compact pieces indexed by the cosets of the
subgroups Hᵢ. The piece at gHᵢ is the translate by g of the piece at Hᵢ. -/
theorem theorem_2_1_prime_of_partition_homeomorph :
    ∃ c : ι → ℤ, o.degree oS hE ψ - o.degree oS hE φ = ∑ i, c i * (H i).index := by
  classical
  let : ∀ i, Fintype (G ⧸ H i) := fun _ => Fintype.ofFinite _
  have : ContractibleSpace ioo :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  let f := F.comp (⟨cylι M, continuous_cylι M⟩ : C(M × ioo, M × I))
  have hZ : IsCompact (f ⁻¹' {0}) := by
    apply (isOpenEmbedding_cylι M).isInducing.isCompact_preimage'
      (isClosed_singleton.preimage F.continuous).isCompact
    rintro ⟨x,t⟩ (hx : F (x,t) = 0)
    have nz (v : sphere (0 : V) 1) : (v : V) ≠ 0 :=
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; exact one_pos)
    rw [mem_range_cylι]
    exact ⟨fun ht => nz (φ x) ((h0 x).symm.trans (by rwa [show t = 0 from Subtype.ext ht] at hx)),
      fun ht => nz (ψ x) ((h1 x).symm.trans (by rwa [show t = 1 from Subtype.ext ht] at hx))⟩
  let T (g : G) : M × ioo ≃ₜ M × ioo :=
    Homeomorph.prodCongr
      ⟨τ g, hτ g, by
        change Continuous (⇑((τ g)⁻¹))
        rw [← map_inv]
        exact hτ _⟩ (Homeomorph.refl _)
  let D (i : ι) := K i (↑(1 : G))
  have hD (i : ι) : IsClosed ((f ⁻¹' {0}) \ D i) := by
    let J := {b : Σ i, G ⧸ H i // b ≠ ⟨i, ↑(1 : G)⟩}
    have hd : (f ⁻¹' {0}) \ D i = (f ⁻¹' {0}) ∩ ⋃ b : J, K b.val.1 b.val.2 := by
      ext p
      constructor
      · rintro ⟨hz, hn⟩
        obtain ⟨b, hb, _⟩ := hp p hz
        exact ⟨hz, mem_iUnion.mpr ⟨⟨b, by rintro rfl; exact hn hb⟩, hb⟩⟩
      · rintro ⟨hz, hu⟩
        obtain ⟨b, hb⟩ := mem_iUnion.mp hu
        exact ⟨hz, fun hm => b.property ((hp p hz).unique hb hm)⟩
    rw [hd]
    exact hZ.isClosed.inter (isClosed_iUnion_of_finite fun b => (hc _ _).isClosed)
  have hm (i : ι) (a : G ⧸ H i) (p : M × ioo) : (T a.out).symm p ∈ D i ↔ p ∈ K i a := by
    have ht (q : M × ioo) : T a.out q ∈ K i a ↔ q ∈ D i := by
      have ha : (↑a.out : G ⧸ H i) = a := Quotient.out_eq a
      change ((τ a.out) q.1, q.2) ∈ K i a ↔ (q.1, q.2) ∈ K i (↑(1 : G))
      simpa only [ha] using hK i a.out q.1 q.2
    rw [← ht, Homeomorph.apply_symm_apply]
  have hP : finrank ℝ (E × ℝ) = m + 1 + 1 := by rw [finrank_prod, hE, finrank_self]
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  obtain ⟨oP⟩ := nonempty_cylinder_orientation o hE
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hV
  obtain ⟨c, hd⟩ := localDegree_eq_sum_card_mul oP oV hP hV f
    (fun i (a : G ⧸ H i) => T a.out) (fun _ a => L a.out)
    (fun _ a p => heL a.out p.1 _) (fun _ a => hL a.out) hZ D hD
    (fun p hz => (existsUnique_congr (fun (b : Σ i, G ⧸ H i) => hm b.1 b.2 p)).mpr (hp p hz))
  obtain ⟨s, hs, heq⟩ := lemma_2_1 o hE oS oP hP oV
  unfold f at hd
  rw [heq φ ψ F h0 h1] at hd
  refine ⟨fun i => s * c i, ?_⟩
  calc
    _ = s * (s * (o.degree oS hE ψ - o.degree oS hE φ)) := by rcases hs with rfl | rfl <;> ring
    _ = _ := by
      rw [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      ring

include hτ h0 h1 he hc hK hp in
/-- **Theorem 2.1′, counting step**, for a linear target action. -/
theorem theorem_2_1_prime_of_partition :
    ∃ c : ι → ℤ, o.degree oS hE ψ - o.degree oS hE φ = ∑ i, c i * (H i).index :=
  theorem_2_1_prime_of_partition_homeomorph o hE oS τ hτ
    (fun g => (ρ g).toHomeomorph) (fun g => map_zero (ρ g)) φ ψ F h0 h1 he H K hc hK hp

include hτ h0 h1 he hc hK hp in
/-- **Theorem 2.1, counting step** (p. 32). The modulus is the greatest common
divisor of the orbit sizes of the pieces. The empty partition gives equality. -/
theorem theorem_2_1_of_partition :
    o.degree oS hE φ ≡ o.degree oS hE ψ
      [ZMOD (↑(Finset.univ.gcd (fun i => (H i).index) : ℕ) : ℤ)] := by
  obtain ⟨c, hd⟩ := theorem_2_1_prime_of_partition o hE oS τ hτ ρ φ ψ F h0 h1 he H K hc hK hp
  rw [Int.modEq_iff_dvd, hd]
  exact Finset.dvd_sum fun i hi =>
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hi)) _

end KushkuleyBalanov

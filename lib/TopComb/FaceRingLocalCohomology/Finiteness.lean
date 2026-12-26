module

public import TopComb.FaceRingLocalCohomology.Hochster
public import TopComb.LocalHomology.Buchsbaum

/-!
# Vanishing and finiteness of the local cohomology of a face ring

Let `K ≠ ∅` be a simplicial complex of dimension `d` on a finite set of vertices and `k` a field, so
that the Krull dimension of the face ring `k[K]` is `d + 1`. The local cohomology `H^i_𝔪(k[K])` for
the ideal `𝔪` of the variables is the cohomology of the Čech complex of the variables, see
`TopComb.FaceRingLocalCohomology.cechCohomologyEquiv`.

* `TopComb.FaceRingLocalCohomology.natCast_le_faceDepth_iff_cechCohomology`: **depth and local
  cohomology**: the local cohomology vanishes below degree `r` if and only if `depth k[K] ≥ r`.
* `TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_cechCohomology`: `k[K]` is Cohen–Macaulay
  if and only if `H^i_𝔪(k[K]) = 0` for all `i < d + 1`.
* `TopComb.FaceRingLocalCohomology.finite_cechCohomology_iff`: `H^i_𝔪(k[K])` has finite length if
  and only if `H̃_{i - |σ| - 1}(link σ; k) = 0` for all nonempty faces `σ` with at most `i`
  vertices. In this case it is the reduced cohomology of `K` in degree `i - 1`
  (`TopComb.FaceRingLocalCohomology.finrank_cechCohomology`).
* `TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_cechCohomology`: **Buchsbaum complexes**:
  `K` is Buchsbaum over `k` if and only if `H^i_𝔪(k[K])` has finite length for all `i < d + 1`.
* `TopComb.FaceRingLocalCohomology.finrank_cechCohomology_of_chartedSpace`: for a triangulated
  closed manifold the local cohomology of the face ring below the top is the reduced cohomology of
  the manifold.

The modules here are `ℤ^ι`-graded, and each has finite length over the polynomial ring if and only
if it has finite dimension over `k`; the statements are about the dimension over `k`.

## References

* P. Schenzel, *On the number of faces of simplicial complexes and the purity of Frobenius*, Math.
  Z. 178 (1981), 125–142.
* M. Hochster, *Cohen–Macaulay rings, combinatorics, and simplicial complexes*, in: Ring Theory II,
  Dekker, 1977, 171–223.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRing

namespace TopComb.FaceRingLocalCohomology

universe u w

/-! ### Vanishing -/

section Vanishing

variable {ι : Type w} [Fintype ι] [LinearOrder ι] {k : Type u} [Field k]
  {K : PreAbstractSimplicialComplex ι}

/-- The local cohomology of the face ring vanishes in all degrees below `r` if and only if for every
face `σ`, including the empty face, `H̃_i(link σ; k) = 0` for `i < r - |σ| - 1`. -/
theorem forall_subsingleton_cechCohomology_iff {r : ℕ} :
    (∀ i < r, Subsingleton
      (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i)) ↔
        ∀ σ ∈ augFaces K, IsAcyclicBelow k (link K σ) (r - σ.card) := by
  simp only [subsingleton_cechCohomology_iff_acyc]
  constructor
  · intro h σ hσ
    refine isAcyclicBelow_iff.mpr fun j hj => ?_
    have h1 := h (j + σ.card) (by omega) σ hσ (by omega)
    rwa [Nat.add_sub_cancel] at h1
  · exact fun h i hi σ hσ hc => isAcyclicBelow_iff.mp (h σ hσ) _ (by omega)

/-- **Depth and local cohomology.** The depth of the face ring is at least `r` if and only if its
local cohomology vanishes in all degrees below `r`. -/
theorem natCast_le_faceDepth_iff_cechCohomology {r : ℕ} :
    (r : ℕ∞) ≤ faceDepth k K ↔ ∀ i < r, Subsingleton
      (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) := by
  rw [forall_subsingleton_cechCohomology_iff, le_depth_iff]

/-- **Cohen–Macaulay face rings and local cohomology.** Let `K` have dimension `d`. The ring `k[K]`
is Cohen–Macaulay if and only if `H^i_𝔪(k[K])` vanishes for all `i` below the Krull dimension
`d + 1`. -/
theorem ringIsCohenMacaulay_iff_cechCohomology {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) : TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k) ↔
      ∀ i < d + 1, Subsingleton
        (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) := by
  rw [ringIsCohenMacaulay_stanleyReisnerRing_iff, ← faceDepth_eq_iff_isCohenMacaulay hd hσ,
    ← natCast_le_faceDepth_iff_cechCohomology]
  exact ⟨fun h => h.ge, fun h => le_antisymm (faceDepth_le_dimension hd hσ) h⟩

/-- The local cohomology vanishes above the Krull dimension. -/
theorem subsingleton_cechCohomology_of_lt {i : ℕ} (hi : ∀ σ ∈ K, σ.card < i) (h0 : 0 < i) :
    Subsingleton (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) := by
  refine subsingleton_cechCohomology_iff_acyc.mpr fun σ hσ hc =>
    Leray.acyc_of_card_ne fun s hs h => ?_
  rw [augFaces_link hσ, Leray.mem_link] at hs
  have h1 : (s ∪ σ).card = i := by rw [card_union_of_disjoint hs.1]; omega
  rcases hs.2 with h2 | h2
  · rw [h2, card_empty] at h1
    omega
  · have := hi _ h2
    omega

omit [Fintype ι] in
/-- The complex without vertices has reduced homology in degree `-1`. -/
theorem not_acyc_zero_of_eq_bot {L : PreAbstractSimplicialComplex ι} (h : L = ⊥) :
    ¬ Acyc k (augFaces L) 0 := by
  intro h'
  obtain ⟨v, hv⟩ := (isAcyclicBelow_iff.mpr fun j hj => by
    obtain rfl : j = 0 := by omega
    exact h' : IsAcyclicBelow k L 1).exists_mem
  exact notMem_bot (h ▸ hv)

omit [Fintype ι] in
/-- The link of a facet has no vertices. -/
theorem link_eq_bot_of_maximal {σ : Finset ι} (hσ : Maximal (· ∈ K) σ) : link K σ = ⊥ := by
  by_contra hne
  obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot hne
  have hτne := (link K σ).isRelLowerSet_faces hτ |>.1
  obtain ⟨-, hdis, hτ⟩ := mem_link.mp hτ
  have := hσ.2 hτ subset_union_right
  exact hτne.ne_empty (disjoint_self_iff_empty _ |>.mp
    (hdis.mono_right (subset_union_left.trans this)))

/-- **Nonvanishing.** The local cohomology is not zero in the degree `|σ|` for each facet `σ`, in
particular in the degree of the Krull dimension. -/
theorem nontrivial_cechCohomology {σ : Finset ι} (hσ : Maximal (· ∈ K) σ) : Nontrivial
    (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) σ.card) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_cechCohomology_iff_acyc]
  intro h
  have h1 := h σ (Or.inr hσ.prop) le_rfl
  rw [Nat.sub_self] at h1
  exact not_acyc_zero_of_eq_bot (link_eq_bot_of_maximal hσ) h1

end Vanishing

/-! ### Finite length -/

section Finite

variable {ι : Type w} [Fintype ι] [LinearOrder ι] {k : Type u} [Field k]
  {K : PreAbstractSimplicialComplex ι} {i : ℕ}

/-- The index of the part of degree zero. -/
def zeroIndex (ι : Type*) (i : ℕ) : HochsterIndex ι i := ⟨0, by simp⟩

omit [Fintype ι] in
/-- If the links of the nonempty faces have no homology in the degrees that occur in Hochster's
formula, all parts of nonzero degree vanish. -/
theorem subsingleton_linkCohomology_of_ne_zero
    (h : ∀ σ ∈ K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card)) {b : HochsterIndex ι i}
    (hb : b ≠ zeroIndex ι i) : Subsingleton (linkCohomology k K i b) := by
  have hne : b.1.support ≠ ∅ := fun h0 =>
    hb (Subtype.ext (Finsupp.support_eq_empty.mp h0))
  refine (Module.subsingleton_dual_iff k).mpr
        (MonomialIdeals.subsingleton_homologyOfCard_iff.mpr ?_)
  by_cases hbK : b.1.support ∈ augFaces K
  · rw [← augFaces_link hbK]
    exact h _ (hbK.resolve_left hne) b.2
  · rw [Leray.link_eq_empty (isLowerSet_augFaces K) hbK]
    exact acyc_empty _

/-- If the links of the nonempty faces have no homology in the degrees that occur in Hochster's
formula, the local cohomology is the part of degree zero. -/
def cechCohomologyEquivZero
    (h : ∀ σ ∈ K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card)) :
    cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i ≃ₗ[k]
      linkCohomology k K i (zeroIndex ι i) :=
  (cechCohomologyEquiv k K i).trans <| LinearEquiv.ofBijective
    ((LinearMap.proj (zeroIndex ι i)).comp (directSumCoe k K i)) (by
      classical
      constructor
      · rw [injective_iff_map_eq_zero]
        intro φ hφ
        refine DFinsupp.ext fun b => ?_
        by_cases hb : b = zeroIndex ι i
        · subst hb
          exact hφ
        · have := subsingleton_linkCohomology_of_ne_zero h hb
          exact Subsingleton.elim _ _
      · intro y
        refine ⟨DirectSum.of (linkCohomology k K i) (zeroIndex ι i) y, ?_⟩
        change DirectSum.of (linkCohomology k K i) (zeroIndex ι i) y (zeroIndex ι i) = y
        exact DirectSum.of_eq_same _ _)

theorem finite_linkCohomology (b : HochsterIndex ι i) :
    Module.Finite k (linkCohomology k K i b) := by
  have := finite_homologyOfCard (k := k) (Leray.link (augFaces K) b.1.support)
    (i - b.1.support.card)
  exact Module.finite_dual_iff k |>.mpr this

/-- **Local cohomology of finite length.** The local cohomology `H^i_𝔪(k[K])` has finite dimension
over `k` if and only if for every nonempty face `σ` with at most `i` vertices the reduced homology
of the link of `σ` vanishes in the degree `i - |σ| - 1`. -/
theorem finite_cechCohomology_iff :
    Module.Finite k (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) ↔
      ∀ σ ∈ K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card) := by
  classical
  constructor
  · intro hfin σ hσ hc
    by_contra hac
    have hfin' : Module.Finite k (DirectSum (HochsterIndex ι i) (linkCohomology k K i)) :=
      Module.Finite.equiv (cechCohomologyEquiv k K i)
    -- The degrees `-n · 1_σ` for `n ≥ 1` all have nonzero parts.
    have hsupp : ∀ n : ℕ, ((n + 1) • faceExp σ).support = σ := fun n => by
      rw [Finsupp.support_smul_eq (Nat.succ_ne_zero n), support_faceExp]
    let b : ℕ → HochsterIndex ι i := fun n => ⟨(n + 1) • faceExp σ, by rwa [hsupp]⟩
    have hb : Function.Injective b := fun n m h => by
      obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
      have := DFunLike.congr_fun (congrArg Subtype.val h) v
      simpa [b, faceExp_apply, hv] using this
    have hne : ∀ n, ∃ x : linkCohomology k K i (b n),
        ∃ ψ : Module.Dual k (linkCohomology k K i (b n)),
        ψ x = 1 := by
      intro n
      have h1 : Nontrivial (linkCohomology k K i (b n)) := by
        rw [← not_subsingleton_iff_nontrivial]
        intro h
        refine hac ?_
        have h2 := MonomialIdeals.subsingleton_homologyOfCard_iff.mp
          ((Module.subsingleton_dual_iff k).mp h)
        simp only [b, hsupp] at h2
        rwa [augFaces_link (Or.inr hσ)]
      obtain ⟨x, hx⟩ := exists_ne (0 : linkCohomology k K i (b n))
      obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k (linkCohomology k K i (b n)), ψ x ≠ 0 := by
        by_contra! h
        exact hx ((Module.forall_dual_apply_eq_zero_iff k x).mp h)
      exact ⟨x, (ψ x)⁻¹ • ψ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψ]⟩
    choose x ψ hψ using hne
    let Φ : DirectSum (HochsterIndex ι i) (linkCohomology k K i) →ₗ[k] (ℕ → k) :=
      LinearMap.pi fun n => (ψ n).comp ((LinearMap.proj (b n)).comp (directSumCoe k K i))
    have hΦ : ∀ n, Φ (DirectSum.of (linkCohomology k K i) (b n) (x n)) = Pi.single n 1 := by
      intro n
      funext m
      change ψ m ((DirectSum.of (linkCohomology k K i) (b n) (x n)) (b m)) = _
      by_cases hnm : n = m
      · subst hnm
        rw [DirectSum.of_eq_same, hψ, Pi.single_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ fun h => hnm (hb h.symm), map_zero,
          Pi.single_eq_of_ne (Ne.symm hnm)]
    have hli : LinearIndependent k fun n => DirectSum.of (linkCohomology k K i) (b n) (x n) := by
      refine LinearIndependent.of_comp Φ ?_
      rw [show Φ ∘ (fun n => DirectSum.of (linkCohomology k K i) (b n) (x n)) =
        fun n => Pi.single n 1 from funext hΦ]
      exact Pi.linearIndependent_single_one ℕ k
    exact not_finite_iff_infinite.mpr inferInstance (hli.finite)
  · intro h
    have := finite_linkCohomology (k := k) (K := K) (zeroIndex ι i)
    exact Module.Finite.equiv (cechCohomologyEquivZero h).symm

omit [Fintype ι] in
theorem homologyOfCard_congr {S T : Set (Finset ι)} (h : S = T) {j j' : ℕ} (hj : j = j') :
    Module.finrank k (homologyOfCard k S j) = Module.finrank k (homologyOfCard k T j') := by
  subst h hj
  rfl

/-- If the local cohomology `H^i_𝔪(k[K])` has finite length, its dimension is that of the reduced
homology `H̃_{i-1}(K; k)`. -/
theorem finrank_cechCohomology
    (h : ∀ σ ∈ K, σ.card ≤ i → Acyc k (augFaces (link K σ)) (i - σ.card)) :
    Module.finrank k (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) =
      Module.finrank k (homologyOfCard k (augFaces K) i) := by
  rw [(cechCohomologyEquivZero h).finrank_eq, Subspace.dual_finrank_eq]
  exact homologyOfCard_congr (by simp [zeroIndex]) (by simp [zeroIndex])

/-! ### Buchsbaum complexes -/

/-- **Buchsbaum complexes and local cohomology** (P. Schenzel, 1981). Let `K` be a complex of
dimension `d`. Then `K` is Buchsbaum over `k`, that is, pure with links of vertices that are
Cohen–Macaulay, if and only if the local cohomology `H^i_𝔪(k[K])` has finite length for all `i`
below the Krull dimension `d + 1`. -/
theorem isBuchsbaum_iff_finite_cechCohomology {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) : IsBuchsbaum k K ↔ ∀ i < d + 1, Module.Finite k
      (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) := by
  have hne : K ≠ ⊥ := by
    rintro rfl
    exact hσ.elim fun _ h => notMem_bot h.1
  simp only [finite_cechCohomology_iff]
  constructor
  · intro h i hi σ hσ hc
    have hpure : K.IsPure d := by
      obtain ⟨d', hd'⟩ := h.1
      obtain ⟨σ, hσ, hc⟩ := ‹∃ σ ∈ K, σ.card = d + 1›
      obtain ⟨τ, hτ, -, hτc⟩ := isPure_iff.mp hd' σ hσ
      have h₁ := hd'.card_le hσ
      have h₂ := hd τ hτ
      obtain rfl : d = d' := by omega
      exact hd'
    exact isAcyclicBelow_iff.mp ((isBuchsbaum_iff_of_isPure hpure hne).mp h σ hσ) _ (by omega)
  · intro h
    have hpure : K.IsPure d := by
      refine isPure_iff.mpr fun ρ hρ => ?_
      obtain ⟨σ, hρσ, hσ⟩ := (Set.toFinite K.faces).exists_le_maximal hρ
      refine ⟨σ, hσ.prop, hρσ, le_antisymm (hd σ hσ.prop) ?_⟩
      by_contra! hlt
      have h1 := h σ.card hlt σ hσ.prop le_rfl
      rw [Nat.sub_self] at h1
      exact not_acyc_zero_of_eq_bot (link_eq_bot_of_maximal hσ) h1
    refine (isBuchsbaum_iff_of_isPure hpure hne).mpr fun σ hσ =>
      isAcyclicBelow_iff.mpr fun j hj => ?_
    have h1 := h (j + σ.card) (by omega) σ hσ (by omega)
    rwa [Nat.add_sub_cancel] at h1

/-- **The local cohomology of the face ring of a Buchsbaum complex** (P. Schenzel, 1981). Below the
Krull dimension `d + 1` the dimension of `H^i_𝔪(k[K])` is that of `H̃_{i-1}(K; k)`. -/
theorem finrank_cechCohomology_of_isBuchsbaum (h : IsBuchsbaum k K) {d : ℕ} (hpure : K.IsPure d)
    (hne : K ≠ ⊥) (hi : i < d + 1) :
    Module.finrank k (cechCohomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) =
      Module.finrank k (homologyOfCard k (augFaces K) i) :=
  finrank_cechCohomology fun σ hσ _ =>
    isAcyclicBelow_iff.mp ((isBuchsbaum_iff_of_isPure hpure hne).mp h σ hσ) _ (by omega)

end Finite

/-- **The local cohomology of the face ring of a triangulated manifold.** Let `K` be a triangulation
of a topological manifold `X`, pure of dimension `d`. Below the Krull dimension `d + 1` of `k[K]`
the local cohomology `H^i_𝔪(k[K])` has finite length, and its dimension over `k` is that of the
reduced homology `H̃_{i-1}(K; k)`. -/
theorem finrank_cechCohomology_of_chartedSpace {ι : Type} [Fintype ι] [LinearOrder ι] {k : Type}
    [Field k] {K : PreAbstractSimplicialComplex ι} {X : Type} [TopologicalSpace X] {d i : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [T1Space X] (e : Nerve.Poly K ≃ₜ X)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) (hi : i < d + 1) :
    Module.Finite k
        (cechCohomology (MvPolynomial.X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) ∧
      Module.finrank k
          (cechCohomology (MvPolynomial.X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) =
        Module.finrank k (homologyOfCard k (augFaces K) i) :=
  have h := LocalHomology.isBuchsbaum_of_chartedSpace (R := k) d e
  ⟨finite_cechCohomology_iff.mpr fun σ hσ _ => isAcyclicBelow_iff.mp
    ((isBuchsbaum_iff_of_isPure hpure hne).mp h σ hσ) _ (by omega),
    finrank_cechCohomology_of_isBuchsbaum h hpure hne hi⟩

end TopComb.FaceRingLocalCohomology

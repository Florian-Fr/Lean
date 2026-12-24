module

public import TopComb.InvolutionPairs.FixedPairs

/-!
# Subcomplexes and the localization theorem for pairs with an involution

* `TopComb.RelGCWComplex.isGCofibration_subtype`: for a relative `G`-complex `(B, D)` in a `G`-space
  `X` the inclusion of `D` in the space `B` is a `G`-cofibration;
* `TopComb.isGCofibration_fixed_subcomplex`: the inclusion of the fixed points of a subcomplex;
* `TopComb.InvolutionPairs.relative_subcomplex`: the localization theorem for a finite dimensional
  `G`-complex `X`, `G = ℤ/2`, and a subcomplex `A`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval MulAction

namespace TopComb

/-- **The base of a relative** `G`**-complex** `(B, D)` inside a `G`-space is a `G`-cofibration in
the space `B`. -/
theorem RelGCWComplex.isGCofibration_subtype {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {D : Set X} (B : SubMulAction G X)
    (K : RelGCWComplex G (B : Set X) D) :
    IsGCofibration G ((↑) ⁻¹' D : Set B) := by
  refine ⟨K.isClosed_base.preimage continuous_subtype_val,
    fun g _ ha ↦ K.smul_mem_base g ha, ?_⟩
  intro Z _ _ _ f φ hf hφ hG h0
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact ⟨⟨fun p ↦ (hB.false p.2).elim, continuous_of_const fun p ↦ (hB.false p.2).elim⟩,
      fun _ _ x ↦ (hB.false x).elim, fun x ↦ (hB.false x).elim, fun _ x ↦ (hB.false x).elim⟩
  classical
  let r : X → B := fun x ↦ if h : x ∈ B then ⟨x, h⟩ else b₀
  have hr (x : B) : r x = x := dite_eq_left x.2
  have hrc : ContinuousOn r (B : Set X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun x ↦ (hr x).symm
  have hD {x : X} (hx : x ∈ D) : x ∈ B := K.base_subset hx
  obtain ⟨Φ, hΦ, hΦG, hΦ0, hΦA⟩ := K.exists_equivariant_homotopy_extension (Z := Z)
    (fun x ↦ f (r x)) (fun p ↦ φ (p.1, r p.2)) (f.continuous.comp_continuousOn hrc)
    (fun g x hx ↦ by
      have h₁ : r (g • x) = g • (⟨x, hx⟩ : B) := hr (g • (⟨x, hx⟩ : B))
      have h₂ : r x = ⟨x, hx⟩ := hr ⟨x, hx⟩
      rw [h₁, h₂, hf])
    (hφ.comp (continuous_fst.continuousOn.prodMk (hrc.comp continuous_snd.continuousOn
      fun p hp ↦ hD hp.2)) fun p hp ↦ ⟨mem_univ _, by
        have h₂ : r p.2 = ⟨p.2, hD hp.2⟩ := hr ⟨p.2, hD hp.2⟩
        rw [h₂]
        exact hp.2⟩)
    (fun g t a ha ↦ by
      have h₁ : r (g • a) = g • (⟨a, hD ha⟩ : B) := hr (g • (⟨a, hD ha⟩ : B))
      have h₂ : r a = ⟨a, hD ha⟩ := hr ⟨a, hD ha⟩
      dsimp only
      rw [h₁, h₂]
      exact hG g t _ ha)
    (fun a ha ↦ by
      have h₂ : r a = ⟨a, hD ha⟩ := hr ⟨a, hD ha⟩
      dsimp only
      rw [h₂]
      exact h0 _ ha)
  refine ⟨⟨fun p ↦ Φ (p.1, p.2), ?_⟩, fun g t x ↦ hΦG g t x x.2, fun x ↦ ?_, fun t a ha ↦ ?_⟩
  · refine continuousOn_univ.1 (hΦ.comp (Continuous.continuousOn (by fun_prop)) ?_)
    exact fun p _ ↦ ⟨mem_univ _, p.2.2⟩
  · exact (hΦ0 x x.2).trans (congrArg f (hr x))
  · exact (hΦA t a ha).trans (congrArg (fun y ↦ φ (t, y)) (hr a))

/-- **The fixed points of a subcomplex**: for a subcomplex `A` of a `G`-complex the inclusion of
`A^G` in `A` is a `G`-cofibration. -/
theorem isGCofibration_fixed_subcomplex {G X : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (K : GCWComplex G (univ : Set X)) (A : SubMulAction G X)
    (hA : K.IsSubcomplex (A : Set X) ∅) :
    IsGCofibration G (fixedSetSubMulAction G A : Set A) := by
  let 𝔉 : Set (Subgroup G) := {L | ⊤ ≤ L}
  have h := hA.toRelGCWComplex.isSubcomplex_isotropyIn (𝔉 := 𝔉)
    (fun L (hL : ⊤ ≤ L) g ↦ by
      have : L = ⊤ := top_le_iff.1 hL
      subst this
      exact (Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective).ge)
    (fun _ hL _ h ↦ le_trans hL h) (by simp)
  rw [empty_inter] at h
  have h₁ := h.rel.isGCofibration_subtype
  convert h₁ using 1
  ext x
  refine ⟨fun hx ↦ ⟨x.2, fun g _ ↦ mem_stabilizer_iff.2 (congrArg Subtype.val
    ((mem_fixedSetSubMulAction _ _).1 hx g))⟩, fun hx ↦ (mem_fixedSetSubMulAction _ _).2 fun g ↦ ?_⟩
  exact Subtype.ext (mem_stabilizer_iff.1 (hx.2 (Subgroup.mem_top g)))

namespace InvolutionPairs

open Volovikov.Periodicity (Cg)
open CyclicCohomologyRing BorelCyclicDegrees BorelInvolution

/-- **The localization theorem for a finite dimensional** `G`**-complex** `X`, `G = ℤ/2`, **and a
subcomplex** `A`. -/
theorem relative_subcomplex {R : Type} [CommRing R] (π : ResidueTwo R) (s : Coh 2 1) {X : Type}
    [TopologicalSpace X] [MulAction (Cg 2) X] [ContinuousSMul (Cg 2) X]
    (K : GCWComplex (Cg 2) (univ : Set X)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (A : SubMulAction (Cg 2) X) (hA : K.IsSubcomplex (A : Set X) ∅) :
    PairLocalization.Relative (ModuleCat.of R R) (powersT π s) (projB 2 X)
      (P := borelPair A) (fixedPairIncl A) := by
  have : T2Space X := t2Space_of_univ K
  obtain ⟨h₁, h₂⟩ := taut_and_finiteType π s K hd
  exact relative_of_taut π s A h₁
    (isBorelTaut_of_cofibration _ _ (isGCofibration_fixed_subcomplex K A hA)) h₂

end InvolutionPairs

end TopComb

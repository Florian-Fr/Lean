module

public import TopComb.InvolutionInvariant.InteriorSigns
public import TopComb.NormalFieldCuts.CollarFields

@[expose] public section

/-!
# Zero sets with two open parts

Let the zero set `Y` of a normal field be the disjoint union of two open parts `Y₀` and `Y₁`. A
functional `φ` on `Hᵈ(Y; ℝ)` is the sum of functionals `ψᵢ` on `Hᵈ(Yᵢ; ℝ)`, and the index of `Y` is
the sum of the indices of `Y₀` and `Y₁` (`TopComb.InvolutionInvariant.exists_split_functional`). If
`φ` has the signs of the induced orientation, then so has `ψᵢ`, also for a field that agrees with
the given one near `Yᵢ` (`TopComb.InvolutionInvariant.HasFamilySigns.of_part`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

section Split

variable {X : Type} [TopologicalSpace X] {Y : Set X} {A : Fin 2 → Set X} {m d : ℕ}

/-- **The index of a disjoint union of two open parts** `A₀`, `A₁` of `Y`. -/
theorem exists_split_functional (hA : ∀ i, A i ⊆ Y) (hAo : ∀ i, ∃ N, IsOpen N ∧ A i = Y ∩ N)
    (hd : Disjoint (A 0) (A 1)) (hc : Y ⊆ A 0 ∪ A 1) (h : m + m = d)
    [FiniteDimensional ℝ (AbsH ℝ Y m)] (φ : AbsH ℝ Y d →ₗ[ℝ] ℝ) :
    ∃ ψ : ∀ i, AbsH ℝ (A i) d →ₗ[ℝ] ℝ,
      (∀ i, ∀ y : A i, ∀ β : PairH ℝ Y {inclOf (hA i) y}ᶜ d,
        ψ i (absPull (inclOf (hA i)) d (toAbs _ d β)) = φ (toAbs _ d β)) ∧
      cupIndex h φ = cupIndex h (ψ 0) + cupIndex h (ψ 1) := by
  classical
  have hdd (i k : Fin 2) (hik : k ≠ i) (x) (hx : x ∈ A i) : x ∉ A k := fun hx' ↦ by
    fin_cases i <;> fin_cases k
    exacts [hik rfl, disjoint_left.1 hd hx hx', disjoint_left.1 hd hx' hx, hik rfl]
  have hj (i) : IsOpenEmbedding (inclOf (hA i)) := by
    obtain ⟨N, hN, h₁⟩ := hAo i
    refine ⟨Topology.IsEmbedding.inclusion (hA i), ?_⟩
    have h₂ : range (inclOf (hA i)) = Subtype.val ⁻¹' N := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨⟨y, h₁.symm.subset ⟨y.2, hy⟩⟩, rfl⟩⟩
      rintro ⟨x, rfl⟩
      exact (h₁.subset x.2).2
    exact h₂ ▸ hN.preimage continuous_subtype_val
  have hb : Bijective fun z : Σ i, A i ↦ inclOf (hA z.1) z.2 := by
    refine ⟨?_, fun y ↦ ?_⟩
    · rintro ⟨i, x, hx⟩ ⟨k, x', hx'⟩ h₁
      obtain rfl : x = x' := congrArg Subtype.val h₁
      obtain rfl : k = i := by_contra fun h₂ ↦ hdd i k h₂ x hx hx'
      rfl
    · exact (hc y.2).elim (fun hy ↦ ⟨⟨0, y, hy⟩, rfl⟩) fun hy ↦ ⟨⟨1, y, hy⟩, rfl⟩
  let e (n : ℕ) := LinearEquiv.ofBijective _ (bijective_familyPull (k := ℝ)
    (fun i ↦ inclOf (hA i)) hj hb n)
  let ψ (i) : AbsH ℝ (A i) d →ₗ[ℝ] ℝ :=
    φ ∘ₗ (e d).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun i ↦ AbsH ℝ (A i) d) i
  have hψ (x) : φ x = ψ 0 (absPull (inclOf (hA 0)) d x) + ψ 1 (absPull (inclOf (hA 1)) d x) := by
    refine (congrArg φ ((e d).symm_apply_apply x)).symm.trans ?_
    rw [← Finset.univ_sum_single (e d x), map_sum, map_sum, Fin.sum_univ_two]
    rfl
  refine ⟨ψ, fun i y β ↦ ?_, ?_⟩
  · have h₀ (k) (hk : k ≠ i) : absPull (inclOf (hA k)) d (toAbs _ d β) = 0 := by
      let f : C(A k, ({inclOf (hA i) y}ᶜ : Set Y)) := ⟨fun x ↦ ⟨inclOf (hA k) x, fun h₁ ↦
        hdd k i hk.symm x x.2 (congrArg Subtype.val h₁ ▸ y.2)⟩, by fun_prop⟩
      have h₁ := absPull_absPull (k := ℝ) f (incl ({inclOf (hA i) y}ᶜ : Set Y)) d (toAbs _ d β)
      rw [(absPull_val_eq_zero_iff _ d _).2 ⟨β, rfl⟩, map_zero] at h₁
      exact h₁.symm
    rw [hψ]
    fin_cases i
    · rw [h₀ 1 (by decide), map_zero, add_zero]
      rfl
    · rw [h₀ 0 (by decide), map_zero, zero_add]
      rfl
  · let E : AbsH ℝ Y m ≃ₗ[ℝ] AbsH ℝ (A 0) m × AbsH ℝ (A 1) m :=
      (e m).trans (LinearEquiv.piFinTwo ℝ fun i ↦ AbsH ℝ (A i) m)
    have : FiniteDimensional ℝ (AbsH ℝ (A 0) m × AbsH ℝ (A 1) m) := E.finiteDimensional
    have : FiniteDimensional ℝ (AbsH ℝ (A 0) m) :=
      Module.Finite.of_surjective (LinearMap.fst ℝ _ (AbsH ℝ (A 1) m)) LinearMap.fst_surjective
    have : FiniteDimensional ℝ (AbsH ℝ (A 1) m) :=
      Module.Finite.of_surjective (LinearMap.snd ℝ (AbsH ℝ (A 0) m) _) LinearMap.snd_surjective
    rw [cupIndex, cupIndex, cupIndex, ← quadIndex_prod]
    refine quadIndex_eq_of_linearEquiv E fun x ↦ ?_
    rw [cupForm_apply, hψ, absPull_cohomologyCup, absPull_cohomologyCup]
    rfl

end Split

section Restriction

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {q n d : ℕ} {T : X → X}
  {η η₁ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {Y Y₁ N : Set X}

/-- **The signs of the induced orientation for an open part** `Y₁ = Y ∩ N` of the zero set, and for
a field `η₁` that agrees with `η` near `Y₁`. -/
theorem HasFamilySigns.of_part (hN : IsOpen N) (hY₁ : Y₁ = Y ∩ N) (h₁ : Y₁ ⊆ Y)
    (hη : ∀ y ∈ Y₁, ∀ᶠ x in 𝓝 y, η₁ x = η x) {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ}
    {h : d + (q + q) = n} {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ} {ψ : AbsH ℝ Y₁ d →ₗ[ℝ] ℝ}
    (hφ : HasFamilySigns T η μ h φ) (H : ∀ y : Y₁, ∀ β : PairH ℝ Y {inclOf h₁ y}ᶜ d,
      ψ (absPull (inclOf h₁) d (toAbs _ d β)) = φ (toAbs _ d β)) :
    HasFamilySigns T η₁ μ h ψ := by
  intro y
  obtain ⟨D, Θ, c, hΘ, hc, hD⟩ := hφ (inclOf h₁ y)
  have hyN : y.1 ∈ N := (hY₁.subset y.2).2
  -- the smaller domain
  let O : Set X := N ∩ Subtype.val '' (D.retr ⁻¹' (Subtype.val ⁻¹' N))
  have hO : IsOpen O := hN.inter (D.isOpen_dom.isOpenMap_subtype_val _
    ((hN.preimage continuous_subtype_val).preimage D.retr.continuous))
  have hOD : O ⊆ D.dom := by
    rintro _ ⟨-, x, -, rfl⟩
    exact x.2
  have hOr (x : O) : (D.retr ⟨x, hOD x.2⟩ : X) ∈ Y₁ := by
    obtain ⟨x, hx, z, hz, rfl⟩ := x
    exact hY₁.symm.subset ⟨(D.retr z).2, hz⟩
  have hfd : fieldDeriv 𝓘(ℝ, E) η₁ y.1 = fieldDeriv 𝓘(ℝ, E) η y.1 :=
    Filter.EventuallyEq.mvfderiv_eq (by
      filter_upwards [hη y y.2] with x hx
      rw [hx])
  let r : C(O, Y₁) := ⟨fun x ↦ ⟨D.retr ⟨x, hOD x.2⟩, hOr x⟩, by fun_prop⟩
  have hr (x : O) (hx : x.1 ∈ Y₁) : r x = ⟨x, hx⟩ :=
    Subtype.ext (congrArg Subtype.val (D.retr_apply ⟨x, hOD x.2⟩ (h₁ hx)) :)
  let D₁ : NormalCoordinates 𝓘(ℝ, E) T η₁ q y :=
    { dom := O
      isOpen_dom := hO
      mem_dom := ⟨hyN, ⟨y, D.mem_dom⟩, by
        change (D.retr ⟨y, D.mem_dom⟩ : X) ∈ N
        rw [D.retr_apply ⟨y, D.mem_dom⟩ (h₁ y.2)]
        exact hyN, rfl⟩
      retr := r
      retr_apply := hr
      coord := D.coord
      continuousOn := D.continuousOn.mono hOD
      contMDiffAt := D.contMDiffAt
      coord_eq_zero := fun x hx ↦ (D.coord_eq_zero x (hOD hx)).trans
        ⟨fun h ↦ hY₁.symm.subset ⟨h, hx.1⟩, fun h ↦ h₁ h⟩
      frame := D.frame
      frame_bijOn := D.frame_bijOn
      deriv_fixed := fun v hv ↦ by
        rw [hfd]
        exact D.deriv_fixed v hv
      deriv_normal := D.deriv_normal }
  refine ⟨D₁, Θ, c, hΘ, hc, fun α ↦ ?_⟩
  -- the class `α` comes from `Y`
  have hg : MapsTo (inclOf h₁) {y}ᶜ {inclOf h₁ y}ᶜ := fun x hx h ↦
    hx (Subtype.ext (congrArg Subtype.val (show inclOf h₁ x = inclOf h₁ y from h) :))
  have hj : IsOpenEmbedding (inclOf h₁) := by
    refine ⟨Topology.IsEmbedding.inclusion h₁, ?_⟩
    have h₂ : range (inclOf h₁) = Subtype.val ⁻¹' N := by
      ext x
      refine ⟨?_, fun hx ↦ ⟨⟨x, hY₁.symm.subset ⟨x.2, hx⟩⟩, rfl⟩⟩
      rintro ⟨x, rfl⟩
      exact (hY₁.subset x.2).2
    exact h₂ ▸ hN.preimage continuous_subtype_val
  obtain ⟨β, rfl⟩ := (bijective_pairPull_of_isOpenEmbedding (k := ℝ) hj isClosed_singleton
    (singleton_subset_iff.2 ⟨y, rfl⟩) hg (fun x hx h ↦ hx (congrArg _ h)) d).2 α
  rw [toAbs_pairPull, H, ← hD β]
  let b : C(D₁.dom, D.dom) := inclOf hOD
  have hb : MapsTo b (trace D₁.dom {y.1}ᶜ) (trace D.dom {y.1}ᶜ) := fun x hx ↦ hx
  have h₃ : pairPull b hb n (D.germ h β (squareClass Θ)) =
      D₁.germ h (pairPull (inclOf h₁) hg d β) (squareClass Θ) :=
    pairPull_germClass D₁.retr_apply D₁.mem_of_coordMap D.retr_apply D.mem_of_coordMap b hb
      _ hg rfl rfl h β _
  rw [← h₃]
  exact (localValue_pairPull (f := ContinuousMap.id X) (mapsTo_id _) D.isOpen_dom D.singleton_subset
    D₁.isOpen_dom D₁.singleton_subset b (fun _ ↦ rfl) hb subset_rfl
    (fun β ↦ by rw [res_self]; exact congrArg _ (pairPull_id _ _ β)) _).symm

end Restriction

end TopComb.InvolutionInvariant

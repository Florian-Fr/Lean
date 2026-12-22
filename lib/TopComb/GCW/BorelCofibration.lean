module

public import TopComb.GCW.ObstructionDifference

/-!
# The base of a relative G-complex is a G-cofibration

T. tom Dieck, *Transformation Groups*, Exercise II.1.17.3, first assertion.
Apply equivariant homotopy extension and lifting to the identity of the
target. The lift on the base is just the endpoint of the given homotopy.
This applies in particular when the base is a skeleton of the original
complex, as used in localization.
-/

@[expose] public section

open Set Topology unitInterval

namespace TopComb.RelGCWComplex

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {A B : Set X}

/-- Homotopy extension for a relative G-complex inside an ambient G-space.
Only the restriction of the starting map to the complex and the restriction
of the given homotopy to the base matter. -/
theorem exists_equivariant_homotopy_extension (K : RelGCWComplex G B A)
    {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (f : X → Z) (φ : I × X → Z) (hc : ContinuousOn f B)
    (hf : ∀ (g : G), ∀ x ∈ B, f (g • x) = g • f x)
    (hφ : ContinuousOn φ (univ ×ˢ A))
    (hG : ∀ (g : G) t, ∀ a ∈ A, φ (t, g • a) = g • φ (t, a))
    (h0 : ∀ a ∈ A, φ (0, a) = f a) :
    ∃ Φ : I × X → Z, ContinuousOn Φ (univ ×ˢ B) ∧
      (∀ (g : G) t, ∀ x ∈ B, Φ (t, g • x) = g • Φ (t, x)) ∧
      (∀ x ∈ B, Φ (0, x) = f x) ∧ ∀ t, ∀ a ∈ A, Φ (t, a) = φ (t, a) := by
  classical
  let h : I × X → Z := fun p ↦ if p.2 ∈ A then φ p else f p.2
  have hA (t : I) (x : X) (hx : x ∈ A) : h (t, x) = φ (t, x) := ite_eq_left hx
  have hz (x : X) : h (0, x) = f x := by
    by_cases hx : x ∈ A
    · exact (hA 0 x hx).trans (h0 x hx)
    · exact ite_eq_right hx
  have hh : ContinuousOn h ({0} ×ˢ B ∪ univ ×ˢ A) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod K.isClosed)
      (isClosed_univ.prod K.isClosed_base)
    · refine (hc.comp continuous_snd.continuousOn ?_).congr ?_
      · exact fun _ hp ↦ hp.2
      rintro ⟨t, x⟩ ⟨rfl, -⟩
      exact hz x
    · exact hφ.congr fun p hp ↦ hA p.1 p.2 hp.2
  have he : ∀ (g : G) t x, (t, x) ∈ ({0} ×ˢ B ∪ univ ×ˢ A : Set (I × X)) →
      h (t, g • x) = g • h (t, x) := by
    rintro g t x (⟨ht, hx⟩ | ⟨-, hx⟩)
    · obtain rfl : t = 0 := ht
      rw [hz, hz, hf g x hx]
    · rw [hA t _ (K.smul_mem_base g hx), hA t _ hx, hG g t _ hx]
  have h1 : ContinuousOn (fun a ↦ φ (1, a)) A :=
    hφ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ha ↦ ⟨trivial, ha⟩)
  obtain ⟨Φ, _, hΦ, hΦG, hΦh, -⟩ := K.exists_extend_lift (ContinuousMap.id Z)
    (fun _ _ ↦ rfl) (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ mem_univ _) (fun n _ ↦ hasDiskLifting_fixedRestrict_id _ n)
    h hh he (fun a ↦ φ (1, a)) h1 (fun g ↦ hG g 1) (fun _ _ ↦ mem_univ _)
    (fun a ha ↦ (hA 1 a ha).symm)
  exact ⟨Φ, hΦ, hΦG, fun x hx ↦ (hΦh (0, x) (.inl ⟨rfl, hx⟩)).trans (hz x),
    fun t a ha ↦ (hΦh (t, a) (.inr ⟨trivial, ha⟩)).trans (hA t a ha)⟩

/-- **Exercise II.1.17.3, first assertion.** The inclusion of the base of
a relative G-complex is a G-cofibration. -/
theorem isGCofibration (K : RelGCWComplex G (univ : Set X) A) : IsGCofibration G A := by
  refine ⟨K.isClosed_base, fun g _ ha ↦ K.smul_mem_base g ha, ?_⟩
  intro Z _ _ _ f φ hf hφ hG h0
  obtain ⟨Φ, hΦ, hΦG, hΦ0, hΦA⟩ := K.exists_equivariant_homotopy_extension f φ
    f.continuous.continuousOn (fun g x _ ↦ hf g x) hφ hG h0
  rw [univ_prod_univ, continuousOn_univ] at hΦ
  exact ⟨⟨Φ, hΦ⟩, fun g t x ↦ hΦG g t x trivial, fun x ↦ hΦ0 x trivial, hΦA⟩

end TopComb.RelGCWComplex

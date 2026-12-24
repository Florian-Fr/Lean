module

public import TopComb.GCW.Adjunction

/-!
# The deformation of a neighbourhood of an equivariant cofibration

Let `A ⊆ X` be a `G`-cofibration. The homotopy extension property applied to
`{0} × X ∪ I × A ⊆ I × X` gives a `G`-homotopy `H` of `X` relative to `A` with `H₀ = id` and an
invariant function `φ : X → [0, 1]` with `A = {φ = 0}`, such that `H (t, x) ∈ A` for `φ x ≤ t`
whenever `φ x < 1` (`TopComb.IsGCofibration.exists_invariant_deformation`). So the point `x`
reaches `A` at the time `φ x`.
-/

public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u w

variable {G : Type w} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {A : Set X}

/-- **Neighbourhood deformations.** For a `G`-cofibration `A ⊆ X` there are a `G`-homotopy
`H : I × X → X` relative to `A`, starting at the identity, and an invariant continuous function
`φ : X → [0, 1]` with `A = {φ = 0}`, such that `H (t, x) ∈ A` if `φ x ≤ t` and `φ x < 1`. -/
theorem IsGCofibration.exists_invariant_deformation (h : IsGCofibration G A) :
    ∃ (H : C(I × X, X)) (φ : C(X, I)),
      (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ (∀ (g : G) x, φ (g • x) = φ x) ∧
      (∀ x, H (0, x) = x) ∧ (∀ t, ∀ x ∈ A, H (t, x) = x) ∧ (∀ x, φ x = 0 ↔ x ∈ A) ∧
      ∀ t x, φ x ≤ t → φ x < 1 → H (t, x) ∈ A := by
  classical
  let : MulAction G I :=
    { smul := fun _ t ↦ t, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul G I := ⟨continuous_snd⟩
  let Z : SubMulAction G (I × X) := {
    carrier := {p | p.1 = 0 ∨ p.2 ∈ A}
    smul_mem' := fun g _ hp ↦ Or.imp_right (h.2.1 g _) hp }
  let f : C(X, Z) := ⟨fun x ↦ ⟨(0, x), Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let ψ : I × X → Z := fun p ↦ if hx : p.2 ∈ A then ⟨p, Or.inr hx⟩ else f p.2
  have hψ (t : I) (a : X) (ha : a ∈ A) : (ψ (t, a)).val = (t, a) := by simp [ψ, ha]
  have hψc : ContinuousOn ψ (univ ×ˢ A) :=
    IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuousOn_id.congr fun p hp ↦ hψ p.1 p.2 hp.2)
  obtain ⟨Φ, he, h0, hA⟩ := h.2.2 Z f ψ (fun _ _ ↦ rfl) hψc (by
    intro g t a ha
    apply Subtype.ext
    change (ψ (t, g • a)).val = g • (ψ (t, a)).val
    rw [hψ _ _ (h.2.1 g a ha), hψ _ _ ha]
    rfl) (fun a ha ↦ Subtype.ext (hψ 0 a ha))
  have hfix (t : I) (a : X) (ha : a ∈ A) : (Φ (t, a)).val = (t, a) :=
    (congrArg Subtype.val (hA t a ha)).trans (hψ t a ha)
  let H : C(I × X, X) := ⟨fun p ↦ (Φ p).val.2, (continuous_subtype_val.comp Φ.continuous).snd⟩
  let v : X → I → ℝ := fun x t ↦ (t : ℝ) - ((Φ (t, x)).val.1 : ℝ)
  have hv : Continuous ↿v :=
    (continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp
      (continuous_subtype_val.comp (Φ.continuous.comp continuous_swap)).fst)
  let m : X → ℝ := fun x ↦ sSup (v x '' univ)
  have hm : Continuous m := isCompact_univ.continuous_sSup hv
  have hbdd (x : X) : BddAbove (v x '' univ) :=
    ⟨1, by
      rintro _ ⟨t, -, rfl⟩
      have h1 := t.2.2
      have h2 := (Φ (t, x)).val.1.2.1
      change (t : ℝ) - _ ≤ 1
      linarith⟩
  have hle (x : X) (t : I) : v x t ≤ m x := le_csSup (hbdd x) ⟨t, trivial, rfl⟩
  have hv0 (x : X) : v x 0 = 0 := by
    change (0 : ℝ) - ((Φ (0, x)).val.1 : ℝ) = 0
    rw [h0 x]
    exact sub_zero 0
  have hm0 (x : X) : 0 ≤ m x := (hv0 x).symm.le.trans (hle x 0)
  have hm1 (x : X) : m x ≤ 1 := csSup_le ⟨_, 0, trivial, rfl⟩ (by
    rintro _ ⟨t, -, rfl⟩
    have h1 := t.2.2
    have h2 := (Φ (t, x)).val.1.2.1
    change (t : ℝ) - _ ≤ 1
    linarith)
  have hlt (x : X) (t : I) (ht : m x < t) : H (t, x) ∈ A := by
    refine (show (Φ (t, x)).val.1 = 0 ∨ H (t, x) ∈ A from (Φ (t, x)).property).resolve_left
      fun h1 ↦ ?_
    have h2 := hle x t
    change (t : ℝ) - ((Φ (t, x)).val.1 : ℝ) ≤ m x at h2
    rw [h1] at h2
    exact absurd ht (not_lt.2 (by simpa using h2))
  have hreach (x : X) (t : I) (ht : m x ≤ t) (h1 : m x < 1) : H (t, x) ∈ A := by
    rcases ht.lt_or_eq with h2 | h2
    · exact hlt x t h2
    · have hcl : IsClosed {s : I | H (s, x) ∈ A} := h.1.preimage (by fun_prop)
      have hsub : Ioi t ⊆ {s : I | H (s, x) ∈ A} := fun s hs ↦ hlt x s (h2.trans_lt hs)
      have ht1 : t < 1 := Subtype.coe_lt_coe.1 (h2 ▸ h1)
      have : t ∈ closure (Ioi t) := by
        rw [closure_Ioi' (show (Ioi t).Nonempty from ⟨1, ht1⟩)]
        exact self_mem_Ici
      exact hcl.closure_subset_iff.2 hsub this
  refine ⟨H, ⟨fun x ↦ ⟨m x, hm0 x, hm1 x⟩, hm.subtype_mk _⟩, fun g t x ↦ ?_, fun g x ↦ ?_,
    fun x ↦ ?_, fun t x hx ↦ congrArg Prod.snd (hfix t x hx), fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩,
    fun t x ht h1 ↦ hreach x t ht h1⟩
  · exact congrArg (fun z : Z ↦ z.val.2) (he g t x)
  · refine Subtype.ext (congrArg (fun w ↦ sSup (w '' univ)) (funext fun t ↦ ?_))
    have h1 := congrArg (fun z : Z ↦ z.val.1) (he g t x)
    exact congrArg (fun r : I ↦ (t : ℝ) - (r : ℝ)) h1
  · exact congrArg (fun z : Z ↦ z.val.2) (h0 x)
  · have hx' : m x = 0 := congrArg Subtype.val hx
    have h1 := hreach x 0 hx'.le (hx'.trans_lt one_pos)
    rwa [show H (0, x) = x from congrArg (fun z : Z ↦ z.val.2) (h0 x)] at h1
  · refine Subtype.ext (le_antisymm (csSup_le ⟨_, 0, trivial, rfl⟩ ?_) (hm0 x))
    rintro _ ⟨t, -, rfl⟩
    change (t : ℝ) - ((Φ (t, x)).val.1 : ℝ) ≤ 0
    rw [hfix t x hx, sub_self]

end TopComb

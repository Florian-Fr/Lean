module

public import TopComb.LinAlg.EquivOfKerEq
public import TopComb.MonomialIdeals.Betti

/-!
# Betti numbers of submodules and quotients

Let `M` be a multigraded module over the polynomial ring `S = k[x_v]` and `N` a submodule that
contains the homogeneous parts of its elements. Then `N` and `M / N` are multigraded. If
`Tor_{i+1}(M, k)` vanishes and `Tor_i(N, k) → Tor_i(M, k)` is zero, the connecting homomorphism is
an isomorphism `Tor_{i+1}(M / N, k) ≃ Tor_i(N, k)` that preserves the degrees.

* `TopComb.MonomialIdeals.subPiece`, `TopComb.MonomialIdeals.quotPiece`: the gradings of `N` and
  `M / N`; `TopComb.MonomialIdeals.IsMultigraded.sub`, `TopComb.MonomialIdeals.IsMultigraded.quot`.
* `TopComb.MonomialIdeals.koszulConnecting`: the isomorphism on the Koszul homology.
* `TopComb.MonomialIdeals.bettiNumber_quotPiece_succ`: `β_{i+1,a}(M / N) = β_{i,a}(N)`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing

namespace TopComb.MonomialIdeals

variable {ι : Type*} {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
  [Module (MvPolynomial ι k) M] [Module k M] [IsScalarTower k (MvPolynomial ι k) M]

/-! ### The gradings -/

section Gradings

variable (𝓜 : (ι →₀ ℕ) → Submodule k M) (N : Submodule (MvPolynomial ι k) M)

/-- The grading of a submodule. -/
def subPiece (a : ι →₀ ℕ) : Submodule k N := (𝓜 a).comap (N.subtype.restrictScalars k)

/-- The grading of a quotient module. -/
def quotPiece (a : ι →₀ ℕ) : Submodule k (M ⧸ N) := (𝓜 a).map (N.mkQ.restrictScalars k)

variable {𝓜 N}

theorem mem_subPiece {a : ι →₀ ℕ} {n : N} : n ∈ subPiece 𝓜 N a ↔ n.1 ∈ 𝓜 a := Iff.rfl

theorem mem_quotPiece {a : ι →₀ ℕ} {y : M ⧸ N} :
    y ∈ quotPiece 𝓜 N a ↔ ∃ m ∈ 𝓜 a, N.mkQ m = y := Iff.rfl

variable (h : IsMultigraded 𝓜) (hN : ∀ a, ∀ m ∈ N, h.proj a m ∈ N)

include hN

/-- A submodule that contains the homogeneous parts of its elements is multigraded. -/
theorem IsMultigraded.sub : IsMultigraded (subPiece 𝓜 N) where
  iSupIndep a := by
    rw [Submodule.disjoint_def]
    intro n hn hn'
    refine Subtype.ext ((Submodule.disjoint_def.mp (h.iSupIndep a)) n.1 hn ?_)
    have h1 : (⨆ b, ⨆ _ : b ≠ a, subPiece 𝓜 N b).map (N.subtype.restrictScalars k) ≤
        ⨆ b, ⨆ _ : b ≠ a, 𝓜 b := by
      simp only [Submodule.map_iSup]
      exact iSup₂_mono fun b _ => Submodule.map_comap_le _ _
    exact h1 ⟨n, hn', rfl⟩
  iSup_eq_top := by
    refine eq_top_iff.mpr fun n _ => ?_
    obtain ⟨s, hs⟩ := h.exists_sum_proj n.1
    have h1 : n = ∑ a ∈ s, (⟨h.proj a n.1, hN a _ n.2⟩ : N) := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (hs s subset_rfl).symm)
    rw [h1]
    exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a (h.proj_mem a n.1)
  X_smul_mem v a n hn := h.X_smul_mem v a _ hn

/-- The quotient by a submodule that contains the homogeneous parts of its elements is multigraded.
-/
theorem IsMultigraded.quot : IsMultigraded (quotPiece 𝓜 N) where
  iSupIndep a := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨m, hm, rfl⟩ hy
    have h1 : ⨆ b, ⨆ _ : b ≠ a, quotPiece 𝓜 N b =
        (⨆ b, ⨆ _ : b ≠ a, 𝓜 b).map (N.mkQ.restrictScalars k) := by
      simp only [Submodule.map_iSup]
      rfl
    rw [h1] at hy
    obtain ⟨m', hm', hmm⟩ := hy
    have h2 : m' - m ∈ N := (Submodule.Quotient.eq N).mp hmm
    have h3 := hN a _ h2
    have h4 : h.proj a m' = 0 :=
      congrArg Subtype.val ((Submodule.projectionOnto_apply_eq_zero_iff (h.isCompl a)).mpr hm')
    rw [map_sub, h.proj_of_mem hm, h4, zero_sub] at h3
    exact (Submodule.Quotient.mk_eq_zero N).mpr (neg_mem_iff.mp h3)
  iSup_eq_top := by
    have h1 : ⨆ a, quotPiece 𝓜 N a = (⨆ a, 𝓜 a).map (N.mkQ.restrictScalars k) :=
      (Submodule.map_iSup _ _).symm
    rw [h1, h.iSup_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact Submodule.mkQ_surjective N
  X_smul_mem := by
    rintro v a _ ⟨m, hm, rfl⟩
    exact ⟨_, h.X_smul_mem v a m hm, rfl⟩

end Gradings

/-! ### The connecting isomorphism -/

section Connecting

variable [Fintype ι] [LinearOrder ι]

theorem koszulBoundary_map {A : Type*} [CommRing A] (x : ι → A) {M M' : Type*} [AddCommGroup M]
    [Module A M] [AddCommGroup M'] [Module A M'] (φ : M →ₗ[A] M') (f : Finset ι → M) :
    koszulBoundary x M' (fun τ => φ (f τ)) = fun τ => φ (koszulBoundary x M f τ) := by
  funext τ
  rw [koszulBoundary_apply, koszulBoundary_apply, map_sum]
  exact Finset.sum_congr rfl fun v _ => (map_smul _ _ _).symm

variable {A : Type*} [CommRing A] (x : ι → A) {M : Type*} [AddCommGroup M] [Module A M]
  (N : Submodule A M)

/-- The chains of degree `i + 1` of `M` whose boundary is in `N`. -/
def relativeCycles (i : ℕ) : Submodule A (Finset ι → M) where
  carrier := {f | f ∈ koszulChains A M (i + 1) ∧ ∀ τ, koszulBoundary x M f τ ∈ N}
  zero_mem' := ⟨Submodule.zero_mem _, fun τ => by rw [map_zero]; exact N.zero_mem⟩
  add_mem' := fun hf hg => ⟨Submodule.add_mem _ hf.1 hg.1, fun τ => by
    rw [map_add]; exact N.add_mem (hf.2 τ) (hg.2 τ)⟩
  smul_mem' := fun a f hf => ⟨Submodule.smul_mem _ a hf.1, fun τ => by
    rw [map_smul]; exact N.smul_mem a (hf.2 τ)⟩

/-- The cycle of the quotient given by a relative cycle. -/
def relativeQuotCycle (i : ℕ) : relativeCycles x N i →ₗ[A] koszulCycles x (M ⧸ N) (i + 1) where
  toFun f := ⟨fun τ => N.mkQ (f.1 τ), fun τ hτ => by dsimp only; rw [f.2.1 τ hτ, map_zero],
    (koszulBoundary_map x N.mkQ f.1).trans
      (funext fun τ => (Submodule.Quotient.mk_eq_zero N).mpr (f.2.2 τ))⟩
  map_add' f g := Subtype.ext (funext fun τ => map_add N.mkQ _ _)
  map_smul' a f := Subtype.ext (funext fun τ => map_smul N.mkQ _ _)

/-- The cycle of the submodule given by the boundary of a relative cycle. -/
def relativeSubCycle (i : ℕ) : relativeCycles x N i →ₗ[A] koszulCycles x N i where
  toFun f := ⟨fun τ => ⟨koszulBoundary x M f.1 τ, f.2.2 τ⟩, fun τ hτ =>
      Subtype.ext (koszulBoundary_mem_koszulChains x f.2.1 τ hτ), by
    refine funext fun τ => Subtype.ext ?_
    exact ((congrFun (koszulBoundary_map x N.subtype _) τ).symm).trans
      (congrFun (koszulBoundary_koszulBoundary x M f.1) τ)⟩
  map_add' f g := Subtype.ext (funext fun τ => Subtype.ext
    (congrFun (map_add (koszulBoundary x M) f.1 g.1) τ))
  map_smul' a f := Subtype.ext (funext fun τ => Subtype.ext
    (congrFun (map_smul (koszulBoundary x M) a f.1) τ))

/-- The class of a relative cycle in the Koszul homology of the quotient. -/
def relativeToQuot (i : ℕ) : relativeCycles x N i →ₗ[A] koszulHomology x (M ⧸ N) (i + 1) :=
  Submodule.mkQ _ ∘ₗ relativeQuotCycle x N i

/-- The class of the boundary of a relative cycle in the Koszul homology of the submodule. -/
def relativeToSub (i : ℕ) : relativeCycles x N i →ₗ[A] koszulHomology x N i :=
  Submodule.mkQ _ ∘ₗ relativeSubCycle x N i

theorem relativeToQuot_surjective (i : ℕ) : Function.Surjective (relativeToQuot x N i) := by
  classical
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have : ∀ τ, ∃ m : M, N.mkQ m = z.1 τ ∧ (τ.card ≠ i + 1 → m = 0) := fun τ => by
    by_cases hτ : τ.card = i + 1
    · obtain ⟨m, hm⟩ := Submodule.mkQ_surjective N (z.1 τ)
      exact ⟨m, hm, fun h => absurd hτ h⟩
    · exact ⟨0, by rw [z.2.1 τ hτ, map_zero], fun _ => rfl⟩
  choose f hf hf0 using this
  refine ⟨⟨f, hf0, fun τ => ?_⟩, congrArg (Submodule.mkQ _) (Subtype.ext (funext hf))⟩
  rw [← Submodule.Quotient.mk_eq_zero N]
  refine (congrFun (koszulBoundary_map x N.mkQ f) τ).symm.trans ?_
  simp only [hf]
  exact congrFun z.2.2 τ

variable {N} {i : ℕ}

theorem relativeToSub_surjective (h0 : ∀ f ∈ koszulCycles x M i, (∀ τ, f τ ∈ N) →
    f ∈ koszulBoundaries x M i) : Function.Surjective (relativeToSub x N i) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨g, hg, hgz⟩ := h0 (fun τ => (z.1 τ : M))
    ⟨fun τ hτ => congrArg Subtype.val (z.2.1 τ hτ), (koszulBoundary_map x N.subtype z.1).trans
      (funext fun τ => congrArg Subtype.val (congrFun z.2.2 τ))⟩ fun τ => (z.1 τ).2
  exact ⟨⟨g, hg, fun τ => by rw [hgz]; exact (z.1 τ).2⟩,
    congrArg (Submodule.mkQ _) (Subtype.ext (funext fun τ => Subtype.ext (congrFun hgz τ)))⟩

theorem ker_relativeToQuot (h1 : koszulCycles x M (i + 1) ≤ koszulBoundaries x M (i + 1)) :
    LinearMap.ker (relativeToQuot x N i) = LinearMap.ker (relativeToSub x N i) := by
  ext f
  have e1 : f ∈ LinearMap.ker (relativeToQuot x N i) ↔ (fun τ => N.mkQ (f.1 τ)) ∈
      koszulBoundaries x (M ⧸ N) (i + 1) :=
    Submodule.Quotient.mk_eq_zero (x := relativeQuotCycle x N i f) _
  have e2 : f ∈ LinearMap.ker (relativeToSub x N i) ↔
      (fun τ => (⟨koszulBoundary x M f.1 τ, f.2.2 τ⟩ : N)) ∈ koszulBoundaries x N i :=
    Submodule.Quotient.mk_eq_zero (x := relativeSubCycle x N i f) _
  rw [e1, e2]
  constructor
  · rintro ⟨g, hg, hgf⟩
    have : ∀ τ, ∃ m : M, N.mkQ m = g τ ∧ (τ.card ≠ i + 1 + 1 → m = 0) := fun τ => by
      by_cases hτ : τ.card = i + 1 + 1
      · obtain ⟨m, hm⟩ := Submodule.mkQ_surjective N (g τ)
        exact ⟨m, hm, fun h => absurd hτ h⟩
      · exact ⟨0, by rw [hg τ hτ, map_zero], fun _ => rfl⟩
    choose g' hg' hg0 using this
    have hmem : ∀ τ, f.1 τ - koszulBoundary x M g' τ ∈ N := fun τ => by
      rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_sub, sub_eq_zero]
      refine (congrFun hgf τ).symm.trans ?_
      have h2 := congrFun (koszulBoundary_map x N.mkQ g') τ
      simp only [hg'] at h2
      exact h2
    refine ⟨fun τ => ⟨_, hmem τ⟩, fun τ hτ => Subtype.ext ?_, funext fun τ => Subtype.ext ?_⟩
    · change f.1 τ - koszulBoundary x M g' τ = 0
      rw [f.2.1 τ hτ, koszulBoundary_mem_koszulChains x (i := i + 1) hg0 τ hτ, sub_zero]
    · refine (congrFun (koszulBoundary_map x N.subtype _) τ).symm.trans ?_
      change koszulBoundary x M (f.1 - koszulBoundary x M g') τ = _
      rw [map_sub, koszulBoundary_koszulBoundary, sub_zero]
  · rintro ⟨g, hg, hgf⟩
    have hgf' : koszulBoundary x M (fun τ => (g τ : M)) = koszulBoundary x M f.1 :=
      (koszulBoundary_map x N.subtype g).trans
        (funext fun τ => congrArg Subtype.val (congrFun hgf τ))
    obtain ⟨e, he, hef⟩ := h1 (x := f.1 - fun τ => (g τ : M))
      ⟨Submodule.sub_mem _ f.2.1 fun τ hτ => congrArg Subtype.val (hg τ hτ), by
        change koszulBoundary x M _ = 0
        rw [map_sub, hgf', sub_self]⟩
    refine ⟨fun τ => N.mkQ (e τ), fun τ hτ => by dsimp only; rw [he τ hτ, map_zero], ?_⟩
    rw [koszulBoundary_map, hef]
    funext τ
    rw [Pi.sub_apply, map_sub, sub_eq_self]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (g τ).2

/-- **The connecting isomorphism** `Tor_{i+1}(M / N, k) ≃ Tor_i(N, k)` on the Koszul homology, if
the Koszul homology of `M` vanishes in degree `i + 1` and that of `N` maps to zero in degree `i`. -/
def koszulConnecting (h0 : ∀ f ∈ koszulCycles x M i, (∀ τ, f τ ∈ N) → f ∈ koszulBoundaries x M i)
    (h1 : koszulCycles x M (i + 1) ≤ koszulBoundaries x M (i + 1)) :
    koszulHomology x (M ⧸ N) (i + 1) ≃ₗ[A] koszulHomology x N i :=
  equivOfKerEq (relativeToQuot x N i) (relativeToSub x N i) (relativeToQuot_surjective x N i)
    (relativeToSub_surjective x h0) (ker_relativeToQuot x h1)

theorem koszulConnecting_apply
    (h0 : ∀ f ∈ koszulCycles x M i, (∀ τ, f τ ∈ N) → f ∈ koszulBoundaries x M i)
    (h1 : koszulCycles x M (i + 1) ≤ koszulBoundaries x M (i + 1)) (f : relativeCycles x N i) :
    koszulConnecting x h0 h1 (relativeToQuot x N i f) = relativeToSub x N i f :=
  equivOfKerEq_apply _ _ _ _ _ f

end Connecting

section Betti

variable [Fintype ι] [LinearOrder ι] {𝓜 : (ι →₀ ℕ) → Submodule k M}
  {N : Submodule (MvPolynomial ι k) M} (h : IsMultigraded 𝓜) (hN : ∀ a, ∀ m ∈ N, h.proj a m ∈ N)
  {i : ℕ}

omit [IsScalarTower k (MvPolynomial ι k) M] in
theorem koszulClass_eq_mkQ [IsScalarTower k (MvPolynomial ι k) M] {i : ℕ}
    (z : koszulCycles (X : ι → MvPolynomial ι k) M i) :
    koszulClass k M i z = Submodule.Quotient.mk z := rfl

omit [Module k M] [IsScalarTower k (MvPolynomial ι k) M] in
theorem relativeToSub_eq_mk (f : relativeCycles (X : ι → MvPolynomial ι k) N i) :
    relativeToSub X N i f = Submodule.Quotient.mk (relativeSubCycle X N i f) := rfl

omit [Module k M] [IsScalarTower k (MvPolynomial ι k) M] in
theorem relativeToQuot_eq_mk (f : relativeCycles (X : ι → MvPolynomial ι k) N i) :
    relativeToQuot X N i f = Submodule.Quotient.mk (relativeQuotCycle X N i f) := rfl

include h hN in
/-- **Betti numbers of a quotient.** If `Tor_{i+1}(M, k)` vanishes and `Tor_i(N, k) → Tor_i(M, k)`
is zero, then `β_{i+1,a}(M / N) = β_{i,a}(N)` for every monomial `x^a`. -/
theorem bettiNumber_quotPiece_succ
    (h0 : ∀ f ∈ koszulCycles (X : ι → MvPolynomial ι k) M i, (∀ τ, f τ ∈ N) →
      f ∈ koszulBoundaries (X : ι → MvPolynomial ι k) M i)
    (h1 : koszulCycles (X : ι → MvPolynomial ι k) M (i + 1) ≤
      koszulBoundaries (X : ι → MvPolynomial ι k) M (i + 1)) (a : ι →₀ ℕ) :
    bettiNumber (quotPiece 𝓜 N) (i + 1) a = bettiNumber (subPiece 𝓜 N) i a := by
  let e := (koszulConnecting X h0 h1).restrictScalars k
  have hle : ∀ a, (torPiece (quotPiece 𝓜 N) (i + 1) a).map e.toLinearMap ≤
      torPiece (subPiece 𝓜 N) i a := by
    rintro a _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have : ∀ τ, ∃ m : M, N.mkQ m = z.1 τ ∧ (faceExp τ ≤ a → m ∈ 𝓜 (a - faceExp τ)) ∧
        (¬ faceExp τ ≤ a → m = 0) ∧ (τ.card ≠ i + 1 → m = 0) := fun τ => by
      by_cases hτ : faceExp τ ≤ a ∧ τ.card = i + 1
      · obtain ⟨m, hm, hmz⟩ := (hz τ).1 hτ.1
        exact ⟨m, hmz, fun _ => hm, fun h' => absurd hτ.1 h', fun h' => absurd hτ.2 h'⟩
      · refine ⟨0, ?_, fun _ => Submodule.zero_mem _, fun _ => rfl, fun _ => rfl⟩
        rw [map_zero]
        rcases not_and_or.mp hτ with hτ | hτ
        · exact ((hz τ).2 hτ).symm
        · exact (z.2.1 τ hτ).symm
    choose f hf hfa hfa' hf0 using this
    have hfd : f ∈ degreeChains 𝓜 a := fun τ => ⟨hfa τ, hfa' τ⟩
    have hfr : f ∈ relativeCycles X N i := ⟨hf0, fun τ => by
      rw [← Submodule.Quotient.mk_eq_zero N]
      refine (congrFun (koszulBoundary_map X N.mkQ f) τ).symm.trans ?_
      simp only [hf]
      exact congrFun z.2.2 τ⟩
    have hz' : z = relativeQuotCycle X N i ⟨f, hfr⟩ :=
      Subtype.ext (funext fun τ => (hf τ).symm)
    have hbd : koszulBoundary (X : ι → MvPolynomial ι k) M f ∈ degreeChains 𝓜 a := by
      rw [← chainProj_of_mem h hfd, koszulBoundary_chainProj]
      exact chainProj_mem h a _
    refine ⟨relativeSubCycle X N i ⟨f, hfr⟩, fun τ =>
      ⟨fun hτ => (hbd τ).1 hτ, fun hτ => Subtype.ext ((hbd τ).2 hτ)⟩, ?_⟩
    have h2 := koszulConnecting_apply X h0 h1 ⟨f, hfr⟩
    rw [relativeToQuot_eq_mk, relativeToSub_eq_mk, ← hz'] at h2
    rw [koszulClass_eq_mkQ, koszulClass_eq_mkQ, ← h2]
    rfl
  have key := eq_of_le_of_iSupIndep
    (H := fun a => (torPiece (quotPiece 𝓜 N) (i + 1) a).map e.toLinearMap) (by
      rw [← Submodule.map_iSup, iSup_torPiece_eq_top (IsMultigraded.quot h hN), Submodule.map_top,
        LinearEquiv.range]) (iSupIndep_torPiece (IsMultigraded.sub h hN) i) hle a
  rw [bettiNumber, bettiNumber, ← key]
  exact (LinearEquiv.finrank_map_eq e _).symm

end Betti

end TopComb.MonomialIdeals

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import TopComb.MonomialIdeals.KoszulTor

/-!
# Multigraded Betti numbers

Let `S = k[x_v]` be the polynomial ring over a field `k` in the finitely many variables `x_v`,
`v : ι`, and let `M` be a module over `S` with a grading by the monomials: subspaces `𝓜 a`,
`a : ι →₀ ℕ`, such that `M` is the direct sum of the `𝓜 a` and `x_v 𝓜 a ⊆ 𝓜 (a + e_v)`. Then
`Tor_i^S(M, k)` is graded in the same way. The multigraded Betti number `β_{i,a}(M)` is the
dimension of the part of `Tor_i^S(M, k)` of degree `a`; this is the number of generators of degree
`a` in step `i` of a minimal free resolution of `M`. Here `Tor` is written as the homology of the
Koszul complex of `M` for the variables (`TopComb.MonomialIdeals.torEquivKoszulHomologyX`), on which
the grading is explicit.

* `TopComb.MonomialIdeals.IsMultigraded 𝓜`: the family `𝓜` is a grading of `M`.
* `TopComb.MonomialIdeals.torPiece 𝓜 i a`: the part of degree `a` of the Koszul homology.
* `TopComb.MonomialIdeals.isInternal_torPiece`: the Koszul homology is the direct sum of its parts.
* `TopComb.MonomialIdeals.bettiNumber 𝓜 i a`: the multigraded Betti number;
  `TopComb.MonomialIdeals.gradedBettiNumber 𝓜 i j`: the sum over the monomials of degree `j`.
* `TopComb.MonomialIdeals.finrank_koszulHomology_eq_sum`,
  `TopComb.MonomialIdeals.finrank_torResidue`: the dimension of `Tor_i` is the sum of the
  multigraded Betti numbers.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing

universe u w

namespace TopComb.MonomialIdeals

variable {ι : Type*} {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
  [Module (MvPolynomial ι k) M] [Module k M]

/-! ### Independent families of subspaces -/

section Independent

variable {α V : Type*} [AddCommGroup V] [Module k V]

/-- A family of subspaces whose sum is the space is contained in only one independent family. -/
theorem eq_of_le_of_iSupIndep {H H' : α → Submodule k V} (hH : ⨆ a, H a = ⊤) (hH' : iSupIndep H')
    (hle : ∀ a, H a ≤ H' a) (a : α) : H a = H' a := by
  refine le_antisymm (hle a) ?_
  have h1 : H a ⊔ ⨆ b, ⨆ _ : b ≠ a, H b = ⊤ := by
    rw [eq_top_iff, ← hH]
    refine iSup_le fun b => ?_
    by_cases hb : b = a
    · exact hb ▸ le_sup_left
    · exact (le_iSup₂ (f := fun b (_ : b ≠ a) => H b) b hb).trans le_sup_right
  have h2 : (⨆ b, ⨆ _ : b ≠ a, H b) ⊓ H' a = ⊥ :=
    disjoint_iff.mp ((hH' a).mono_right (iSup₂_mono fun b _ => hle b)).symm
  calc H' a = (H a ⊔ ⨆ b, ⨆ _ : b ≠ a, H b) ⊓ H' a := by rw [h1, top_inf_eq]
    _ = H a ⊔ (⨆ b, ⨆ _ : b ≠ a, H b) ⊓ H' a := sup_inf_assoc_of_le _ (hle a)
    _ ≤ H a := by rw [h2, sup_bot_eq]

/-- The dimension of the sum of an independent family of subspaces. -/
theorem finrank_eq_sum_of_iSupIndep [Module.Finite k V] {H : α → Submodule k V}
    (h : iSupIndep H) (hH : ⨆ a, H a = ⊤) {s : Finset α}
    (hs : ∀ a ∉ s, Module.finrank k (H a) = 0) :
    Module.finrank k V = ∑ a ∈ s, Module.finrank k (H a) := by
  classical
  have key : ∀ t : Finset α, Module.finrank k (⨆ a ∈ t, H a : Submodule k V) =
      ∑ a ∈ t, Module.finrank k (H a) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih,
        ← Submodule.finrank_sup_add_finrank_inf_eq,
        disjoint_iff.mp ((h a).mono_right (iSup₂_le fun b hb => ?_)), finrank_bot, add_zero]
      exact le_iSup₂ (f := fun b (_ : b ≠ a) => H b) b fun h0 => ha (h0 ▸ hb)
  have h1 : ⨆ a, H a = ⨆ a ∈ s, H a := by
    refine le_antisymm (iSup_le fun a => ?_) (iSup₂_le fun a _ => le_iSup H a)
    by_cases ha : a ∈ s
    · exact le_iSup₂ (f := fun a (_ : a ∈ s) => H a) a ha
    · rw [Submodule.finrank_eq_zero.mp (hs a ha)]
      exact bot_le
  rw [← key, ← h1, hH, finrank_top]

end Independent

/-! ### Multigraded modules -/

/-- The subspaces `𝓜 a`, for the exponents `a` of the monomials, form a grading of the module `M`
over the polynomial ring: `M` is their direct sum, and `x_v 𝓜 a ⊆ 𝓜 (a + e_v)`. -/
structure IsMultigraded (𝓜 : (ι →₀ ℕ) → Submodule k M) : Prop where
  iSupIndep : iSupIndep 𝓜
  iSup_eq_top : ⨆ a, 𝓜 a = ⊤
  X_smul_mem : ∀ v a, ∀ m ∈ 𝓜 a, (X v : MvPolynomial ι k) • m ∈ 𝓜 (a + Finsupp.single v 1)

namespace IsMultigraded

variable {𝓜 : (ι →₀ ℕ) → Submodule k M} (h : IsMultigraded 𝓜)

include h

theorem isInternal [DecidableEq (ι →₀ ℕ)] : DirectSum.IsInternal 𝓜 :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝓜).mpr ⟨h.iSupIndep, h.iSup_eq_top⟩

theorem isCompl (a : ι →₀ ℕ) : IsCompl (𝓜 a) (⨆ b, ⨆ _ : b ≠ a, 𝓜 b) := by
  refine ⟨h.iSupIndep a, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rw [← h.iSup_eq_top]
  refine iSup_le fun b => ?_
  by_cases hb : b = a
  · exact hb ▸ le_sup_left
  · exact (le_iSup₂ (f := fun b (_ : b ≠ a) => 𝓜 b) b hb).trans le_sup_right

/-- The projection of a multigraded module to its part of degree `a`. -/
def proj (a : ι →₀ ℕ) : M →ₗ[k] M :=
  (𝓜 a).subtype ∘ₗ Submodule.projectionOnto _ _ (h.isCompl a)

theorem proj_mem (a : ι →₀ ℕ) (m : M) : h.proj a m ∈ 𝓜 a := Submodule.coe_mem _

theorem proj_of_mem {a : ι →₀ ℕ} {m : M} (hm : m ∈ 𝓜 a) : h.proj a m = m :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left (h.isCompl a) ⟨m, hm⟩)

theorem proj_of_mem_ne {a b : ι →₀ ℕ} {m : M} (hm : m ∈ 𝓜 a) (hab : a ≠ b) : h.proj b m = 0 :=
  congrArg Subtype.val ((Submodule.projectionOnto_apply_eq_zero_iff (h.isCompl b)).mpr
    ((le_iSup₂ (f := fun a (_ : a ≠ b) => 𝓜 a) a hab) hm))

/-- An element is the sum of its homogeneous parts. -/
theorem exists_sum_proj (m : M) :
    ∃ s : Finset (ι →₀ ℕ), ∀ t, s ⊆ t → ∑ a ∈ t, h.proj a m = m := by
  classical
  have hm : m ∈ ⨆ a, 𝓜 a := h.iSup_eq_top ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem a m hm =>
    refine ⟨{a}, fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem a (ht (mem_singleton_self a))
      fun b _ hb => h.proj_of_mem_ne hm (Ne.symm hb), h.proj_of_mem hm]
  | zero => exact ⟨∅, fun t _ => by simp⟩
  | add m n _ _ hm hn =>
    obtain ⟨s, hs⟩ := hm
    obtain ⟨s', hs'⟩ := hn
    refine ⟨s ∪ s', fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs t (subset_union_left.trans ht), hs' t (subset_union_right.trans ht)]

theorem proj_eq_zero_of_forall {m : M} (hm : ∀ a, h.proj a m = 0) : m = 0 := by
  obtain ⟨s, hs⟩ := h.exists_sum_proj m
  rw [← hs s subset_rfl]
  exact Finset.sum_eq_zero fun a _ => hm a

theorem proj_X_smul (v : ι) (b : ι →₀ ℕ) (m : M) :
    h.proj b ((X v : MvPolynomial ι k) • m) =
      if b v ≠ 0 then (X v : MvPolynomial ι k) • h.proj (b - Finsupp.single v 1) m else 0 := by
  classical
  have hm : m ∈ ⨆ a, 𝓜 a := h.iSup_eq_top ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem a m hm =>
    have h1 := h.X_smul_mem v a m hm
    by_cases hb : b = a + Finsupp.single v 1
    · subst hb
      rw [h.proj_of_mem h1, ite_eq_left (by simp), add_tsub_cancel_right, h.proj_of_mem hm]
    · rw [h.proj_of_mem_ne h1 (Ne.symm hb)]
      split_ifs with hv
      · rw [h.proj_of_mem_ne hm, smul_zero]
        rintro rfl
        exact hb (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hv))).symm
      · rfl
  | zero => simp
  | add m n _ _ hm hn =>
    rw [smul_add, map_add, hm, hn, map_add, smul_add]
    split_ifs <;> simp

end IsMultigraded

/-! ### The grading of the Koszul homology -/

section Koszul

variable [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M]
  (𝓜 : (ι →₀ ℕ) → Submodule k M)

omit [Fintype ι] [IsScalarTower k (MvPolynomial ι k) M] in
/-- The Koszul chains of degree `a`: the value at `τ` has the degree `a - 1_τ`. -/
def degreeChains (a : ι →₀ ℕ) : Submodule k (Finset ι → M) where
  carrier := {f | ∀ τ, (faceExp τ ≤ a → f τ ∈ 𝓜 (a - faceExp τ)) ∧ (¬ faceExp τ ≤ a → f τ = 0)}
  zero_mem' := fun _ => ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' := fun hf hg τ => ⟨fun h => Submodule.add_mem _ ((hf τ).1 h) ((hg τ).1 h), fun h => by
    rw [Pi.add_apply, (hf τ).2 h, (hg τ).2 h, add_zero]⟩
  smul_mem' := fun c f hf τ => ⟨fun h => Submodule.smul_mem _ c ((hf τ).1 h), fun h => by
    rw [Pi.smul_apply, (hf τ).2 h, smul_zero]⟩

variable (k M) in
/-- The class of a cycle in the Koszul homology for the variables, as a linear map over `k`. -/
def koszulClass (i : ℕ) : koszulCycles (X : ι → MvPolynomial ι k) M i →ₗ[k]
    koszulHomology (X : ι → MvPolynomial ι k) M i :=
  (Submodule.mkQ _).restrictScalars k

theorem koszulClass_surjective (i : ℕ) : Function.Surjective (koszulClass k M (ι := ι) i) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨z, rfl⟩

theorem koszulClass_eq_zero_iff {i : ℕ} {z : koszulCycles (X : ι → MvPolynomial ι k) M i} :
    koszulClass k M i z = 0 ↔ z.1 ∈ koszulBoundaries (X : ι → MvPolynomial ι k) M i :=
  Submodule.Quotient.mk_eq_zero _

/-- The part of degree `a` of the Koszul homology, that is, of `Tor_i(M, k)`: the classes of the
cycles of degree `a`. -/
def torPiece (i : ℕ) (a : ι →₀ ℕ) :
    Submodule k (koszulHomology (X : ι → MvPolynomial ι k) M i) where
  carrier := {y | ∃ z : koszulCycles (X : ι → MvPolynomial ι k) M i,
    z.1 ∈ degreeChains 𝓜 a ∧ koszulClass k M i z = y}
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', Submodule.add_mem _ hz hz', map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    exact ⟨c • z, Submodule.smul_mem _ c hz, map_smul _ _ _⟩

variable {𝓜}

theorem mem_torPiece {i : ℕ} {a : ι →₀ ℕ} {y : koszulHomology (X : ι → MvPolynomial ι k) M i} :
    y ∈ torPiece 𝓜 i a ↔ ∃ z : koszulCycles (X : ι → MvPolynomial ι k) M i,
      z.1 ∈ degreeChains 𝓜 a ∧ koszulClass k M i z = y := Iff.rfl

variable (h : IsMultigraded 𝓜)

/-- The projection of the Koszul chains to the chains of degree `a`. -/
def chainProj (a : ι →₀ ℕ) : (Finset ι → M) →ₗ[k] (Finset ι → M) :=
  LinearMap.pi fun τ =>
    if faceExp τ ≤ a then h.proj (a - faceExp τ) ∘ₗ LinearMap.proj τ else 0

omit [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M] in
theorem chainProj_apply (a : ι →₀ ℕ) (f : Finset ι → M) (τ : Finset ι) :
    chainProj h a f τ = if faceExp τ ≤ a then h.proj (a - faceExp τ) (f τ) else 0 := by
  rw [chainProj, LinearMap.pi_apply]
  split_ifs <;> rfl

omit [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M] in
theorem chainProj_mem (a : ι →₀ ℕ) (f : Finset ι → M) : chainProj h a f ∈ degreeChains 𝓜 a := by
  intro τ
  rw [chainProj_apply]
  exact ⟨fun hτ => by rw [ite_eq_left hτ]; exact h.proj_mem _ _, fun hτ => ite_eq_right hτ⟩

omit [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M] in
theorem chainProj_of_mem {a : ι →₀ ℕ} {f : Finset ι → M} (hf : f ∈ degreeChains 𝓜 a) :
    chainProj h a f = f := by
  funext τ
  rw [chainProj_apply]
  split_ifs with hτ
  · exact h.proj_of_mem ((hf τ).1 hτ)
  · exact ((hf τ).2 hτ).symm

omit [Fintype ι] [LinearOrder ι] [IsScalarTower k (MvPolynomial ι k) M] in
theorem chainProj_of_mem_ne {a b : ι →₀ ℕ} (hab : a ≠ b) {f : Finset ι → M}
    (hf : f ∈ degreeChains 𝓜 a) : chainProj h b f = 0 := by
  funext τ
  rw [chainProj_apply]
  split_ifs with hτ
  · by_cases ha : faceExp τ ≤ a
    · refine h.proj_of_mem_ne ((hf τ).1 ha) fun h0 => hab ?_
      rw [← tsub_add_cancel_of_le ha, h0, tsub_add_cancel_of_le hτ]
    · rw [(hf τ).2 ha, map_zero]
      rfl
  · rfl

omit [IsScalarTower k (MvPolynomial ι k) M] in
/-- A chain is the sum of its homogeneous parts. -/
theorem exists_sum_chainProj (f : Finset ι → M) :
    ∃ s : Finset (ι →₀ ℕ), ∑ a ∈ s, chainProj h a f = f := by
  classical
  choose s hs using fun τ => h.exists_sum_proj (f τ)
  refine ⟨univ.biUnion fun τ => (s τ).image (· + faceExp τ), funext fun τ => ?_⟩
  rw [Finset.sum_apply]
  simp only [chainProj_apply]
  rw [← Finset.sum_filter]
  refine Eq.trans ?_ (hs τ (((univ.biUnion fun τ => (s τ).image (· + faceExp τ)).filter
    (faceExp τ ≤ ·)).image (· - faceExp τ)) fun a ha => ?_)
  · refine (Finset.sum_image (f := fun a => h.proj a (f τ)) fun a ha b hb hab => ?_).symm
    rw [← tsub_add_cancel_of_le (mem_filter.mp ha).2, ← tsub_add_cancel_of_le (mem_filter.mp hb).2]
    exact congrArg (· + faceExp τ) hab
  · exact mem_image.mpr ⟨a + faceExp τ, mem_filter.mpr ⟨mem_biUnion.mpr ⟨τ, mem_univ _,
      mem_image_of_mem _ ha⟩, le_add_self⟩, add_tsub_cancel_right _ _⟩

omit [Fintype ι] in
theorem faceExp_insert {τ : Finset ι} {v : ι} (hv : v ∉ τ) :
    faceExp (insert v τ) = faceExp τ + Finsupp.single v 1 := by
  rw [← faceExp_erase_add (mem_insert_self v τ), erase_insert hv]

omit [Fintype ι] in
theorem faceExp_insert_le_iff {τ : Finset ι} {v : ι} (hv : v ∉ τ) {a : ι →₀ ℕ} :
    faceExp (insert v τ) ≤ a ↔ faceExp τ ≤ a ∧ (a - faceExp τ) v ≠ 0 := by
  have hv' : faceExp τ v = 0 := by rw [faceExp_apply, ite_eq_right hv]
  rw [Finsupp.tsub_apply, hv', faceExp_insert hv]
  constructor
  · intro h
    refine ⟨le_self_add.trans h, ?_⟩
    have := h v
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  · rintro ⟨h1, h2⟩ w
    rw [Finsupp.add_apply]
    by_cases hw : w = v
    · subst hw
      rw [Finsupp.single_eq_same, hv']
      omega
    · rw [Finsupp.single_eq_of_ne hw, add_zero]
      exact h1 w

/-- The projections commute with the differential. -/
theorem koszulBoundary_chainProj (a : ι →₀ ℕ) (f : Finset ι → M) :
    koszulBoundary (X : ι → MvPolynomial ι k) M (chainProj h a f) =
      chainProj h a (koszulBoundary (X : ι → MvPolynomial ι k) M f) := by
  have hC : ∀ τ v (m : M), (sgn (MvPolynomial ι k) τ v * (X v : MvPolynomial ι k)) • m =
      sgn k τ v • (X v : MvPolynomial ι k) • m := fun τ v m => by
    rw [show sgn (MvPolynomial ι k) τ v = C (sgn k τ v) by
      rw [sgn, sgn, map_pow, map_neg, map_one], mul_smul, ← algebraMap_eq, algebraMap_smul]
  funext τ
  rw [koszulBoundary_apply, chainProj_apply, koszulBoundary_apply]
  simp only [hC, chainProj_apply]
  split_ifs with hτ
  · rw [map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv := mem_compl.mp hv
    rw [map_smul, h.proj_X_smul]
    simp only [faceExp_insert_le_iff hv, hτ, true_and]
    split_ifs
    · rw [faceExp_insert hv, tsub_add_eq_tsub_tsub]
    · rw [smul_zero]
  · refine Finset.sum_eq_zero fun v hv => ?_
    rw [ite_eq_right fun h' => hτ ((faceExp_insert_le_iff (mem_compl.mp hv)).mp h').1, smul_zero,
      smul_zero]

theorem chainProj_mem_koszulCycles (a : ι →₀ ℕ) {i : ℕ} {f : Finset ι → M}
    (hf : f ∈ koszulCycles (X : ι → MvPolynomial ι k) M i) :
    chainProj h a f ∈ koszulCycles (X : ι → MvPolynomial ι k) M i :=
  ⟨fun τ hτ => by rw [chainProj_apply, hf.1 τ hτ, map_zero, ite_self],
    (koszulBoundary_chainProj h a f).trans (by
      rw [show koszulBoundary (X : ι → MvPolynomial ι k) M f = 0 from hf.2, map_zero])⟩

theorem chainProj_mem_koszulBoundaries (a : ι →₀ ℕ) {i : ℕ} {f : Finset ι → M}
    (hf : f ∈ koszulBoundaries (X : ι → MvPolynomial ι k) M i) :
    chainProj h a f ∈ koszulBoundaries (X : ι → MvPolynomial ι k) M i := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨chainProj h a g, fun τ hτ => by rw [chainProj_apply, hg τ hτ, map_zero, ite_self],
    koszulBoundary_chainProj h a g⟩

include h

theorem iSup_torPiece_eq_top (i : ℕ) : ⨆ a, torPiece (ι := ι) 𝓜 i a = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨z, rfl⟩ := koszulClass_surjective i y
  obtain ⟨s, hs⟩ := exists_sum_chainProj h z.1
  have hz : z = ∑ a ∈ s, (⟨chainProj h a z.1, chainProj_mem_koszulCycles h a z.2⟩ :
      koszulCycles (X : ι → MvPolynomial ι k) M i) := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hs.symm)
  rw [hz, map_sum]
  exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a ⟨_, chainProj_mem h a z.1, rfl⟩

theorem iSupIndep_torPiece (i : ℕ) : iSupIndep (torPiece (ι := ι) 𝓜 i) := by
  intro a
  rw [Submodule.disjoint_def]
  rintro _ ⟨z, hz, rfl⟩ hy
  have key : ∀ y ∈ ⨆ b, ⨆ _ : b ≠ a, torPiece (ι := ι) 𝓜 i b,
      ∃ z : koszulCycles (X : ι → MvPolynomial ι k) M i,
        chainProj h a z.1 = 0 ∧ koszulClass k M i z = y := by
    intro y hy
    rw [iSup_subtype'] at hy
    induction hy using Submodule.iSup_induction' with
    | mem b y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, chainProj_of_mem_ne h b.2 hz, rfl⟩
    | zero => exact ⟨0, map_zero _, map_zero _⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', rfl⟩ := hy'
      exact ⟨z + z', by
        rw [Submodule.coe_add, map_add, hz, hz', add_zero], map_add _ _ _⟩
  obtain ⟨z', hz', hzz⟩ := key _ hy
  have h1 : koszulClass k M i (z - z') = 0 := by rw [map_sub, hzz, sub_self]
  have h2 := chainProj_mem_koszulBoundaries h a (koszulClass_eq_zero_iff.mp h1)
  rw [Submodule.coe_sub, map_sub, hz', sub_zero, chainProj_of_mem h hz] at h2
  exact koszulClass_eq_zero_iff.mpr h2

/-- **The grading of `Tor`.** The Koszul homology of a multigraded module for the variables is the
direct sum of its parts of the degrees `a`. -/
theorem isInternal_torPiece [DecidableEq (ι →₀ ℕ)] (i : ℕ) :
    DirectSum.IsInternal (torPiece (ι := ι) 𝓜 i) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_torPiece h i, iSup_torPiece_eq_top h i⟩

omit h
variable (𝓜)

/-- **The multigraded Betti number** `β_{i,a}(M)`: the dimension of the part of degree `a` of
`Tor_i^S(M, k)`. -/
def bettiNumber (i : ℕ) (a : ι →₀ ℕ) : ℕ := Module.finrank k (torPiece 𝓜 i a)

/-- **The graded Betti number** `β_{i,j}(M)`: the sum of the multigraded Betti numbers of the
monomials of degree `j`. -/
def gradedBettiNumber (i j : ℕ) : ℕ := ∑ᶠ (a : ι →₀ ℕ) (_ : a.degree = j), bettiNumber 𝓜 i a

variable {𝓜}

/-- If `Tor_i(M, k)` has finite dimension, it is the sum of the multigraded Betti numbers, and only
finitely many of them are not zero. -/
theorem finrank_koszulHomology_eq_sum (h : IsMultigraded 𝓜) (i : ℕ)
    [Module.Finite k (koszulHomology (X : ι → MvPolynomial ι k) M i)] :
    (Function.support (bettiNumber 𝓜 i)).Finite ∧
      Module.finrank k (koszulHomology (X : ι → MvPolynomial ι k) M i) =
        ∑ᶠ a, bettiNumber 𝓜 i a := by
  classical
  have h1 := iSupIndep_torPiece h i
  have hfin : (Function.support (bettiNumber 𝓜 i)).Finite := by
    refine (WellFoundedGT.finite_ne_bot_of_iSupIndep h1).subset fun a ha h0 => ha ?_
    rw [bettiNumber, h0, finrank_bot]
  refine ⟨hfin, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  refine (finrank_eq_sum_of_iSupIndep h1 (iSup_torPiece_eq_top h i) fun a ha => ?_).trans rfl
  rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at ha

end Koszul

section Tor

variable {ι : Type w} (k : Type u) [Fintype ι] [LinearOrder ι] [Field k] (M : Type max u w)
  [AddCommGroup M] [Module (MvPolynomial ι k) M]

omit [Fintype ι] [LinearOrder ι] in
/-- `Tor_i^S(M, k)` for a module `M` over the polynomial ring `S = k[x_v]`, where `k` is the
quotient of `S` by the ideal of the variables: Mathlib's functor `CategoryTheory.Tor`. -/
abbrev torResidue (i : ℕ) : ModuleCat.{max u w} (MvPolynomial ι k) :=
  ((CategoryTheory.Tor (ModuleCat.{max u w} (MvPolynomial ι k)) i).obj (ModuleCat.of _ M)).obj
    (ModuleCat.of _ (MvPolynomial ι k ⧸ Ideal.span (Set.range (X : ι → MvPolynomial ι k))))

/-- The dimension of `Tor_i^S(M, k)` over `k` is the dimension of the Koszul homology. -/
theorem finrank_torResidue [Module k M] [IsScalarTower k (MvPolynomial ι k) M] (i : ℕ) :
    letI := Module.compHom (torResidue.{u} (ι := ι) k M i) (C : k →+* MvPolynomial ι k)
    Module.finrank k (torResidue.{u} (ι := ι) k M i) =
      Module.finrank k (koszulHomology (X : ι → MvPolynomial ι k) M i) := by
  let := Module.compHom (torResidue.{u} (ι := ι) k M i) (C : k →+* MvPolynomial ι k)
  let e : torResidue.{u} (ι := ι) k M i ≃ₗ[MvPolynomial ι k]
    koszulHomology (X : ι → MvPolynomial ι k) M i := torEquivKoszulHomologyX.{u} k M i
  let e' : torResidue.{u} (ι := ι) k M i →ₗ[k] koszulHomology (X : ι → MvPolynomial ι k) M i :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun c y => by
        change e ((C c : MvPolynomial ι k) • y) = c • e y
        rw [map_smul, ← algebraMap_eq, algebraMap_smul] }
  exact (LinearEquiv.ofBijective e' e.bijective).finrank_eq

end Tor

end TopComb.MonomialIdeals

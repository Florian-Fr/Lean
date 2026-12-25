module

public import TopComb.Cech.BorelFormulaElementary.GroupMaps
public import TopComb.Cech.Spheres

@[expose] public section

/-!
# Mod `p` disks with an action of a group of prime order: ranks relative to the fixed set

Let `C` be a group of prime order `p`, `X` a paracompact Hausdorff finitistic `C`-space, `A ⊆ X`
closed and invariant, `F` the fixed set, and let `(X, A)` be a mod `p` Čech cohomology `n`-disk and
`(F, A ∩ F)` an `r`-disk. Then `(X, A)` is totally nonhomologous to zero
(`CechBorel.totallyNonhomologous_of_disk`), `Ȟ^*_C(X, A) → Ȟ^*_C(F, A ∩ F)` is injective, and
`Ȟⁱ(X/C, (A ∪ F)/C; ℤ_p) ≅ Ȟⁱ_C(X, A ∪ F; ℤ_p)` has rank `1` for `r < i ≤ n` and rank `0` otherwise
(`CechBorel.rankENat_orbit_disk`). The fixed set is given by a closed embedding `j : U → X` with
image `F`.
-/

noncomputable section

open CategoryTheory Function TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

/-- **In degree zero the restriction to a smaller relative subspace is injective**:
`Ȟ⁰_G(X, B) → Ȟ⁰_G(X, A)` for `A ⊆ B`. -/
theorem injective_restrict_degree_zero {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
    [MulAction G X] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
    (ρ : Representation R G M) {S A B : Set X} (h : A ⊆ B) :
    Injective (cohomologyInRestrict ρ 0 (subset_refl S) h).hom := by
  have key : ∀ (𝒰 : GCovering G X) (y : nerveCohomology 𝒰 S B ρ 0),
      (restrictCohomology ρ (borelNerve_mono 𝒰 (subset_refl S)) (borelNerve_mono 𝒰 h) 0).hom y = 0 →
        y = 0 := fun 𝒰 y hy => by
    obtain ⟨c, rfl⟩ := exists_cocycleClass y
    have e := (tupleCohomologyMap_cocycleClass (MonoidHom.id G) id (fun _ _ => rfl)
      (Carries.id_of_le (borelNerve_mono 𝒰 (subset_refl S)))
      (Carries.id_of_le (borelNerve_mono 𝒰 h))
      LinearMap.id (fun _ _ => rfl) 0 c).symm.trans hy
    have e' := cocycleClass_zero_injective (e.trans (map_zero (cocycleClass _ _ ρ 0)).symm)
    have hc : c = 0 := Subtype.ext (Subtype.ext (funext fun w =>
      congrFun (congrArg (fun c => c.1.1) e') w))
    rw [hc, map_zero]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
  have hx' := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_restrict (ρ := ρ) (n := 0) (subset_refl S) h 𝒰)) y).symm.trans hx
  obtain ⟨𝒱, h𝒱, hy⟩ := exists_refines_nerveMap_eq_zero _ hx'
  have hq := isBorelProjection_projection h𝒱
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (nerveMap_restrict hq (subset_refl S)
    (subset_refl B) (subset_refl S) (subset_refl A) (CoeffHom.id ρ) (subset_refl S) h
    (subset_refl S) h 0)) y
  have hz := key 𝒱 _ (e.symm.trans hy)
  refine (toCohomologyIn_nerveMap h𝒱 hq 0 y).symm.trans ?_
  exact (congrArg _ hz).trans (map_zero (toCohomologyIn S B ρ 0 𝒱).hom)

/-- The ranks in a short exact sequence `0 → V₁ → V₂ → V₃ → 0`. -/
theorem finrank_of_shortExact {k V₁ V₂ V₃ : Type*} [Field k] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₂]
    {f : V₁ →ₗ[k] V₂} {g : V₂ →ₗ[k] V₃} (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    FiniteDimensional k V₃ ∧ finrank k V₂ = finrank k V₁ + finrank k V₃ := by
  have : FiniteDimensional k V₃ := Module.Finite.of_surjective g hg
  have h₁ := g.finrank_range_add_finrank_ker
  rw [h.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf, LinearMap.range_eq_top.2 hg,
    finrank_top] at h₁
  exact ⟨this, by omega⟩

section Disk

variable {p : ℕ} [Fact p.Prime] {C : Type} [Group C] (hC : Nat.card C = p) {X U : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction C X] [ContinuousConstSMul C X]
  [TopologicalSpace U] [MulAction C U] {A : Set X} {n r : ℕ}

theorem finiteDimensional_of_disk {Y : Type u} [TopologicalSpace Y] {B : Set Y} {m : ℕ}
    (h : IsModCohomologyDisk p Y B m) (i : ℕ) :
    FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} Y B (Fp.{u} p) i) :=
  finiteDimensional_of_rankENat_lt_top ((h i).trans_lt (ENat.natCast_lt_top _))

theorem fibreRank_of_disk {Y : Type u} [TopologicalSpace Y] {B : Set Y} {m : ℕ}
    (h : IsModCohomologyDisk p Y B m) (i : ℕ) : fibreRank p B i = if i = m then 1 else 0 := by
  have := finiteDimensional_of_disk h i
  have h' := h i
  rw [rankENat_eq_finrank, Nat.cast_inj] at h'
  exact h'

omit [T2Space X] [ParacompactSpace X] [ContinuousConstSMul C X] [MulAction C X] in
theorem tsum_rankENat_of_disk {B : Set X} {m : ℕ} (h : IsModCohomologyDisk p X B m) :
    ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X B (Fp.{u} p) i) = 1 := by
  rw [tsum_congr h, tsum_eq_single m fun i hi => by rw [ite_eq_right hi, Nat.cast_zero],
    ite_eq_left rfl, Nat.cast_one]

include hC in
/-- **A disk whose fixed set is a disk is totally nonhomologous to zero**, by Theorem VII.1.6
(Bredon, *Introduction to Compact Transformation Groups*, p. 374): both total ranks are `1`. -/
theorem totallyNonhomologous_of_disk (hX : Finitistic X) (hA : IsClosed A)
    (hA' : ∀ g : C, g • A ⊆ A) (hD : IsModCohomologyDisk p X A n)
    (hF : IsModCohomologyDisk p (MulAction.fixedPoints C X) (Subtype.val ⁻¹' A) r) :
    TotallyNonhomologous (G := C) p A :=
  (tsum_rankENat_fixed_eq_iff p hC A hA hA' hX
    ((tsum_rankENat_of_disk hD).trans_lt (ENat.natCast_lt_top 1))).1
      ((tsum_rankENat_of_disk hD).trans (tsum_rankENat_of_disk hF).symm)

include hC in
/-- **The ranks of a disk** which is totally nonhomologous to zero: `rk Ȟⁱ_C(X, A) = 1` for `i ≥ n`
and `0` for `i < n`. -/
theorem finrank_HG_disk {Y : Type u} [TopologicalSpace Y] [T2Space Y] [MulAction C Y]
    [ContinuousConstSMul C Y] {B : Set Y} (hB : ∀ g : C, g • B ⊆ B) {m : ℕ}
    (hD : IsModCohomologyDisk p Y B m) (hT : TotallyNonhomologous (G := C) p B) (i : ℕ) :
    FiniteDimensional (ZMod p) (HG p C B i) ∧
      finrank (ZMod p) (HG p C B i) = if m ≤ i then 1 else 0 := by
  have := finiteDimensional_of_disk hD
  refine ⟨(finrank_HG_le p hC B hB i).1, ?_⟩
  rw [finrank_HG_of_totallyNonhomologous p hC B hB hT, Finset.sum_congr rfl fun i _ =>
    fibreRank_of_disk hD i, Finset.sum_ite_eq' (Finset.range (i + 1)) m]
  simp

variable {j : U → X} (hjF : Set.range j = MulAction.fixedPoints C X)

omit [TopologicalSpace U] [MulAction C U] in
include hjF hC in
/-- **The restriction to the fixed set is injective**, for the union of `A` and the fixed set. -/
theorem injective_restrict_union (hX : Finitistic X) (hA : IsClosed A)
    (hA' : ∀ g : C, g • A ⊆ A) (hT : TotallyNonhomologous (G := C) p A) (i : ℕ) :
    Injective (cohomologyInRestrict (trivialCoeff C (Fp.{u} p)) i
      (Set.subset_univ (A ∪ Set.range j)) (subset_refl A)).hom := by
  refine Injective.of_comp (f := (cohomologyInRestrict (trivialCoeff C (Fp.{u} p)) i
    (hjF ▸ Set.subset_union_right : MulAction.fixedPoints C X ⊆ A ∪ Set.range j)
    (Set.inter_subset_left : A ∩ MulAction.fixedPoints C X ⊆ A)).hom) ?_
  exact (congrArg Injective (funext fun x => (cohomologyInRestrict_restrict _ _ _ _ i x).symm)).mp
    (injective_toFixed p hC A hX hA hA' hT i)

omit [TopologicalSpace U] [MulAction C U] in
include hC hjF in
/-- **The connecting map to the cohomology relative to the fixed set is onto**:
`Ȟⁱ_C(A ∪ F, A) → Ȟⁱ⁺¹_C(X, A ∪ F)`. -/
theorem surjective_connecting_union (hX : Finitistic X) (hA : IsClosed A)
    (hA' : ∀ g : C, g • A ⊆ A) (hT : TotallyNonhomologous (G := C) p A)
    (hB : ∀ g : C, g • (A ∪ Set.range j) ⊆ A ∪ Set.range j) (i : ℕ) :
    Surjective (cohomologyInConnecting (trivialCoeff C (Fp.{u} p))
      (Set.subset_univ (A ∪ Set.range j)) (Set.subset_union_left : A ⊆ _) hB i).hom := fun y => by
  refine (exact_connecting_restrict _ (Set.subset_univ _) Set.subset_union_left hB i y).1 ?_
  refine injective_restrict_union hC hjF hX hA hA' hT (i + 1) ?_
  rw [map_zero]
  exact (exact_restrict_restrict _ (Set.subset_univ _) Set.subset_union_left hB
    (i + 1)).apply_apply_eq_zero y

variable (hj : Topology.IsClosedEmbedding j) (hU : ∀ (c : C) (u : U), c • u = u)

include hC hj hjF hU in
/-- **The ranks relative to the fixed set**: `rk Ȟⁱ_C(X, A ∪ F; ℤ_p)` is `1` for `r < i ≤ n` and `0`
otherwise. -/
theorem finrank_HG_union (hX : Finitistic X) (hA : IsClosed A) (hA' : ∀ g : C, g • A ⊆ A)
    (hD : IsModCohomologyDisk p X A n) (hF : IsModCohomologyDisk p U (j ⁻¹' A) r)
    (hT : TotallyNonhomologous (G := C) p A)
    (hB : ∀ g : C, g • (A ∪ Set.range j) ⊆ A ∪ Set.range j) (i : ℕ) :
    FiniteDimensional (ZMod p) (HG p C (A ∪ Set.range j) i) ∧
      finrank (ZMod p) (HG p C (A ∪ Set.range j) i) = if r < i ∧ i ≤ n then 1 else 0 := by
  have := finite_of_card hC
  have : T2Space U := hj.isEmbedding.t2Space
  have : ContinuousConstSMul C U := ⟨fun c => continuous_id.congr fun u => (hU c u).symm⟩
  have hinj := injective_restrict_union hC hjF hX hA hA' hT
  cases i with
  | zero =>
    have : Subsingleton (HG p C (A ∪ Set.range j) 0) := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      refine injective_restrict_degree_zero _ (Set.subset_union_left : A ⊆ A ∪ Set.range j) ?_
      refine hinj 0 ?_
      rw [map_zero, map_zero]
      exact (exact_restrict_restrict _ (Set.subset_univ _) Set.subset_union_left hB
        0).apply_apply_eq_zero x
    exact ⟨inferInstance, by rw [finrank_zero_of_subsingleton, ite_eq_right (by omega)]⟩
  | succ i =>
    have e := LinearEquiv.ofBijective _ (bijective_groupMap_embedding (G := C) hj
      (fun c u => by rw [hU, MonoidHom.id_apply, (hjF ▸ Set.mem_range_self u :
        j u ∈ MulAction.fixedPoints C X) c]) hA hA' (Fp.{u} p) i)
    obtain ⟨h₁, h₁'⟩ := finrank_HG_disk hC (B := j ⁻¹' A) (by
      rintro c _ ⟨u, hu, rfl⟩
      change c • u ∈ _
      rwa [hU c u]) hF (fun m x => ⟨_, toCech_fromBase hU m x⟩) i
    obtain ⟨-, h₂⟩ := finrank_HG_disk hC hA' hD hT i
    have := Module.Finite.equiv e.symm
    obtain ⟨h₃, h₃'⟩ := finrank_of_shortExact (hinj i)
      (exact_restrict_connecting _ (Set.subset_univ _) Set.subset_union_left hB i)
      (surjective_connecting_union hC hjF hX hA hA' hT hB i)
    refine ⟨h₃, ?_⟩
    have h₄ : finrank (ZMod p) (HG p C (j ⁻¹' A) i) = finrank (ZMod p) (HG p C A i) +
      finrank (ZMod p) (HG p C (A ∪ Set.range j) (i + 1)) := e.finrank_eq.symm.trans h₃'
    rw [h₁', h₂] at h₄
    split_ifs at h₄ ⊢ <;> omega

include hC hj hjF hU in
/-- **The ranks of the orbit space of a disk relative to the fixed set**: for a mod `p` `n`-disk
`(X, A)` with fixed set an `r`-disk, `rk Ȟⁱ(X/C, (A ∪ F)/C; ℤ_p)` is `1` for `r < i ≤ n` and `0`
otherwise. -/
theorem rankENat_orbit_disk (hX : Finitistic X) (hA : IsClosed A) (hA' : ∀ g : C, g • A ⊆ A)
    (hD : IsModCohomologyDisk p X A n) (hF : IsModCohomologyDisk p U (j ⁻¹' A) r)
    (hT : TotallyNonhomologous (G := C) p A) (i : ℕ) :
    rankENat (ZMod p) (Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient C X)
      (Quotient.mk (MulAction.orbitRel C X) '' (A ∪ Set.range j)) (Fp.{u} p) i) =
        ((if r < i ∧ i ≤ n then 1 else 0 : ℕ) : ℕ∞) := by
  have := finite_of_card hC
  have hB : ∀ g : C, g • (A ∪ Set.range j) ⊆ A ∪ Set.range j :=
    hjF ▸ smul_union_fixedPoints_subset hA'
  obtain ⟨h₁, h₂⟩ := finrank_HG_union hC hjF hj hU hX hA hA' hD hF hT hB i
  have := isIso_fromOrbits (G := C) (A ∪ Set.range j) hB
    (hjF ▸ eq_one_of_notMem_fixedPoints hC A) (Fp.{u} p) i
  rw [rankENat_congr (asIso (fromOrbits (G := C) (A ∪ Set.range j) (Fp.{u} p) i)).toLinearEquiv,
    rankENat_eq_finrank, ← h₂]

end Disk

end TopComb.CechBorel

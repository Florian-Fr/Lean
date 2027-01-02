import SphericalRips.RipsSweepSO3
import SphericalRips.RipsModelHomDeg

/-!
# The sweep on the space `Q₃` of regular tetrahedra

`Q₃ = SO(3)/A₄` is the space of regular tetrahedra inscribed in `S²`, and `K` (the rotations about
the pole `e₀`) acts on it by rotation (`SphericalRips.Sweep.actQ`). The covering
`π : SO(3) → Q₃`, `g ↦ g r⁻¹ A₄` (`SphericalRips.ModelHom.psiQ`, with `r e₀ = v₀`), is
`K`-equivariant, and it carries `K` onto the circle
`C_Q = K · q₀` of the regular tetrahedra with a vertex at the pole (`SphericalRips.Sweep.CQ`),
homeomorphic to `K ⧸ C₃` (`SphericalRips.Sweep.cqHomeo`: the rotations about the pole fixing a
tetrahedron with a vertex there are those of order three).

This module pushes the degree-one sweep of `SO(3)` down to `Q₃`, a step of an elementary proof of
`prop:sweep` (not the manuscript's, which uses the Borel construction and the Serre spectral
sequence):

* `SphericalRips.Sweep.psiQ_HThree`: `π_*[SO(3)] = ±12 [Q₃]`, the local index of the
  twelve-sheeted covering `π` being `±1` at every point;
* `SphericalRips.Sweep.exists_two_smul_eq`: the class `π_* y₂` of the section disk is twice a
  class `g ∈ H₂(Q₃, C_Q)`: its boundary is twice a class of `H₁(C_Q)` whose image in `H₁(Q₃)` has
  order at most two, hence vanishes since `H₁(Q₃) ≅ ℤ/3`, and `H₂(Q₃) = 0`;
* `SphericalRips.Sweep.sweepQ_eq`: **the relative sweep of `g` is `±6 [Q₃]`** in the torsion-free
  group `H₃(Q₃, C_Q) ≅ H₃(Q₃) ≅ ℤ`; in particular it is `c [Q₃]` with `c ≡ 2 (mod 4)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set
open SphericalRips.ModelHom TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame

namespace SphericalRips.Sweep

/-! ### The action of `K` on `Q₃` and the covering `SO(3) → Q₃` -/

/-- The action of `K` on `Q₃` by rotation, `(q, k) ↦ k q`. -/
def actQ : C(Q3 × K, Q3) :=
  ⟨fun p ↦ (p.2 : SO3) • p.1,
    continuous_smul.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩

/-- The covering `π : SO(3) → Q₃`, `g ↦ g r⁻¹ A₄`. -/
def psiC : C(SO3, Q3) :=
  ⟨psiQ, QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)⟩

theorem psiC_apply (g : SO3) : psiC g = QuotientGroup.mk (g * rv⁻¹ : SO3) := rfl

theorem psiC_actG (g : SO3) (k : K) : psiC (actG (g, k)) = actQ (psiC g, k) := by
  change (QuotientGroup.mk ((k : SO3) * g * rv⁻¹) : Q3) = (k : SO3) • QuotientGroup.mk (g * rv⁻¹)
  rw [mul_assoc]
  rfl

/-! ### The circle `C_Q` of tetrahedra with a vertex at the pole -/

/-- The rotation `alternatingRotation σ` sends the vertex `v₀` to the vertex `σ 0`. -/
theorem alternatingRotation_smul_v0_eq (σ : alternatingGroup (Vertices 2)) :
    (((alternatingRotation 2 σ : SO3) • v0 : S2) : EuclideanSpace ℝ (Fin (1 + 2))) =
      (reference 2).ambient (σ.1 0) := by
  change (rot _ v0 : EuclideanSpace ℝ (Fin (1 + 2))) = _
  rw [coe_rot]
  have := congrArg (fun L : SphereAmbient 2 →ₗ[ℝ] SphereAmbient 2 ↦ L ((reference 2).ambient 0))
    (toEuclideanLin_frameMatrix (reference 2) (reference 2) σ.1)
  simp only [frameMap_vertex] at this
  exact this

theorem pow_three_of_fix_zero :
    ∀ σ : alternatingGroup (Vertices 2), σ.1 0 = 0 → σ ^ 3 = 1 := by
  decide

/-- **The rotations about the pole fixing the tetrahedron `q₀` form `C₃`.** -/
theorem mem_C3_of_conj_mem (m : K) (h : rv * (m : SO3) * rv⁻¹ ∈ simplexRotationGroup 2) :
    m ∈ C3 := by
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.1 h
  have hfix : (alternatingRotation 2 σ : SO3) • v0 = v0 := by
    rw [hσ, ← rv_smul, mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.1 m.2]
  have hσ0 : σ.1 0 = 0 := by
    by_contra hne
    have hv := congrArg (fun y : S2 ↦ (y : EuclideanSpace ℝ (Fin (1 + 2)))) hfix
    simp only [alternatingRotation_smul_v0_eq] at hv
    have h1 := inner_ambient (reference 2) (σ.1 0) 0
    simp only [hne, ↓reduceIte] at h1
    rw [hv] at h1
    have h2 := inner_ambient (reference 2) 0 0
    simp only [↓reduceIte] at h2
    change inner ℝ ((reference 2).ambient 0) ((reference 2).ambient 0) = _ at h1
    rw [h2] at h1
    norm_num at h1
  have h3 : ((m : SO3) ^ 3) = 1 := by
    have e : (rv * (m : SO3) * rv⁻¹) ^ 3 = 1 := by
      rw [← hσ, ← map_pow, pow_three_of_fix_zero σ hσ0, map_one]
    rw [conj_pow] at e
    have := congrArg (fun x ↦ rv⁻¹ * x * rv) e
    simpa [mul_assoc] using this
  rw [mem_C3, ← map_pow]
  have hk : m ^ 3 = 1 := Subtype.ext (by simpa using h3)
  rw [hk, map_one]

/-- `[k] ↦ π k`, `K ⧸ C₃ → Q₃`. -/
def cqMap : C(K ⧸ C3, Q3) where
  toFun := Quotient.lift (fun k : K ↦ psiC k) (by
    intro a b h
    have h' : a⁻¹ * b ∈ C3 := QuotientGroup.leftRel_apply.1 h
    apply QuotientGroup.eq.2
    rw [show ((a : SO3) * rv⁻¹)⁻¹ * ((b : SO3) * rv⁻¹) = rv * ((a⁻¹ * b : K) : SO3) * rv⁻¹ by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group]
    exact conj_mem_simplexRotationGroup (Subgroup.mem_map.2 ⟨_, h', rfl⟩))
  continuous_toFun := continuous_quot_lift _ (psiC.continuous.comp continuous_subtype_val)

theorem cqMap_mk (k : K) : cqMap (QuotientGroup.mk k) = psiC k := rfl

theorem cqMap_injective : Function.Injective cqMap := by
  intro x y h
  induction x using QuotientGroup.induction_on with | H a =>
  induction y using QuotientGroup.induction_on with | H b =>
  rw [cqMap_mk, cqMap_mk, psiC_apply, psiC_apply, QuotientGroup.eq] at h
  apply QuotientGroup.eq.2
  apply mem_C3_of_conj_mem
  rw [show rv * ((a⁻¹ * b : K) : SO3) * rv⁻¹ = ((a : SO3) * rv⁻¹)⁻¹ * ((b : SO3) * rv⁻¹) by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group]
  exact h

/-- **The circle `C_Q = K · q₀`** of the regular tetrahedra with a vertex at the pole. -/
def CQ : Set Q3 := Set.range cqMap

theorem mem_CQ_iff (q : Q3) : q ∈ CQ ↔ ∃ k : K, psiC k = q := by
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with | H k => exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨QuotientGroup.mk k, rfl⟩

theorem mapsTo_psiC : Set.MapsTo psiC (K : Set SO3) CQ :=
  fun g hg ↦ (mem_CQ_iff _).2 ⟨⟨g, hg⟩, rfl⟩

theorem mapsTo_actQ : Set.MapsTo actQ (Prod.fst ⁻¹' CQ) CQ := by
  rintro ⟨q, k⟩ hq
  obtain ⟨k', rfl⟩ := (mem_CQ_iff q).1 hq
  refine (mem_CQ_iff _).2 ⟨k * k', ?_⟩
  rw [← psiC_actG]
  rfl

instance : CompactSpace (K ⧸ C3) := Quotient.compactSpace

/-- **`C_Q` is a circle**: `K ⧸ C₃ ≃ₜ C_Q`. -/
def cqHomeo : K ⧸ C3 ≃ₜ CQ :=
  (cqMap.continuous.rangeFactorization).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective cqMap cqMap_injective)

theorem actQ_apply (q : Q3) (k : K) : actQ (q, k) = (k : SO3) • q := rfl

theorem isCompact_CQ : IsCompact CQ := isCompact_range cqMap.continuous

theorem isClosed_CQ : IsClosed CQ := isCompact_CQ.isClosed

theorem isZero_CQ {j : ℕ} (hj : 2 ≤ j) : IsZero (HS (TopCat.of CQ) j) :=
  (hasSphereHomology_quotC3.isZero j (by omega) (by omega)).of_iso (hsIso cqHomeo j).symm

/-! ### `π_* [SO(3)] = ±12 [Q₃]` -/

/-- The fibre of `π` over the base tetrahedron. -/
abbrev fibreP : Set SO3 := psiC ⁻¹' {(QuotientGroup.mk (1 : SO3) : Q3)}

theorem mem_fibreP_iff (g : SO3) : g ∈ fibreP ↔ g * rv⁻¹ ∈ simplexRotationGroup 2 := by
  simp only [Set.mem_preimage, Set.mem_singleton_iff, psiC_apply]
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]

theorem card_fibreP : Nat.card fibreP = 12 := by
  rw [← card_A4]
  exact Nat.card_congr
    { toFun := fun g ↦ ⟨g.1 * rv⁻¹, (mem_fibreP_iff g.1).1 g.2⟩
      invFun := fun a ↦ ⟨a.1 * rv, (mem_fibreP_iff _).2 (by simp)⟩
      left_inv := fun g ↦ Subtype.ext (by simp)
      right_inv := fun a ↦ Subtype.ext (by simp) }

/-- **The twelve-sheeted covering `SO(3) → Q₃` has degree `±12` on `H₃`.** -/
theorem psiQ_HThree :
    ∃ s : ℤ, (s = 12 ∨ s = -12) ∧ (hs (TopCat.ofHom psiC) 3).hom genG = s • genQ := by
  obtain ⟨hgG, hG0⟩ := ulift_generator eq_zsmul_genG genG_ne_zero
  obtain ⟨hgQ, hQ0⟩ := ulift_generator eq_zsmul_genQ genQ_ne_zero
  set μG := (TauCeti.uliftIntHomologyIso (TopCat.of SO3) 3).inv genG
  set μQ := (TauCeti.uliftIntHomologyIso (TopCat.of Q3) 3).inv genQ
  let oG := orientationOf μG (isFundamentalClass_of_generator hgG hG0)
  let oQ := orientationOf μQ (isFundamentalClass_of_generator hgQ hQ0)
  have hf : IsLocalHomeomorph psiC := isLocalHomeomorph_psiQ
  have hfin : fibreP.Finite := Nat.finite_of_card_ne_zero (by rw [card_fibreP]; norm_num)
  have hdeg := oG.degree_eq_sum_localIndex oQ finrank_E3 finrank_E3 psiC.continuous.isProperMap
    hfin
  have hconst (x : SO3) : oG.localIndex oQ psiC x = oG.localIndex oQ psiC 1 :=
    (isLocallyConstant_localIndex oG oQ hf).apply_eq_of_preconnectedSpace _ _
  rw [Finset.sum_congr rfl fun x _ ↦ hconst x, Finset.sum_const,
    ← Nat.card_eq_card_finite_toFinset hfin, card_fibreP] at hdeg
  have hε := oG.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oQ finrank_E3
    hf.isLocalHomeomorphOn (mem_univ (1 : SO3))
  refine ⟨oG.degree oQ finrank_E3 psiC, ?_, ?_⟩
  · rw [hdeg]
    rcases hε with h | h <;> rw [h] <;> norm_num
  · have h1 := oG.mapFundamentalClass_eq_degree_smul oQ finrank_E3 finrank_E3 psiC
    rw [TauCeti.HomologicalOrientation.mapFundamentalClass_def, fundamentalClass_orientationOf,
      fundamentalClass_orientationOf] at h1
    have h2 := congrArg (TauCeti.uliftIntHomologyIso (TopCat.of Q3) 3).hom h1
    rw [map_zsmul, Iso.inv_hom_id_apply] at h2
    rw [← h2]
    have := congrArg (fun φ ↦ φ.hom μG)
      (TauCeti.homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom psiC) 3)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [Iso.inv_hom_id_apply] at this
    exact this.symm

/-! ### Halving `π_* y₂` -/

theorem noTwoTorsion_Q3 (x : HS (TopCat.of Q3) 1) (h : (2 : ℤ) • x = 0) : x = 0 := by
  have hc : Nat.card (HS (TopCat.of Q3) 1) = 3 := SphericalRips.Mono.card_firstHomology_two
  have : Finite (HS (TopCat.of Q3) 1) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have h3 : addOrderOf x ∣ 3 := hc ▸ addOrderOf_dvd_natCard x
  have h2 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by
    rw [← natCast_zsmul]; exact h)
  have := Nat.dvd_gcd h2 h3
  norm_num at this
  exact this

theorem isZero_Q3_two : IsZero (HS (TopCat.of Q3) 2) :=
  isZero_rotationQuotientSecondHomology 2 (Or.inl rfl)

/-- The image `π_* y₂ ∈ H₂(Q₃, C_Q)` of the section disk. -/
def yQ : HRel CQ 2 := (relMap psiC mapsTo_psiC 2).hom yTwo

/-- **`π_* y₂` is twice a class of `H₂(Q₃, C_Q)`.** -/
theorem exists_two_smul_eq : ∃ g : HRel CQ 2, yQ = (2 : ℤ) • g := by
  obtain ⟨b, hb⟩ := exists_δ_yTwo_eq_two_smul
  let PK := TopPair.ofSubset (X := TopCat.of SO3) (K : Set SO3)
  let PQ := TopPair.ofSubset (X := TopCat.of Q3) CQ
  let f : PK ⟶ PQ := TopPair.ofSubsetMap (TopCat.ofHom psiC) mapsTo_psiC
  have hδ : (PQ.singularHomologyδ Rz 2 1 rfl).hom yQ =
      (2 : ℤ) • (hs (TopPair.Hom.snd f) 1).hom b := by
    have := congrArg (fun φ ↦ φ.hom yTwo) (TopPair.singularHomologyδ_naturality Rz f 2 1 rfl)
    exact this.symm.trans ((congrArg (hs (TopPair.Hom.snd f) 1).hom hb).trans
      (map_zsmul (hs (TopPair.Hom.snd f) 1).hom (2 : ℤ) b))
  have hι : (hs PQ.map 1).hom ((hs (TopPair.Hom.snd f) 1).hom b) = 0 := by
    have hsq : (hs PQ.map 1).hom ((hs (TopPair.Hom.snd f) 1).hom b) =
        (hs (TopCat.ofHom psiC) 1).hom ((hs PK.map 1).hom b) := by
      have hw := congrArg (fun φ ↦ hs φ 1) (TopPair.Hom.w f)
      simp only [hs, Functor.map_comp, SSet.homologyMap_comp] at hw
      exact congrArg (fun φ ↦ φ.hom b) hw
    have h2 : (2 : ℤ) • (hs PK.map 1).hom b = 0 := by
      have h0 := congrArg (fun φ ↦ φ.hom yTwo) (TopPair.singularHomologyδ_comp PK Rz 2 1 rfl)
      exact (map_zsmul (hs PK.map 1).hom (2 : ℤ) b).symm.trans
        ((congrArg (hs PK.map 1).hom hb).symm.trans h0)
    rw [hsq]
    exact noTwoTorsion_Q3 _ ((map_zsmul (hs (TopCat.ofHom psiC) 1).hom (2 : ℤ) _).symm.trans
      ((congrArg (hs (TopCat.ofHom psiC) 1).hom h2).trans (map_zero _)))
  obtain ⟨g, hg⟩ : ∃ g, (PQ.singularHomologyδ Rz 2 1 rfl).hom g =
      (hs (TopPair.Hom.snd f) 1).hom b := by
    have hex := PQ.singularHomology_exact_subspace Rz 2 1 rfl
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
    exact hex hι
  refine ⟨g, ?_⟩
  have hker : (PQ.singularHomologyδ Rz 2 1 rfl).hom (yQ - (2 : ℤ) • g) = 0 := by
    rw [map_sub, map_zsmul, hδ, hg]
    exact sub_self _
  have hex := PQ.singularHomology_exact_relative Rz 2 1 rfl
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  obtain ⟨y, hy⟩ := hex hker
  have hy0 : y = 0 := Subsingleton.elim (h := ModuleCat.subsingleton_of_isZero isZero_Q3_two) _ _
  rw [hy0, map_zero] at hy
  exact sub_eq_zero.1 hy.symm

/-! ### The sweep of `g` -/

theorem isIso_relπ_CQ : IsIso (relπ CQ 3) :=
  isIso_π_of (TopPair.ofSubset (X := TopCat.of Q3) CQ) 2 (isZero_CQ (by norm_num))
    (isZero_CQ le_rfl)

/-- `H₃(Q₃, C_Q) ≅ H₃(Q₃) ≅ ℤ` is torsion-free. -/
theorem eq_of_two_smul_eq {x y : HRel CQ 3} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  have := isIso_relπ_CQ
  let e : HRel CQ 3 ≃ₗ[ℤ] ℤ := (asIso (relπ CQ 3)).toLinearEquiv.symm.trans HThreeQIso
  apply e.injective
  have h' := congrArg e h
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h'
  exact mul_left_cancel₀ two_ne_zero h'

/-- The sweep of `π_* y₂` is `π_* [SO(3)]`. -/
theorem sweepRel_yQ : sweepRel kClass actQ CQ mapsTo_actQ 2 yQ =
    (relπ CQ 3).hom ((hs (TopCat.ofHom psiC) 3).hom genG) := by
  rw [yQ, ← sweepRel_naturality kClass actG actQ mapsTo_actG mapsTo_actQ psiC mapsTo_psiC
    psiC_actG, ← relπ_genG]
  exact (congrArg (fun φ ↦ φ.hom genG) (TopPair.singularHomologyπ_naturality
    (TopPair.ofSubsetMap (TopCat.ofHom psiC) mapsTo_psiC) Rz 3)).symm

/-- **The relative sweep on `(Q₃, C_Q)`** (a step of an elementary proof of `prop:sweep`, not the
manuscript's): there is a class
`g ∈ H₂(Q₃, C_Q)` whose relative sweep is `c [Q₃]` with `c = ±6`, in particular `c ≡ 2 (mod 4)`;
here `[Q₃] = genQ` generates `H₃(Q₃) ≅ ℤ`. -/
theorem sweepQ_eq : ∃ (g : HRel CQ 2) (c : ℤ), (c = 6 ∨ c = -6) ∧
    sweepRel kClass actQ CQ mapsTo_actQ 2 g = (relπ CQ 3).hom (c • genQ) := by
  obtain ⟨g, hg⟩ := exists_two_smul_eq
  obtain ⟨s, hs12, hsg⟩ := psiQ_HThree
  have hsw := sweepRel_yQ
  rw [hg, map_zsmul, hsg] at hsw
  rcases hs12 with rfl | rfl
  · refine ⟨g, 6, Or.inl rfl, eq_of_two_smul_eq ?_⟩
    rw [hsw, ← map_zsmul, smul_smul]
    norm_num
  · refine ⟨g, -6, Or.inr rfl, eq_of_two_smul_eq ?_⟩
    rw [hsw, ← map_zsmul, smul_smul]
    norm_num

end SphericalRips.Sweep

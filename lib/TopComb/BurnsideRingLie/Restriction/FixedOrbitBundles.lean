module

public import TopComb.EulerCharacteristic.OrbitTypeSum
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.AdditiveInvariant.RetractsOver.TypeBundle
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinOrbitTypes

/-!
# Fixed point strata of a compact `G`-ENR, and the orbit types of the powers of an orbit

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercises 1 and 2. Let `G` be a compact Lie group.

* `fixedStratumEulerChar K X o` is the Euler characteristic with compact support of `X^K_(H)/NK`,
  `o = (H)`. For a compact `G`-ENR `X` it is `χ_c(X_(H)/G) |(G/H)^K/NK|`
  (`IsGENR.fixedStratumEulerChar_eq`), and `χ(X^K/NK) = ∑ χ_c(X^K_(H)/NK)`, the sum over the orbit
  types of `X` (`IsGENR.eulerChar_fixedOrbitSpace_eq_sum`).
* `exists_trivialization_fixedOrbitProj`: if all orbits of `Y` have type `(H)`, the map
  `Y^K/NK → Y/G` is a fibre bundle with fibre `(G/H)^K/NK`.
* `finite_orbitTypes_pow`: for a closed subgroup `H` the spaces `(G/H)ᵏ`, for all `k` together, have
  only finitely many orbit types.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

/-! ### The Euler characteristics of the strata of `X^K/NK` -/

section Strata

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The points of orbit type larger than `o`, as a subspace of the points of orbit type at least
`o`. -/
def pointsOfTypeAbove (X : Type u) [MulAction G X] (o : OrbitType G) :
    SubMulAction G (pointsOfTypeIn (Ici o) X) where
  carrier := {y | o < orbitTypeOf G (y : X)}
  smul_mem' g y hy := by
    change o < orbitTypeOf G (g • (y : X))
    rwa [orbitTypeOf_smul]

/-- **The Euler characteristic `χ_c(X^K_(H)/NK)`** of the stratum of the orbit type `o = (H)` of
`X^K/NK`: the Euler characteristic of the pair of the points of orbit type at least `o`, and of
orbit type larger than `o`. -/
def fixedStratumEulerChar (K : Subgroup G) (X : Type u) [TopologicalSpace X] [MulAction G X]
    (o : OrbitType G) : ℤ :=
  eulerChar (FixedOrbitSpace K (pointsOfTypeIn (Ici o) X))
    (Quotient.mk _ '' (fixedPointsIn K (pointsOfTypeAbove X o) : Set _))

variable [TopologicalSpace G] [CompactSpace G] [CompactSpace X] {K : Subgroup G}

/-- `χ_c(X^K_(H)/NK) = χ_c(X_(H)/G) |(G/H)^K/NK|` for an orbit type `(H)` of `X`. -/
theorem IsGENR.fixedStratumEulerChar_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (hK : IsClosed (K : Set G)) (x₀ : X) :
    fixedStratumEulerChar K X (orbitTypeOf G x₀) =
      orbitTypeEulerChar X (orbitTypeOf G x₀) * fixedOrbitNumber K (orbitTypeOf G x₀) := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  set o := orbitTypeOf G x₀ with ho
  have hS : ∀ x y : X, orbitTypeOf G x ∈ Ici o → orbitTypeOf G x ≤ orbitTypeOf G y →
      orbitTypeOf G y ∈ Ici o := fun _ _ hx hxy => mem_Ici.2 (le_trans (mem_Ici.1 hx) hxy)
  have hS' : ∀ x y : X, orbitTypeOf G x ∈ Ioi o → orbitTypeOf G x ≤ orbitTypeOf G y →
      orbitTypeOf G y ∈ Ioi o := fun _ _ hx hxy =>
    mem_Ioi.2 (lt_of_lt_of_le (mem_Ioi.1 hx) hxy)
  obtain ⟨hYc, hY⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hG hS
  obtain ⟨hZc, hZ⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hG hS'
  have hH : IsClosed (stabilizer G x₀ : Set G) := isClosed_stabilizer_of_continuousSMul x₀
  have : CompactSpace (pointsOfTypeIn (Ici o) X) := isCompact_iff_compactSpace.1 hYc.isCompact
  have hge : ∀ x : X, o ≤ orbitTypeOf G x → ¬ o < orbitTypeOf G x → orbitTypeOf G x = o := by
    intro x h₁ h₂
    have h₃ : orbitTypeOf G x ≤ o := by
      by_contra h₃
      exact h₂ (lt_of_le_not_ge h₁ h₃)
    exact orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul x) h₃ h₁
  let eB : pointsOfTypeIn (Ioi o) X ≃ₜ pointsOfTypeAbove X o :=
    { toFun := fun y => ⟨⟨y.1, le_of_lt (show o < orbitTypeOf G y.1 from y.2)⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hBc : IsClosed (pointsOfTypeAbove X o : Set (pointsOfTypeIn (Ici o) X)) :=
    hZc.preimage continuous_subtype_val
  have hB : IsGENR G (pointsOfTypeAbove X o) := hZ.of_homeomorph eB fun _ _ => rfl
  have htype : ∀ y ∉ pointsOfTypeAbove X o, orbitTypeOf G y = OrbitType.mk (stabilizer G x₀) :=
    fun y hy => (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)).trans
      (hge y.1 y.2 hy)
  have key := eulerChar_fixedOrbitSpace_pair hG hY _ hBc hB hH hK htype
  rw [card_fixedOrbitSpace_quotient] at key
  rw [fixedStratumEulerChar, key, mul_comm]
  refine congrArg₂ _ ?_ rfl
  -- the stratum in the orbit space
  rw [← eulerChar_orbitTypeStratum (S := Ici o) (S' := Ioi o) h hS ho.symm (mem_Ici.2 le_rfl)
    (fun x => ⟨fun hx => ⟨mem_Ici.2 (le_of_lt (mem_Ioi.1 hx)), fun he =>
      (lt_iff_le_not_ge.1 (mem_Ioi.1 hx)).2 he.le⟩, fun hx => mem_Ioi.2 (by_contra fun hlt =>
        hx.2 (hge x (mem_Ici.1 hx.1) hlt))⟩) hYc hZc]
  refine eulerChar_eq_of_homeomorph (orbitQuotientSubHomeomorph (pointsOfTypeIn (Ici o) X)) ?_
  ext q
  induction q using Quotient.inductionOn with | h y => ?_
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨g, hg⟩ : ∃ g : G, g • (y : X) = x := Quotient.exact hxy
    refine ⟨y, ?_, rfl⟩
    have : g • (y : X) ∈ pointsOfTypeIn (Ioi o) X := hg ▸ hx
    change (y : X) ∈ pointsOfTypeIn (Ioi o) X
    simpa using (pointsOfTypeIn (Ioi o) X).smul_mem g⁻¹ this
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨g, hg⟩ : ∃ g : G, g • y = x := Quotient.exact hxy
    exact ⟨x, hx, Quotient.sound ⟨g, congrArg Subtype.val hg⟩⟩

/-- **The Euler characteristic of `X^K/NK` as a sum over the strata** (tom Dieck IV(1.34),
Exercise 1): `χ(X^K/NK) = ∑ χ_c(X^K_(H)/NK)` for a compact `G`-ENR `X` and a closed subgroup `K`,
the sum over the orbit types of `X`. -/
theorem IsGENR.eulerChar_fixedOrbitSpace_eq_sum (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (hK : IsClosed (K : Set G)) :
    eulerChar (FixedOrbitSpace K X) ∅ =
      ∑ o ∈ (h.finite_range_orbitTypeOf hG).toFinset, fixedStratumEulerChar K X o := by
  rw [h.eulerChar_fixedOrbitSpace hG hK]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨x₀, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
  exact (h.fixedStratumEulerChar_eq hG hK x₀).symm

end Strata

/-! ### The bundles `Y^K/NK → Y/G` -/

section Bundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Y : Type u}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {H : Subgroup G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] [ContinuousSMul G Y] in
/-- The projection `Y^K/NK → Y/G`. -/
def fixedOrbitProj (K : Subgroup G) (Y : Type u) [MulAction G Y] :
    FixedOrbitSpace K Y → orbitRel.Quotient G Y :=
  Quotient.map Subtype.val (by
    rintro _ y ⟨n, rfl⟩
    exact ⟨(n : G), rfl⟩)

/-- **`Y^K/NK → Y/G` is a fibre bundle with fibre `(G/H)^K/NK`** (tom Dieck IV(1.34), Exercise 1),
if all orbits of `Y` have type `(H)` and there are slices: over the members of an open covering of
`Y/G` there are trivializations of `Y^K/NK → Y/G`, induced by trivializations of `Y^K → Y/G`. -/
theorem exists_trivialization_fixedOrbitProj [CompactSpace G] [T2Space Y]
    (hY : ∀ y : Y, IsOrbitOfType (orbit G y) H) (hslice : ∀ y : Y, ∃ S : Set Y, IsSlice G y S)
    (K : Subgroup G) (q : orbitRel.Quotient G Y) :
    ∃ (A : Set (orbitRel.Quotient G Y))
      (ψ : fixedSubMulAction K (G ⧸ H) × A ≃ₜ
        ↥((fun y : fixedSubMulAction K Y => Quotient.mk (orbitRel G Y) (y : Y)) ⁻¹' A))
      (ψ' : FixedOrbitSpace K (G ⧸ H) × A ≃ₜ ↥(fixedOrbitProj K Y ⁻¹' A)),
      IsOpen A ∧ q ∈ A ∧ (∀ p, Quotient.mk (orbitRel G Y) ((ψ p).1 : Y) = p.2) ∧
        (∀ p, fixedOrbitProj K Y (ψ' p) = p.2) ∧
        ∀ p : fixedSubMulAction K (G ⧸ H) × A,
          (ψ' (FixedOrbitSpace.mk K p.1, p.2) : FixedOrbitSpace K Y) =
            FixedOrbitSpace.mk K (ψ p).1 := by
  obtain ⟨A, φ, hA, hqA, hφπ, hφG⟩ := exists_localTrivialization_of_isSlice hY hslice q
  have hmem : ∀ p : (G ⧸ H) × A, (φ p : Y) ∈ fixedSubMulAction K Y ↔
      p.1 ∈ fixedSubMulAction K (G ⧸ H) := fun p => by
    refine forall₂_congr fun k _ => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hφG k p] at h
      exact congrArg Prod.fst (φ.injective (Subtype.ext h))
    · rw [← hφG k p]
      exact congrArg (fun r => (φ (r, p.2) : Y)) h
  have hsymm : ∀ (y : Y) (hy : Quotient.mk (orbitRel G Y) y ∈ A),
      (φ (φ.symm ⟨y, hy⟩) : Y) = y := fun y hy => by rw [φ.apply_symm_apply]
  let ψ : fixedSubMulAction K (G ⧸ H) × A ≃ₜ
      ↥((fun y : fixedSubMulAction K Y => Quotient.mk (orbitRel G Y) (y : Y)) ⁻¹' A) :=
    { toFun := fun p => ⟨⟨φ (p.1, p.2), (hmem _).2 p.1.2⟩, by
        change Quotient.mk _ (φ (p.1, p.2) : Y) ∈ A
        rw [hφπ]
        exact p.2.2⟩
      invFun := fun y => (⟨(φ.symm ⟨(y.1 : Y), y.2⟩).1, (hmem _).1
        ((congrArg (· ∈ fixedSubMulAction K Y) (hsymm (y.1 : Y) y.2)).mpr y.1.2)⟩,
        (φ.symm ⟨(y.1 : Y), y.2⟩).2)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact congrArg Prod.fst (φ.symm_apply_apply (p.1.1, p.2))
        · exact (congrArg Prod.snd (φ.symm_apply_apply (p.1.1, p.2)) :)
      right_inv := fun y => Subtype.ext (Subtype.ext (hsymm _ y.2))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
          (φ.continuous.comp ?_)) _) _
        exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := by
        have h := φ.symm.continuous.comp ((continuous_subtype_val.comp
          (continuous_subtype_val (p := fun y : fixedSubMulAction K Y =>
            Quotient.mk (orbitRel G Y) (y : Y) ∈ A))).subtype_mk fun y => y.2)
        exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h) }
  have hψπ : ∀ p, Quotient.mk (orbitRel G Y) ((ψ p).1 : Y) = p.2 := fun p => hφπ (p.1.1, p.2)
  have hψG : ∀ (n : Subgroup.normalizer (K : Set G)) (p : fixedSubMulAction K (G ⧸ H) × A),
      (ψ (n • p.1, p.2)).1 = n • (ψ p).1 := fun n p =>
    Subtype.ext (hφG (n : G) (p.1.1, p.2))
  have h₁ : IsOpenQuotientMap (Prod.map
      (FixedOrbitSpace.mk K : fixedSubMulAction K (G ⧸ H) → _) (id : A → A)) :=
    isOpenQuotientMap_quotientMk.prodMap .id
  have h₂ : IsOpenQuotientMap ((fixedOrbitProj K Y ⁻¹' A).restrictPreimage
      (FixedOrbitSpace.mk K : fixedSubMulAction K Y → _)) :=
    (isOpenQuotientMap_quotientMk (Γ := Subgroup.normalizer (K : Set G))).restrictPreimage _
  obtain ⟨ψ', hψ'⟩ := exists_homeomorph_of_isQuotientMap h₁.isQuotientMap
    (h₂.comp ψ.isOpenQuotientMap).isQuotientMap (by
      rintro ⟨r, a⟩ ⟨r', a'⟩
      constructor
      · intro h
        obtain rfl : a = a' := congrArg Prod.snd h
        obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (K : Set G), n • r' = r :=
          Quotient.exact (congrArg Prod.fst h)
        refine Subtype.ext (Quotient.sound ⟨n, ?_⟩)
        rw [← hn]
        exact (hψG n (r', a)).symm
      · intro h
        have h₃ : FixedOrbitSpace.mk K (ψ (r, a)).1 = FixedOrbitSpace.mk K (ψ (r', a')).1 :=
          congrArg Subtype.val h
        have h₄ : (a : orbitRel.Quotient G Y) = a' := (hψπ (r, a)).symm.trans
          ((congrArg (fixedOrbitProj K Y) h₃).trans (hψπ (r', a')))
        obtain rfl : a = a' := Subtype.ext h₄
        obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (K : Set G), n • (ψ (r', a)).1 = (ψ (r, a)).1 :=
          Quotient.exact h₃
        rw [← hψG n (r', a)] at hn
        exact Prod.ext (Quotient.sound ⟨n, congrArg Prod.fst (ψ.injective (Subtype.ext hn))⟩) rfl)
  refine ⟨A, ψ, ψ', hA, hqA, hψπ, fun p => ?_, fun p => congrArg Subtype.val (hψ' p)⟩
  obtain ⟨p, rfl⟩ := h₁.surjective p
  rw [hψ']
  exact hψπ p

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] [ContinuousSMul G Y] in
/-- The orbits in the stratum `Y_(H)` have type `G/H`. -/
theorem isOrbitOfType_pointsOfTypeIn (y : pointsOfTypeIn {OrbitType.mk H} Y) :
    IsOrbitOfType (orbit G y) H := by
  have h : orbitTypeOf G y = OrbitType.mk H :=
    (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)).trans y.2
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h.symm
  exact ⟨y, rfl, g, hg.symm⟩

end Bundle

/-! ### Powers of orbits -/

section Powers

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **The powers of an orbit have finitely many orbit types altogether** (tom Dieck IV(1.34),
Exercise 2): for a closed subgroup `H` of a compact Lie group `G` the set of the conjugacy classes
of the isotropy groups of all spaces `(G/H)ᵏ`, `k ≥ 0`, is finite. Embed `G/H` as an orbit in an
orthogonal representation `V`. The isotropy group of a point of `Vᵏ` is the isotropy group of a
point of `Vⁿ`, `n = dim V`, and `Vⁿ` has finitely many orbit types. -/
theorem finite_orbitTypes_pow (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    (⋃ k : ℕ, range (orbitTypeOf G : (Fin k → G ⧸ H) → OrbitType G)).Finite := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨m, ρ, v, hρ, hv⟩ := exists_orthogonalHom_stabilizer_eq hG H hH
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  let V := EuclideanSpace ℝ (Fin m)
  have hl := isLinearIsometricAction_orthogonalMulAction ρ
  have hadd : ∀ (g : G) (a b : V), g • (a + b) = g • a + g • b := orthogonalMulAction_smul_add ρ
  let F := PiLp 2 fun _ : Fin m => V
  have : ContinuousSMul G F := ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_fst.smul ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))⟩
  have hF : IsLinearIsometricAction G F :=
    { smul_real_smul := fun g r z => WithLp.ofLp_injective 2 (funext fun i =>
        hl.smul_real_smul g r (z i))
      norm_smul_eq := fun g z => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by
          exact congrArg (· ^ 2) (hl.norm_smul_eq g (z i))) }
  have haddF : ∀ (g : G) (a b : F), g • (a + b) = g • a + g • b := fun g a b =>
    WithLp.ofLp_injective 2 (funext fun i => hadd g (a i) (b i))
  refine (finite_range_orbitTypeOf_of_isLinearIsometricAction hG hF haddF).subset ?_
  refine iUnion_subset fun k => ?_
  rintro _ ⟨x, rfl⟩
  have hv' : stabilizer G v = H := SetLike.coe_injective hv
  choose g hg using fun i => QuotientGroup.mk_surjective (x i)
  -- the span of the points `g_i v` is spanned by `m` vectors
  let W : Submodule ℝ V := Submodule.span ℝ (range fun i => g i • v)
  obtain ⟨w, hw⟩ : ∃ w : Fin m → V, Submodule.span ℝ (range w) = W := by
    have hle : Module.finrank ℝ W ≤ m := (Submodule.finrank_le W).trans (by simp [V])
    let b := Module.finBasis ℝ W
    refine ⟨fun i => if h : (i : ℕ) < Module.finrank ℝ W then b ⟨i, h⟩ else 0, le_antisymm ?_ ?_⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      split_ifs
      · exact (b _).2
      · exact W.zero_mem
    · have h₁ := congrArg (Submodule.map W.subtype) b.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h₁
      refine h₁.symm.le.trans (Submodule.span_mono ?_)
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨⟨i, i.2.trans_le hle⟩, dite_eq_left i.2⟩
  have hspan : ∀ (a : G) (S : Set V), (∀ y ∈ S, a • y = y) →
      ∀ y ∈ Submodule.span ℝ S, a • y = y := fun a S hS y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => exact hS y hy
    | zero =>
      have h₀ := hl.smul_real_smul a 0 (0 : V)
      rwa [zero_smul, zero_smul] at h₀
    | add y z _ _ hy hz => rw [hadd, hy, hz]
    | smul r y _ hy => rw [hl.smul_real_smul, hy]
  refine ⟨WithLp.toLp 2 w, congrArg OrbitType.mk ?_⟩
  ext a
  have h₁ : a ∈ stabilizer G (WithLp.toLp 2 w : F) ↔ ∀ y ∈ range w, a • y = y := by
    rw [mem_stabilizer_iff, forall_mem_range]
    exact (WithLp.ofLp_injective 2).eq_iff.symm.trans funext_iff
  have h₂ : a ∈ stabilizer G x ↔ ∀ y ∈ range fun i => g i • v, a • y = y := by
    rw [mem_stabilizer_iff, forall_mem_range, funext_iff]
    refine forall_congr' fun i => ?_
    rw [Pi.smul_apply, ← hg i, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, ← hv',
      mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, smul_eq_mul, mul_smul]
  rw [h₁, h₂]
  exact ⟨fun h y hy => hspan a _ h y (hw.ge (Submodule.subset_span hy)),
    fun h y hy => hspan a _ h y (hw.le (Submodule.subset_span hy))⟩

end Powers

end TopComb

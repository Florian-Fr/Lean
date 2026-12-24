module

public import TopComb.EquivariantHomotopy.LefschetzIndex.RetractionData
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.EquivariantHomotopy.Stable.SuspensionIsomorphism
public import TopComb.EquivariantHomotopy.StableStemInduction.EulerMarks

/-!
# The Lefschetz–Dold index of a compact `G`-ENR

Let `G` be a finite group and `X` a compact `G`-ENR. T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, pp. 156–157, defines the index `I(X) ∈ ω₀ᴳ` as the class of the index map
`S^V → S^V` of an embedding of `X` in a complex representation `V` as a retract of an open
`G`-subset.

* `TopComb.exists_scale`: a function `ϱ : U → [1, ∞[` with the required properties exists for every
  open `G`-subset `U` of a representation and every compact subset of `U`;
* `TopComb.exists_retractionData`: the data for the construction exist for every compact `G`-ENR;
* `TopComb.stemClass_indexMap_eq_iff`: the class of the index map depends only on the family of
  Euler characteristics `χ(X^H)`, and determines it;
* `TopComb.lefschetzDoldIndex`, `TopComb.stemDegree_lefschetzDoldIndex`: the index `I(X)` and its
  degree function;
* `TopComb.lefschetzDoldIndex_eq_of_gHomotopyEquivalent`: homotopy invariance;
* `TopComb.lefschetzDoldIndex_eq_retractStemEquiv`: `I(X)` corresponds to the class of `X` under the
  isomorphism `A(G) ≅ ω₀ᴳ`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint Metric MulAction

namespace TopComb

/-! ### The function `ϱ` -/

section Scale

variable {G V : Type*} [Group G] [Finite G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- A proper function on an open subset of `V`. -/
def boundaryFun (U : Set V) (v : V) : ℝ := (infDist v Uᶜ)⁻¹ + ‖v‖

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem boundaryFun_nonneg (U : Set V) (v : V) : 0 ≤ boundaryFun U v :=
  add_nonneg (inv_nonneg.2 infDist_nonneg) (norm_nonneg v)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem continuousOn_boundaryFun {U : Set V} (hU : IsOpen U) : ContinuousOn (boundaryFun U) U := by
  refine ContinuousOn.add ?_ continuous_norm.continuousOn
  rcases (Uᶜ : Set V).eq_empty_or_nonempty with h | h
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun v _ ↦ ?_
    rw [h, infDist_empty, inv_zero]
  · exact (continuous_infDist_pt _).continuousOn.inv₀ fun v hv h0 ↦
      ((hU.isClosed_compl.mem_iff_infDist_zero h).2 h0) hv

/-- The sets `{v ∈ U | (dist(v, V ∖ U))⁻¹ + ‖v‖ ≤ c}` are contained in compact subsets of `U`. -/
theorem exists_isCompact_boundaryFun_le {U : Set V} (hU : IsOpen U) (c : ℝ) :
    ∃ K ⊆ U, IsCompact K ∧ ∀ v ∈ U, boundaryFun U v ≤ c → v ∈ K := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  rcases (Uᶜ : Set V).eq_empty_or_nonempty with h | h
  · refine ⟨closedBall 0 c, ?_, isCompact_closedBall _ _, fun v _ hv ↦ ?_⟩
    · rw [compl_empty_iff.1 h]
      exact subset_univ _
    · rw [boundaryFun, h, infDist_empty, inv_zero, zero_add] at hv
      simpa using hv
  · refine ⟨closedBall 0 c ∩ {v | 1 ≤ c * infDist v Uᶜ}, fun v hv ↦ ?_,
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
        (continuous_const.mul (continuous_infDist_pt _))), fun v hv hv' ↦ ?_⟩
    · by_contra h1
      have h2 : infDist v Uᶜ = 0 := infDist_zero_of_mem h1
      have h3 : 1 ≤ c * infDist v Uᶜ := hv.2
      rw [h2, mul_zero] at h3
      linarith
    · have h1 : 0 < infDist v Uᶜ :=
        lt_of_le_of_ne infDist_nonneg fun h0 ↦
          ((hU.isClosed_compl.mem_iff_infDist_zero h).2 h0.symm) hv
      have h2 : 0 < (infDist v Uᶜ)⁻¹ := inv_pos.2 h1
      have h3 := norm_nonneg v
      rw [boundaryFun] at hv'
      refine ⟨by simpa using (by linarith : ‖v‖ ≤ c), ?_⟩
      change 1 ≤ c * infDist v Uᶜ
      calc 1 = (infDist v Uᶜ)⁻¹ * infDist v Uᶜ := (inv_mul_cancel₀ h1.ne').symm
        _ ≤ c * infDist v Uᶜ := by gcongr; linarith

/-- **The function `ϱ`** (tom Dieck, p. 156): for a compact subset `K` of an open `G`-subset `U` of
a representation of a finite group there is a proper `G`-map `ϱ : U → [1, ∞[` which is equal to `1`
near `K`. -/
theorem exists_scale {U K : Set V} (hU : IsOpen U) (hUG : ∀ (g : G), ∀ v ∈ U, g • v ∈ U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ϱ : U → Ici (1 : ℝ), IsProperMap ϱ ∧
      (∀ (g : G) (u : U), ϱ ⟨g • (u : V), hUG g u u.2⟩ = ϱ u) ∧
      ∀ u : U, (u : V) ∈ K → ∀ᶠ v in 𝓝 u, (ϱ v : ℝ) = 1 := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have := Fintype.ofFinite G
  have hc : ∀ g : G, Continuous fun v : V ↦ g • v := fun g ↦
    (continuousConstSMul_of_real (G := G) V).continuous_const_smul g
  let φ : U → ℝ := fun u ↦ ∑ g : G, boundaryFun U (g • (u : V))
  have hφ : Continuous φ := continuous_finsetSum _ fun g _ ↦
    (continuousOn_boundaryFun hU).comp_continuous ((hc g).comp continuous_subtype_val)
      fun u ↦ hUG g u u.2
  have hφG (g : G) (u : U) : φ ⟨g • (u : V), hUG g u u.2⟩ = φ u := by
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k ↦ ?_
    rw [Equiv.coe_mulRight, mul_smul]
  have hφ1 (u : U) : boundaryFun U (u : V) ≤ φ u := by
    have h := Finset.single_le_sum (f := fun g : G ↦ boundaryFun U (g • (u : V)))
      (fun g _ ↦ boundaryFun_nonneg U _) (Finset.mem_univ 1)
    simpa using h
  -- a bound for `φ` near `K`
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, hC⟩ : ∃ C, ∀ u : U, (u : V) ∈ cthickening δ K → φ u ≤ C := by
    have h1 : IsCompact (Subtype.val ⁻¹' cthickening δ K : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hδU]
      exact hK.cthickening
    obtain ⟨C, hC⟩ := h1.bddAbove_image hφ.continuousOn
    exact ⟨C, fun u hu ↦ hC (mem_image_of_mem φ hu)⟩
  let ϱ : U → Ici (1 : ℝ) := fun u ↦ ⟨max 1 (φ u - C + 1), le_max_left _ _⟩
  have hϱ : Continuous ϱ := (continuous_const.max (by fun_prop)).subtype_mk _
  refine ⟨ϱ, isProperMap_iff_isCompact_preimage.2 ⟨hϱ, fun S hS ↦ ?_⟩, fun g u ↦ ?_,
    fun u hu ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (hS.image continuous_subtype_val).bddAbove
    obtain ⟨L, hLU, hL, hL'⟩ := exists_isCompact_boundaryFun_le hU (b + C - 1)
    have h1 : IsCompact (Subtype.val ⁻¹' L : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hLU]
      exact hL
    refine h1.of_isClosed_subset (hS.isClosed.preimage hϱ) fun u hu ↦ hL' u u.2 ?_
    have h2 : max 1 (φ u - C + 1) ≤ b := hb ⟨ϱ u, hu, rfl⟩
    linarith [hφ1 u, (le_max_right 1 (φ u - C + 1)).trans h2]
  · exact Subtype.ext (congrArg (fun x ↦ max 1 (x - C + 1)) (hφG g u))
  · have h1 : ∀ᶠ v : U in 𝓝 u, (v : V) ∈ thickening δ K :=
      continuous_subtype_val.continuousAt.eventually
        (isOpen_thickening.mem_nhds (self_subset_thickening hδ K hu))
    filter_upwards [h1] with v hv
    have h2 := hC v (thickening_subset_cthickening δ K hv)
    exact max_eq_left (by linarith)

end Scale

/-! ### Existence of the data -/

section Existence

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- The data in a complex representation which are obtained from an equivariant retraction `r` of an
open `G`-subset `N` of a real representation `A` to `e(X)`: the representation is `A ⊗ ℂ`. -/
theorem exists_retractionData_of_real {X A : Type} [TopologicalSpace X] [MulAction G X]
    [CompactSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [DistribMulAction G A] [SMulCommClass G ℝ A] {e : X → A} (he : Continuous e)
    (heG : ∀ (g : G) x, e (g • x) = g • e x) {N : Set A} (hN : IsOpen N) (heN : ∀ x, e x ∈ N)
    (hNG : ∀ g : G, ∀ v ∈ N, g • v ∈ N) {r : A → X} (hr : ContinuousOn r N)
    (hre : ∀ x, r (e x) = x) (hrG : ∀ g : G, ∀ v ∈ N, r (g • v) = g • r v) :
    ∃ M : ComplexModule G, Nonempty (RetractionData G X M.Space) := by
  obtain ⟨M, k, hk⟩ := exists_complexModule_prod_self G A
  have : SMulCommClass G ℝ M.Space := realSMulCommClass_of_complex M.Space
  have hkc : Continuous k := (k : (A × A) →ₗ[ℝ] M.Space).continuous_of_finiteDimensional
  have hkc' : Continuous k.symm :=
    (k.symm : M.Space →ₗ[ℝ] (A × A)).continuous_of_finiteDimensional
  have hk' (g : G) (v) : k.symm (g • v) = g • k.symm v := by
    rw [k.symm_apply_eq, hk, k.apply_symm_apply]
  let p : M.Space → A := fun v ↦ (k.symm v).1
  have hp : Continuous p := continuous_fst.comp hkc'
  have hpG (g : G) (v) : p (g • v) = g • p v := congrArg Prod.fst (hk' g v)
  let i : X → M.Space := fun x ↦ k (e x, 0)
  have hi : Continuous i := hkc.comp (he.prodMk continuous_const)
  have hpi (x) : p (i x) = e x := congrArg Prod.fst (k.symm_apply_apply _)
  have hiU (x) : i x ∈ p ⁻¹' N := by
    rw [mem_preimage, hpi]
    exact heN x
  have hU : IsOpen (p ⁻¹' N) := hN.preimage hp
  have hUG (g : G) (v) (hv : v ∈ p ⁻¹' N) : g • v ∈ p ⁻¹' N := by
    rw [mem_preimage, hpG]
    exact hNG g _ hv
  obtain ⟨ϱ, h₁, h₂, h₃⟩ := exists_scale hU hUG (isCompact_range hi) (range_subset_iff.2 hiU)
  exact ⟨M, ⟨{
    domain := p ⁻¹' N
    isOpen_domain := hU
    smul_mem_domain := hUG
    incl := i
    continuous_incl := hi
    incl_mem := hiU
    incl_smul := fun g x ↦ by
      change k (e (g • x), 0) = g • k (e x, 0)
      rw [← hk, Prod.smul_mk, smul_zero, heG]
    retr := fun u ↦ r (p u)
    continuous_retr := hr.comp_continuous (hp.comp continuous_subtype_val) fun u ↦ u.2
    retr_smul := fun g u ↦ (congrArg r (hpG g u)).trans (hrG g _ u.2)
    retr_incl := fun x ↦ (congrArg r (hpi x)).trans (hre x)
    scale := ϱ
    isProperMap_scale := h₁
    scale_smul := h₂
    scale_eq_one := fun x ↦ h₃ _ (mem_range_self x) }⟩⟩

/-- **The data for the construction of the index exist** for every compact `G`-ENR `X` (tom Dieck,
p. 156): `X` is an equivariant retract of an open `G`-subset of a complex representation. -/
theorem exists_retractionData {X : Type} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    (h : IsGENR G X) : ∃ M : ComplexModule G, Nonempty (RetractionData G X M.Space) := by
  rcases h with h | ⟨m, ρ, e, N, r, -, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · obtain ⟨M, -, -⟩ := exists_complexModule G (TrivialLine G)
    have hE : IsEmpty (∅ : Set M.Space) := isEmpty_coe_sort.2 rfl
    exact ⟨M, ⟨{
      domain := ∅
      isOpen_domain := isOpen_empty
      smul_mem_domain := fun _ _ h ↦ h
      incl := fun x ↦ h.elim x
      continuous_incl := continuous_of_const fun x ↦ h.elim x
      incl_mem := fun x ↦ h.elim x
      incl_smul := fun _ x ↦ h.elim x
      retr := fun u ↦ hE.elim u
      continuous_retr := continuous_of_const fun u ↦ hE.elim u
      retr_smul := fun _ u ↦ hE.elim u
      retr_incl := fun x ↦ h.elim x
      scale := fun u ↦ hE.elim u
      isProperMap_scale := isProperMap_iff_isCompact_preimage.2
        ⟨continuous_of_const fun u ↦ hE.elim u, fun S _ ↦ (toFinite _).isCompact⟩
      scale_smul := fun _ u ↦ hE.elim u
      scale_eq_one := fun x ↦ h.elim x }⟩⟩
  · let _ : DistribMulAction G (EuclideanSpace ℝ (Fin m)) :=
      { orthogonalMulAction ρ with
        smul_zero := fun g ↦ map_zero (orthogonalOp ρ g)
        smul_add := fun g ↦ map_add (orthogonalOp ρ g) }
    have : SMulCommClass G ℝ (EuclideanSpace ℝ (Fin m)) :=
      ⟨fun g c v ↦ map_smul (orthogonalOp ρ g) c v⟩
    exact exists_retractionData_of_real he.continuous heG hN (range_subset_iff.1 heN) hNG hr hre hrG

end Existence

/-! ### The index -/

section Index

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [Finite G] {X Y V W : Type}
  [TopologicalSpace X] [MulAction G X] [CompactSpace X]
  [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

/-- **The class of the index map depends only on the Euler characteristics** `χ(X^H)` (tom Dieck,
p. 157), and determines them. -/
theorem stemClass_indexMap_eq_iff (d : RetractionData G X V) (d' : RetractionData G Y W) :
    stemClass d.indexMap = stemClass d'.indexMap ↔ ∀ H : Subgroup G,
      Cech.eulerChar (fixedSubMulAction H X) ∅ = Cech.eulerChar (fixedSubMulAction H Y) ∅ := by
  refine ⟨fun h H ↦ ?_, fun h ↦ stableStem_ext fun H ↦ ?_⟩
  · rw [← d.stemDegree_indexMap, h, d'.stemDegree_indexMap]
  · rw [d.stemDegree_indexMap, h, d'.stemDegree_indexMap]

/-- **Independence of the choices** (tom Dieck, p. 157): the class of the index map does not depend
on the representation, the embedding `i`, the retraction `r` and the function `ϱ`. -/
theorem stemClass_indexMap_eq (d : RetractionData G X V) (d' : RetractionData G X W) :
    stemClass d.indexMap = stemClass d'.indexMap :=
  (stemClass_indexMap_eq_iff d d').2 fun _ ↦ rfl

variable [TopologicalSpace G]

/-- **The Lefschetz–Dold index** `I(X) ∈ ω₀ᴳ` of a compact `G`-ENR `X` (tom Dieck, p. 157): the
class of the index map for some choice of the data. -/
def lefschetzDoldIndex (h : IsGENR G X) : StableStem G :=
  stemClass (exists_retractionData h).choose_spec.some.indexMap

/-- The index is the class of the index map for every choice of the data. -/
theorem lefschetzDoldIndex_eq (h : IsGENR G X) (d : RetractionData G X V) :
    lefschetzDoldIndex h = stemClass d.indexMap :=
  stemClass_indexMap_eq _ d

/-- **The degree function of the index** is `(H) ↦ χ(X^H)` (tom Dieck, p. 157). -/
theorem stemDegree_lefschetzDoldIndex (h : IsGENR G X) (H : Subgroup G) :
    stemDegree H (lefschetzDoldIndex h) = Cech.eulerChar (fixedSubMulAction H X) ∅ :=
  RetractionData.stemDegree_indexMap _ H

/-- Two compact `G`-ENRs have the same index if and only if `χ(X^H) = χ(Y^H)` for all `H`. -/
theorem lefschetzDoldIndex_eq_iff (h : IsGENR G X) (h' : IsGENR G Y) :
    lefschetzDoldIndex h = lefschetzDoldIndex h' ↔ ∀ H : Subgroup G,
      Cech.eulerChar (fixedSubMulAction H X) ∅ = Cech.eulerChar (fixedSubMulAction H Y) ∅ :=
  stemClass_indexMap_eq_iff _ _

/-- **Homotopy invariance**: `G`-homotopy equivalent compact `G`-ENRs have the same index. -/
theorem lefschetzDoldIndex_eq_of_gHomotopyEquivalent (h : IsGENR G X) (h' : IsGENR G Y)
    (e : GHomotopyEquivalent G X Y) : lefschetzDoldIndex h = lefschetzDoldIndex h' := by
  refine (lefschetzDoldIndex_eq_iff h h').2 fun H ↦ ?_
  have h0 {Z : Type} [TopologicalSpace Z] [MulAction G Z] [CompactSpace Z] (hZ : IsGENR G Z) :
      T2Space Z ∧ CompactSpace (fixedPoints H Z) := by
    obtain ⟨M, ⟨d⟩⟩ := exists_retractionData hZ
    have h2 := T2Space.of_injective_continuous d.injective_incl d.continuous_incl
    have h3 := hZ.continuousSMul
    refine ⟨h2, isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)⟩
    have h4 : fixedPoints H Z = ⋂ k : H, {z | (k : G) • z = z} := by
      ext z
      simp only [mem_fixedPoints, mem_iInter, mem_ofPred_eq]
      rfl
    rw [h4]
    exact isClosed_iInter fun k ↦ isClosed_eq (continuous_const_smul (k : G)) continuous_id
  obtain ⟨_, _⟩ := h0 h
  obtain ⟨_, _⟩ := h0 h'
  have h1 (Z : Type) [TopologicalSpace Z] [MulAction G Z] :
      Cech.eulerChar (fixedSubMulAction H Z) ∅ = Cech.eulerChar (fixedPoints H Z) ∅ := by
    have h2 (x : Z) : x ∈ fixedSubMulAction H Z ↔ x ∈ fixedPoints H Z := by
      rw [mem_fixedPoints, mem_fixedSubMulAction]
      exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
    exact Cech.eulerChar_eq_of_homeomorph ((Homeomorph.refl Z).subtype h2) rfl
  rw [h1, h1]
  exact Cech.eulerChar_eq_of_homotopyEquiv (e.fixed H).some

/-- **The index and the Burnside ring** (tom Dieck, II.(8.4), p. 157): `I(X)` corresponds to the
class of `X` under the isomorphism of the ring of Euler characteristic classes of compact `G`-ENRs
with `ω₀ᴳ`. -/
theorem lefschetzDoldIndex_eq_retractStemEquiv [DiscreteTopology G]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] (X : CompactGENR G) :
    lefschetzDoldIndex X.isGENR = retractStemEquiv G (EulerClassGroup.of X) :=
  stableStem_ext fun H ↦ by
    rw [stemDegree_lefschetzDoldIndex, stemDegree_retractStemEquiv_of]

end Index

end TopComb

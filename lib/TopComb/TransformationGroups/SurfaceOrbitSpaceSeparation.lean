module

public import TopComb.Cech.AbelianTorsorsCohomology
public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.OrientationProper
public import TopComb.TransformationGroups.PrincipalOrbitOrientation

@[expose] public section

/-!
# Orbits that separate an acyclic manifold

Let a compact Lie group `G` act on a space `M` with the mod `2` Čech cohomology of a point, and let
`F₁` and `F₂` be closed sets that cover `M`. Suppose that `F₁ ∩ F₂` has an equivariant map to an
orbit `G(c)` in it that is the identity on this orbit. Then an invariant part of `F₁` or of `F₂`
around `G(c)` cannot be joined to a point of larger isotropy: there are no paths from `c` in both
sets along which the isotropy groups contain `G_c` and at whose ends they are larger, provided that
an end with an orbit of the same dimension has the same isotropy group in the identity component
(`TopComb.false_of_isSidePath`).

If both orbits at the ends have the dimension `k` of `G(c)`, this follows by counting the
components: locally constant functions on `F₁ ∩ F₂` are differences of locally constant functions
on `F₁` and on `F₂` (`TopComb.Cech.TrivialTorsorsOn.exists_sub_eq`), and those are constant on
unions of at least two components of `G(c)`. Otherwise the Mayer–Vietoris sequence in degree `k`
is used.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped unitInterval

namespace TopComb

universe u

/-- The map `H/(H ∩ K) → G/K` of coset spaces, for a subgroup `H` of `G`. -/
def subgroupCosetMap {G : Type*} [Group G] (H K : Subgroup G) : H ⧸ K.subgroupOf H → G ⧸ K :=
  Quotient.map' (fun h => (h : G)) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab

/-- **Cosets in an open subgroup**: for an open subgroup `H` of `G`, the map `H/(H ∩ K) → G/K` is an
open embedding. -/
theorem isOpenEmbedding_subgroupCosetMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsOpen (H : Set G)) (K : Subgroup G) :
    IsOpenEmbedding (subgroupCosetMap H K) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quot_lift _ (continuous_quot_mk.comp continuous_subtype_val)) (fun a b => ?_)
    fun W hW => ?_
  · induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    intro hab
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (QuotientGroup.eq.1 hab))
  · have h1 : subgroupCosetMap H K '' W =
        ((↑) : G → G ⧸ K) '' (Subtype.val '' (((↑) : H → H ⧸ K.subgroupOf H) ⁻¹' W)) := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        induction a using QuotientGroup.induction_on with | H a => ?_
        exact ⟨a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨QuotientGroup.mk a, ha, rfl⟩
    rw [h1]
    exact QuotientGroup.isOpenMap_coe _ (hH.isOpenEmbedding_subtypeVal.isOpenMap _
      (hW.preimage QuotientGroup.continuous_mk))

/-- **Counting cosets.** Let `L` be a subgroup of finite index, properly contained in `L₁` and in
`L₂`. Then some function on `G/L` is not the sum of a function on `G/L₁` and one on `G/L₂`. -/
theorem exists_ne_add_of_lt_of_lt {G : Type*} [Group G] {L L₁ L₂ : Subgroup G} [L.FiniteIndex]
    (h₁ : L < L₁) (h₂ : L < L₂) :
    ∃ φ : G ⧸ L → ZMod 2, ∀ (α : G ⧸ L₁ → ZMod 2) (β : G ⧸ L₂ → ZMod 2),
      ¬∀ g : G, φ g = α g + β g := by
  have : L₁.FiniteIndex := Subgroup.finiteIndex_of_le h₁.le
  have : L₂.FiniteIndex := Subgroup.finiteIndex_of_le h₂.le
  have : Fintype (G ⧸ L) := Fintype.ofFinite _
  have : Fintype (G ⧸ L₁) := Fintype.ofFinite _
  have : Fintype (G ⧸ L₂) := Fintype.ofFinite _
  by_contra hcon
  push Not at hcon
  let f : (G ⧸ L₁ → ZMod 2) × (G ⧸ L₂ → ZMod 2) →ₗ[ZMod 2] (G ⧸ L → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subgroup.quotientMapOfLE h₁.le)).coprod
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subgroup.quotientMapOfLE h₂.le))
  have hf : Surjective f := fun φ => by
    obtain ⟨α, β, h⟩ := hcon φ
    refine ⟨(α, β), funext fun q => ?_⟩
    induction q using QuotientGroup.induction_on with | H g => exact (h g).symm
  have hk : f (fun _ => 1, fun _ => 1) = 0 := funext fun q => by
    change (1 : ZMod 2) + 1 = 0
    decide
  have h3 : finrank (ZMod 2) (G ⧸ L → ZMod 2) <
      finrank (ZMod 2) ((G ⧸ L₁ → ZMod 2) × (G ⧸ L₂ → ZMod 2)) := by
    have h4 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hf, finrank_top] at h4
    have : 0 < finrank (ZMod 2) f.ker := by
      rw [finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨_, hk⟩, fun h => ?_⟩
      have := congrFun (congrArg (fun z : f.ker => z.1.1) h) ((1 : G) : G ⧸ L₁)
      exact one_ne_zero this
    omega
  rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at h3
  have key : ∀ {L' : Subgroup G}, L < L' → 2 * L'.index ≤ L.index := fun {L'} h => by
    rw [← Subgroup.relIndex_mul_index h.le]
    refine Nat.mul_le_mul_right _ ?_
    have h5 : L.relIndex L' ≠ 0 := fun h0 => (Subgroup.FiniteIndex.index_ne_zero (H := L)) (by
      rw [← Subgroup.relIndex_mul_index h.le, h0, zero_mul])
    have h6 : L.relIndex L' ≠ 1 := fun h7 => h.not_ge (Subgroup.relIndex_eq_one.1 h7)
    omega
  have := key h₁
  have := key h₂
  change L.index < L₁.index + L₂.index at h3
  omega

/-- **Locally constant functions on the intersection of two closed sets.** If all principal
`A`-bundles over `M` are trivial, then a locally constant function `φ` on the intersection of two
closed sets that cover `M` is the difference of locally constant functions on these sets. -/
theorem Cech.TrivialTorsorsOn.exists_sub_eq {A : Type*} [AddCommGroup A] {M : Type*}
    [TopologicalSpace M] (hT : TrivialTorsorsOn A (univ : Set M)) {F₁ F₂ : Set M}
    (h₁ : IsClosed F₁) (h₂ : IsClosed F₂) (hu : F₁ ∪ F₂ = univ) {φ : M → A}
    (hφ : ∀ x ∈ F₁ ∩ F₂, ∀ᶠ y in 𝓝[F₁ ∩ F₂] x, φ y = φ x) :
    ∃ m₁ m₂ : M → A, (∀ x ∈ F₁, ∀ᶠ y in 𝓝[F₁] x, m₁ y = m₁ x) ∧
      (∀ x ∈ F₂, ∀ᶠ y in 𝓝[F₂] x, m₂ y = m₂ x) ∧ ∀ x ∈ F₁ ∩ F₂, φ x = m₂ x - m₁ x := by
  classical
  let t : M → M → A := fun x z => if x ∈ F₁ ∩ F₂ then (if z ∈ F₁ then φ x else 0) else 0
  have hV := (h₁.inter h₂).isOpen_compl
  have ht : IsTorsorData univ t := fun x _ => by
    by_cases hx : x ∈ F₁ ∩ F₂
    · filter_upwards [eventually_nhdsWithin_iff.1 (hφ x hx)] with y hy
      by_cases hyV : y ∈ F₁ ∩ F₂
      · refine .of_forall fun z => ?_
        simp only [t, ite_eq_left hx, ite_eq_left hyV, hy hyV, sub_self]
      · have h3 : ∀ᶠ z in 𝓝 y, z ∈ F₁ ↔ y ∈ F₁ := by
          by_cases h4 : y ∈ F₁
          · filter_upwards [h₂.isOpen_compl.mem_nhds fun h5 => hyV ⟨h4, h5⟩] with z hz
            exact iff_of_true ((hu.symm.subset (mem_univ z)).resolve_right hz) h4
          · filter_upwards [h₁.isOpen_compl.mem_nhds h4] with z hz
            exact iff_of_false hz h4
        filter_upwards [h3] with z hz
        simp only [t, ite_eq_left hx, ite_eq_right hyV, hz]
    · filter_upwards [hV.mem_nhds hx] with y hy
      refine .of_forall fun z => ?_
      simp only [t, ite_eq_right hx, ite_eq_right (show ¬y ∈ F₁ ∩ F₂ from hy)]
  obtain ⟨m, hm⟩ := hT t ht
  refine ⟨m, fun x => if x ∈ F₁ ∩ F₂ then m x + φ x else m x, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · filter_upwards [(hm x (mem_univ x)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y hy hyF
    simpa only [t, ite_eq_left hyF, ite_eq_left hx, add_right_inj] using hy
  · by_cases hxV : x ∈ F₁ ∩ F₂
    · filter_upwards [(hm x (mem_univ x)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
        (eventually_nhdsWithin_iff.1 (hφ x hxV)).filter_mono nhdsWithin_le_nhds] with y hy hyF h3
      simp only [t, ite_eq_left hxV, ite_eq_left hxV.1] at hy ⊢
      by_cases hyF₁ : y ∈ F₁
      · rw [ite_eq_left hyF₁, add_right_inj] at hy
        rw [ite_eq_left (show y ∈ F₁ ∩ F₂ from ⟨hyF₁, hyF⟩), hy, h3 ⟨hyF₁, hyF⟩]
      · rw [ite_eq_right hyF₁, zero_add] at hy
        rw [ite_eq_right fun h => hyF₁ h.1, hy, add_comm]
    · filter_upwards [(hm x (mem_univ x)).filter_mono nhdsWithin_le_nhds,
        (hV.mem_nhds hxV : _ ∈ 𝓝 x) |> mem_nhdsWithin_of_mem_nhds] with y hy hyV
      simp only [t, ite_eq_right hxV, zero_add] at hy
      rw [ite_eq_right hxV, ite_eq_right (show ¬y ∈ F₁ ∩ F₂ from hyV), hy]
  · simp only [ite_eq_left hx]
    abel

private theorem apply_eq_of_continuous {A Y M : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    [TopologicalSpace M] {S : Set M} {m : M → A} (hm : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, m y = m x)
    {f : Y → M} (hf : Continuous f) (hfS : ∀ y, f y ∈ S) (y z : Y) : m (f y) = m (f z) := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := m ∘ f)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) y z
  exact (tendsto_nhdsWithin_iff.2 ⟨hf.continuousAt, .of_forall hfS⟩).eventually (hm _ (hfS y))

section Paths

variable (G : Type u) [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]

/-- **Paths to points of larger isotropy** in an invariant set `S`: the path `γ` starts at `c`, the
isotropy groups along `γ` contain `G_c`, and the isotropy group `L` at the end is larger. If
`dim G/L = dim G/G_c`, then `L` and `G_c` have the same intersection with the identity
component. -/
structure IsSidePath [TopologicalSpace G] (S : Set M) (c : M) (γ : I → M) : Prop where
  continuous : Continuous γ
  apply_zero : γ 0 = c
  smul_mem : ∀ (g : G) t, g • γ t ∈ S
  le : ∀ t, stabilizer G c ≤ stabilizer G (γ t)
  not_le : ¬stabilizer G (γ 1) ≤ stabilizer G c
  dim : coveringDim (G ⧸ stabilizer G (γ 1)) < coveringDim (G ⧸ stabilizer G c) ∨
    ∀ g ∈ connectedComponent (1 : G), g • γ 1 = γ 1 → g • c = c

variable {G} [TopologicalSpace G] {S : Set M} {c : M} {γ : I → M}

section

variable [IsTopologicalGroup G]

/-- The subgroup generated by the isotropy group at the end of the path and the identity component
is larger than that for the initial point, if the dimensions of the orbits agree. -/
theorem IsSidePath.sup_lt (h : IsSidePath G S c γ)
    (h1 : ∀ g ∈ connectedComponent (1 : G), g • γ 1 = γ 1 → g • c = c) :
    stabilizer G c ⊔ Subgroup.connectedComponentOfOne G <
      stabilizer G (γ 1) ⊔ Subgroup.connectedComponentOfOne G := by
  refine lt_of_le_of_ne (sup_le_sup_right (h.le 1) _) fun he => h.not_le fun g hg => ?_
  have h2 : g ∈ stabilizer G c ⊔ Subgroup.connectedComponentOfOne G :=
    he.symm.le (Subgroup.mem_sup_left hg)
  obtain ⟨k, hk, g₀, hg₀, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h2
  refine mul_mem hk (h1 g₀ hg₀ ?_)
  have := mul_mem (inv_mem (h.le 1 hk)) hg
  rwa [inv_mul_cancel_left] at this

variable [ContinuousSMul G M]

/-- Locally constant functions on `S` are invariant under the isotropy group at the end. -/
theorem IsSidePath.apply_eq (h : IsSidePath G S c γ) {A : Type*} {m : M → A}
    (hm : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, m y = m x) (g : G) {l : G}
    (hl : l ∈ stabilizer G (γ 1) ⊔ Subgroup.connectedComponentOfOne G) :
    m ((g * l) • c) = m (g • c) := by
  have hγ : ∀ g : G, m (g • c) = m (g • γ 1) := fun g => by
    have := apply_eq_of_continuous hm (f := fun t : I => g • γ t)
      (continuous_const.smul h.continuous) (h.smul_mem g) 0 1
    rwa [h.apply_zero] at this
  obtain ⟨k, hk, g₀, hg₀, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hl
  have : ConnectedSpace (connectedComponent (1 : G)) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have h1 := apply_eq_of_continuous hm
    (f := fun g' : connectedComponent (1 : G) => (g * k * g') • c)
    ((continuous_const.mul continuous_subtype_val).smul continuous_const)
    (fun g' => by simpa only [h.apply_zero] using h.smul_mem (g * k * g') 0) ⟨g₀, hg₀⟩
    ⟨1, mem_connectedComponent⟩
  rw [mul_one] at h1
  rw [← mul_assoc, h1, hγ, hγ, mul_smul, mem_stabilizer_iff.1 hk]

end

/-! ### Pullbacks in degree `k` -/

/-- Čech cohomology with coefficients `ℤ₂`. -/
private abbrev CohTwo (X : Type u) [TopologicalSpace X] (k : ℕ) : Type u :=
  Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) k

/-- The pullback of a Čech cohomology class. -/
private abbrev pull {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) (f : C(X, Y))
    (y : CohTwo Y k) : CohTwo X k :=
  (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod 2)) k f.continuous
    (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅))).hom y

private theorem pull_pull {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {k : ℕ} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    (hgf : ∀ x, g (f x) = h x) (y : CohTwo Z k) :
    pull k f (pull k g y) = pull k h y :=
  Cech.cohomologyMap_apply_comp f.continuous g.continuous h.continuous hgf _ _ _ y

private theorem pull_id {X : Type u} [TopologicalSpace X] {k : ℕ} {f : C(X, X)}
    (hf : ∀ x, f x = x) (y : CohTwo X k) : pull k f y = y := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext hf
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_id continuous_id
    (fun _ _ => rfl) (empty_subset _))) y

private theorem pull_const {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (hk : k ≠ 0) {f : C(X, Y)} {b : Y} (hf : ∀ x, f x = b)
    (y : CohTwo Y k) : pull k f y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have := ModuleCat.subsingleton_of_isZero
    (Cech.isZero_cohomology_point (Smith.fieldCoeff.{0, u} (ZMod 2)) k)
  rw [← pull_pull (f := (⟨fun _ => PUnit.unit, continuous_const⟩ : C(X, PUnit.{u + 1})))
    (g := ⟨fun _ => b, continuous_const⟩) (h := f) (fun x => (hf x).symm),
    Subsingleton.elim (pull _ _ y) 0]
  exact map_zero _

/-- The projection `G/K → G/L` for `K ≤ L`. -/
private def cosetProj {K L : Subgroup G} (h : K ≤ L) : C(G ⧸ K, G ⧸ L) :=
  ⟨Subgroup.quotientMapOfLE h, continuous_quot_lift _ continuous_quot_mk⟩

variable [CompactSpace G] [IsTopologicalGroup G] [ContinuousSMul G M]

/-- The orbit map `G/G_c → S`. -/
private def orbitMapTo (hS : ∀ g : G, g • c ∈ S) : C(G ⧸ stabilizer G c, S) where
  toFun q := ⟨ofQuotientStabilizer G c q, by
    induction q using QuotientGroup.induction_on with | H g => exact hS g⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_quot_lift _ ?_) _
    exact continuous_id.smul continuous_const

/-- **Classes on `S` restricted to the orbit of `c` come from the orbit at the end of the path.** -/
private theorem IsSidePath.exists_pull_eq (h : IsSidePath G S c γ)
    (hc : IsClosed (stabilizer G c : Set G)) (hS : ∀ g : G, g • c ∈ S) (k : ℕ)
    (y : CohTwo S k) :
    ∃ z : CohTwo (G ⧸ stabilizer G (γ 1)) k,
      pull k (orbitMapTo hS) y =
        pull k (cosetProj (h.le 1)) z := by
  let f : C(G ⧸ stabilizer G (γ 1), S) := orbitMapTo fun g => h.smul_mem g 1
  refine ⟨pull k f y, ?_⟩
  let f₁ : C(G ⧸ stabilizer G c, S) := f.comp
    (cosetProj (h.le 1))
  refine Eq.trans ?_ (pull_pull (h := f₁) (fun _ => rfl) y).symm
  have : T2Space (G ⧸ stabilizer G c) := by
    have := hc
    infer_instance
  let F : (orbitMapTo hS).Homotopy f₁ :=
    { toFun := fun p => ⟨Quotient.liftOn' p.2 (fun g => g • γ p.1) fun g g' hg => by
        have h1 := h.le p.1 (QuotientGroup.leftRel_apply.1 hg)
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h1
        exact h1.symm, by
          obtain ⟨t, q⟩ := p
          induction q using QuotientGroup.induction_on with | H g => exact h.smul_mem g t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hq : IsOpenQuotientMap (Prod.map id ((↑) : G → G ⧸ stabilizer G c) :
            I × G → I × (G ⧸ stabilizer G c)) :=
          IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
        rw [hq.isQuotientMap.continuous_iff]
        exact continuous_snd.smul (h.continuous.comp continuous_fst)
      map_zero_left := fun q => by
        induction q using QuotientGroup.induction_on with | H g => ?_
        refine Subtype.ext ?_
        change g • γ 0 = g • c
        rw [h.apply_zero]
      map_one_left := fun q => by
        induction q using QuotientGroup.induction_on with | H g => ?_
        rfl }
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Cech.cohomologyMap_eq_of_homotopy .rel (Smith.fieldCoeff.{0, u} (ZMod 2)) k F
      (A := ∅) (B := ∅) (fun _ _ h => h.elim) (empty_subset _) (empty_subset _))) y

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
include hG

omit [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] in
/-- **A class on `G/K` supported in the component of the identity coset**: for closed `K` with
`dim G/K = k`, the inclusion of the component `C` of the identity coset of `G/K` has a retraction
`q`, constant off `C`, and `Ȟᵏ(C; ℤ₂) ≠ 0`. -/
private theorem exists_component_retraction {K : Subgroup G} (hK : IsClosed (K : Set G)) {k : ℕ}
    (hk : ∀ q : G ⧸ K, IsLocallyEuclideanAt q k) :
    ∃ (j : C(Subgroup.connectedComponentOfOne G ⧸
        K.subgroupOf (Subgroup.connectedComponentOfOne G), G ⧸ K))
      (q : C(G ⧸ K, Subgroup.connectedComponentOfOne G ⧸
        K.subgroupOf (Subgroup.connectedComponentOfOne G))),
      (∀ h : Subgroup.connectedComponentOfOne G, j h = ((h : G) : G ⧸ K)) ∧ (∀ x, q (j x) = x) ∧
      (∀ x ∉ range j, q x = ((1 : Subgroup.connectedComponentOfOne G) : _ ⧸ _)) ∧
      Nontrivial (CohTwo (Subgroup.connectedComponentOfOne G ⧸
        K.subgroupOf (Subgroup.connectedComponentOfOne G)) k) := by
  classical
  have := hG.t2Space
  set H := Subgroup.connectedComponentOfOne G
  have hHo : IsOpen (H : Set G) := hG.isOpen_connectedComponent 1
  have : CompactSpace H := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let j₀ := subgroupCosetMap H K
  have hemb : IsOpenEmbedding j₀ := isOpenEmbedding_subgroupCosetMap hHo K
  have hj₀ : Continuous j₀ := hemb.continuous
  have hcl : IsClosed (range j₀) := (isCompact_range hj₀).isClosed
  let q₀ : G ⧸ K → H ⧸ K.subgroupOf H := fun x =>
    if h : x ∈ range j₀ then h.choose else ((1 : H) : _ ⧸ _)
  have hq₀ : ∀ x, q₀ (j₀ x) = x := fun x => by
    have h : j₀ x ∈ range j₀ := ⟨x, rfl⟩
    simp only [q₀, dite_eq_left h]
    exact hemb.injective h.choose_spec
  have hq₁ : ∀ x ∉ range j₀, q₀ x = ((1 : H) : _ ⧸ _) := fun x hx => dite_eq_right hx
  have hqc : Continuous q₀ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range j₀
    · obtain ⟨y, rfl⟩ := hx
      refine hemb.continuousAt_iff.1 ?_
      rw [show q₀ ∘ j₀ = id from funext hq₀]
      exact continuousAt_id
    · refine ContinuousAt.congr (f := fun _ => ((1 : H) : H ⧸ K.subgroupOf H)) continuousAt_const ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy using (hq₁ y hy).symm
  refine ⟨⟨j₀, hj₀⟩, ⟨q₀, hqc⟩, fun h => rfl, hq₀, hq₁, ?_⟩
  have hF : Cech.IsLocallyEuclidean k (H ⧸ K.subgroupOf H) :=
    Cech.isLocallyEuclidean_iff.2 fun x => .of_map hemb (hk _)
  have := hemb.isEmbedding.t2Space
  have : SecondCountableTopology (H ⧸ K.subgroupOf H) :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      fun x => ⟨k, Cech.isLocallyEuclidean_iff.1 hF x⟩).2
  obtain ⟨V, hV, -⟩ := hF ((1 : H) : H ⧸ K.subgroupOf H)
  have h := Cech.nontrivial_cohomology_zmod_two_of_isProperMap k hF (C := H ⧸ K.subgroupOf H)
    isProperMap_id hV hV.1.isOpenEmbedding_subtypeVal (by simp)
  exact (Equiv.ofBijective _ (Cech.bijective_cohomologyMap_coe_onePoint
    (X := H ⧸ K.subgroupOf H) (Smith.fieldCoeff.{0, u} (ZMod 2)) k)).symm.nontrivial

private theorem false_of_dim_lt {S₁ S₂ : Set M} {γ₁ γ₂ : I → M} (h₁ : IsSidePath G S₁ c γ₁)
    (h₂ : IsSidePath G S₂ c γ₂) (hc : ∀ x : M, IsClosed (stabilizer G x : Set G))
    (hS₁ : ∀ g : G, g • c ∈ S₁) (hS₂ : ∀ g : G, g • c ∈ S₂) {k : ℕ}
    (hk : coveringDim (G ⧸ stabilizer G c) = k)
    (hsum : ∀ u : CohTwo (G ⧸ stabilizer G c) k, ∃ y₁ y₂,
      u = pull k (orbitMapTo hS₁) y₁ + pull k (orbitMapTo hS₂) y₂)
    (hdim : coveringDim (G ⧸ stabilizer G (γ₂ 1)) < k) : False := by
  have := hG.t2Space
  obtain ⟨k', hk', hloc⟩ := exists_coveringDim_quotient_eq hG (hc c)
  obtain rfl : k' = k := by exact_mod_cast hk'.symm.trans hk
  -- classes on a side whose last orbit has smaller dimension vanish on the orbit of `c`
  have key : ∀ {S : Set M} {γ : I → M} (h : IsSidePath G S c γ) (hS : ∀ g : G, g • c ∈ S),
      coveringDim (G ⧸ stabilizer G (γ 1)) < k' → k' ≠ 0 ∧ ∀ y, pull k' (orbitMapTo hS) y = 0 := by
    intro S γ h hS hlt
    obtain ⟨b, hb, -⟩ := exists_coveringDim_quotient_eq hG (hc (γ 1))
    rw [hb] at hlt
    have hbk : b < k' := by exact_mod_cast hlt
    refine ⟨by omega, fun y => ?_⟩
    obtain ⟨z, hz⟩ := h.exists_pull_eq (hc c) hS k' y
    have : T2Space (G ⧸ stabilizer G (γ 1)) := by
      have := hc (γ 1)
      infer_instance
    have := Cech.subsingleton_cohomology_of_coveringDimLE
      (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hb.le)) ∅
      (Smith.fieldCoeff.{0, u} (ZMod 2)) hbk
    rw [hz, Subsingleton.elim z 0]
    exact map_zero _
  obtain ⟨hk0, hz₂⟩ := key h₂ hS₂ hdim
  obtain ⟨j, q, hj, hqj, hq, hnt⟩ := exists_component_retraction hG (hc c) hloc
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : CohTwo (Subgroup.connectedComponentOfOne G ⧸
        (stabilizer G c).subgroupOf (Subgroup.connectedComponentOfOne G)) k')
  have hju : pull k' j (pull k' q u₀) = u₀ := by
    rw [pull_pull (h := ContinuousMap.id _) hqj]
    exact pull_id (fun _ => rfl) _
  obtain ⟨y₁, y₂, hy⟩ := hsum (pull k' q u₀)
  rw [hz₂, add_zero] at hy
  rcases h₁.dim with hlt | hcomp
  · rw [(key h₁ hS₁ (hk ▸ hlt)).2] at hy
    refine hu₀ ?_
    rw [← hju, hy]
    exact map_zero _
  · obtain ⟨l, hl, hlc⟩ := IsConcreteLE.not_le_iff_exists.1 h₁.not_le
    -- the components of the cosets of `1` and of `l` have the same image in the last orbit
    let θ : C(Subgroup.connectedComponentOfOne G ⧸
        (stabilizer G c).subgroupOf (Subgroup.connectedComponentOfOne G), G ⧸ stabilizer G c) :=
      ⟨Quotient.map' (fun h => (h : G) * l) fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        have h3 : ((a⁻¹ * b : Subgroup.connectedComponentOfOne G) : G) ∈ stabilizer G c := hab
        have h4 : ((a : G) * l)⁻¹ * (b * l) = l⁻¹ * (a⁻¹ * b : Subgroup.connectedComponentOfOne G) *
            l⁻¹⁻¹ := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [h4]
        have hn : (Subgroup.connectedComponentOfOne G).Normal := inferInstance
        refine hcomp _ (hn.conj_mem _ (a⁻¹ * b).2 _) ?_
        rw [inv_inv]
        exact mul_mem (mul_mem (inv_mem hl) (h₁.le 1 h3)) hl,
      continuous_quot_lift _ (continuous_quot_mk.comp
        (continuous_subtype_val.mul continuous_const))⟩
    have hθq : ∀ x, q (θ x) = ((1 : Subgroup.connectedComponentOfOne G) : _ ⧸ _) := fun x => by
      induction x using QuotientGroup.induction_on with | H h => ?_
      refine hq _ ?_
      rintro ⟨y, hy⟩
      induction y using QuotientGroup.induction_on with | H h' => ?_
      rw [hj] at hy
      have h3 : (h' : G)⁻¹ * (h * l) ∈ stabilizer G c := QuotientGroup.eq.1 hy
      have h4 : (h' : G)⁻¹ * h ∈ stabilizer G c := by
        refine hcomp _ (mul_mem (inv_mem h'.2) h.2) ?_
        have := mul_mem (h₁.le 1 h3) (inv_mem hl)
        rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this
      refine hlc ?_
      have := mul_mem (inv_mem h4) h3
      rwa [show ((h' : G)⁻¹ * h)⁻¹ * ((h' : G)⁻¹ * (h * l)) = l by group] at this
    obtain ⟨z, hz⟩ := h₁.exists_pull_eq (hc c) hS₁ k' y₁
    refine hu₀ ?_
    rw [← hju]
    calc pull k' j (pull k' q u₀) = pull k' j (pull k' (cosetProj (h₁.le 1)) z) := by rw [hy, hz]
      _ = pull k' ((cosetProj (h₁.le 1)).comp j) z := pull_pull (fun _ => rfl) z
      _ = pull k' θ (pull k' (cosetProj (h₁.le 1)) z) := by
          refine (pull_pull (fun x => ?_) z).symm
          induction x using QuotientGroup.induction_on with | H h => ?_
          change (((h : G) * l : G) : G ⧸ stabilizer G (γ₁ 1)) = cosetProj (h₁.le 1) (j h)
          rw [hj]
          exact QuotientGroup.eq.2 (by simpa using inv_mem hl)
      _ = pull k' θ (pull k' q u₀) := by rw [hy, hz]
      _ = 0 := by
          rw [pull_pull (h := q.comp θ) fun _ => rfl]
          exact pull_const hk0 hθq _

/-- **Orbits that separate an acyclic manifold.** Let a compact Lie group `G` act on `M` with
trivial mod `2` Čech cohomology, and let `F₁` and `F₂` be closed sets that cover `M`. Suppose that
an equivariant map `ρ : F₁ ∩ F₂ → G/G_c` takes `c` to the identity coset. Then there cannot be
paths from `c` to a point of larger isotropy in the sense of `TopComb.IsSidePath` in both sets. -/
theorem false_of_isSidePath [T2Space M] [ParacompactSpace M]
    (hM : Cech.IsModCohomologyDisk 2 M ∅ 0) {F₁ F₂ : Set M} (hF₁ : IsClosed F₁)
    (hF₂ : IsClosed F₂) (hu : F₁ ∪ F₂ = univ) {γ₁ γ₂ : I → M} (h₁ : IsSidePath G F₁ c γ₁)
    (h₂ : IsSidePath G F₂ c γ₂) {ρ : M → G ⧸ stabilizer G c} (hρ : ContinuousOn ρ (F₁ ∩ F₂))
    (hρc : ∀ g : G, ρ (g • c) = g) : False := by
  have := hG.t2Space
  have hc : ∀ x : M, IsClosed (stabilizer G x : Set G) := fun x =>
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have hS₁ : ∀ g : G, g • c ∈ F₁ := fun g => by simpa only [h₁.apply_zero] using h₁.smul_mem g 0
  have hS₂ : ∀ g : G, g • c ∈ F₂ := fun g => by simpa only [h₂.apply_zero] using h₂.smul_mem g 0
  have hvan : ∀ {X : Type u} [TopologicalSpace X], X ≃ₜ M → ∀ i, i ≠ 0 →
      Subsingleton (CohTwo X i) := fun {X} _ e i hi => by
    have h := hM.of_homeomorph e.symm (B := ∅) rfl i
    rw [ite_eq_right hi, Nat.cast_zero] at h
    exact rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h)
  by_cases hcomp : (∀ g ∈ connectedComponent (1 : G), g • γ₁ 1 = γ₁ 1 → g • c = c) ∧
      ∀ g ∈ connectedComponent (1 : G), g • γ₂ 1 = γ₂ 1 → g • c = c
  · -- both orbits at the ends have the dimension of the orbit of `c`
    set H := Subgroup.connectedComponentOfOne G
    set L := stabilizer G c ⊔ H
    have hLo : IsOpen (L : Set G) :=
      Subgroup.isOpen_mono (le_sup_right : H ≤ L) (hG.isOpen_connectedComponent 1)
    have : L.FiniteIndex := by
      have := QuotientGroup.discreteTopology hLo
      have : Finite (G ⧸ L) := finite_of_compact_of_discrete
      exact Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨φ, hφ⟩ := exists_ne_add_of_lt_of_lt (h₁.sup_lt hcomp.1) (h₂.sup_lt hcomp.2)
    have hT : Cech.TrivialTorsorsOn (ZMod 2) (univ : Set M) := by
      have := hvan (.refl M) 1 one_ne_zero
      exact Cech.trivialTorsorsOn_of_subsingleton_cohomology_one (R := ZMod 2) this
    let ψ : M → ZMod 2 := fun x => φ (cosetProj (le_sup_left : stabilizer G c ≤ L) (ρ x))
    have hψ : ∀ x ∈ F₁ ∩ F₂, ∀ᶠ y in 𝓝[F₁ ∩ F₂] x, ψ y = ψ x := fun x hx => by
      have := QuotientGroup.discreteTopology hLo
      have h3 : ContinuousWithinAt (fun x => cosetProj (le_sup_left : stabilizer G c ≤ L) (ρ x))
          (F₁ ∩ F₂) x := (ContinuousMap.continuous _).continuousAt.comp_continuousWithinAt (hρ x hx)
      filter_upwards [h3.eventually (show
        {cosetProj (le_sup_left : stabilizer G c ≤ L) (ρ x)} ∈ _ from mem_nhds_discrete.2 rfl)]
        with y hy
      exact congrArg φ hy
    obtain ⟨m₁, m₂, hm₁, hm₂, hm⟩ := hT.exists_sub_eq hF₁ hF₂ hu hψ
    refine hφ (fun q => -m₁ (q.out • c)) (fun q => m₂ (q.out • c)) fun g => ?_
    obtain ⟨l₁, hl₁⟩ := QuotientGroup.mk_out_eq_mul (stabilizer G (γ₁ 1) ⊔ H) g
    obtain ⟨l₂, hl₂⟩ := QuotientGroup.mk_out_eq_mul (stabilizer G (γ₂ 1) ⊔ H) g
    have h3 : φ (cosetProj (le_sup_left : stabilizer G c ≤ L) (ρ (g • c))) = _ :=
      hm (g • c) ⟨hS₁ g, hS₂ g⟩
    rw [hρc] at h3
    refine (h3 : φ (g : G ⧸ L) = _).trans ?_
    have h5 := (congrArg (fun x => m₁ (x • c)) hl₁).trans (h₁.apply_eq hm₁ g l₁.2)
    have h6 := (congrArg (fun x => m₂ (x • c)) hl₂).trans (h₂.apply_eq hm₂ g l₂.2)
    exact (sub_eq_neg_add _ _).trans (congrArg₂ (fun a b => -a + b) h5 h6).symm
  · obtain ⟨k, hk, -⟩ := exists_coveringDim_quotient_eq hG (hc c)
    have hsum : ∀ u : CohTwo (G ⧸ stabilizer G c) k, ∃ y₁ y₂,
        u = pull k (orbitMapTo hS₁) y₁ + pull k (orbitMapTo hS₂) y₂ := fun u => by
      let ρ' : C(↥(F₁ ∩ F₂), G ⧸ stabilizer G c) :=
        ⟨(F₁ ∩ F₂).domRestrict ρ, hρ.domRestrict⟩
      let o : C(G ⧸ stabilizer G c, ↥(F₁ ∩ F₂)) := orbitMapTo fun g => ⟨hS₁ g, hS₂ g⟩
      have hex := Cech.exact_prodToInter_unionConnecting (A := (∅ : Set M)) isClosed_empty hF₁ hF₂
        (Smith.fieldCoeff.{0, u} (ZMod 2)) k
      have hz : Subsingleton (CohTwo ↥(F₁ ∪ F₂) (k + 1)) :=
        hvan ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ M)) _ k.succ_ne_zero
      obtain ⟨⟨a, b⟩, hab⟩ := (hex (pull k ρ' u)).1 (hz.elim _ _)
      have hab' : pull k ⟨inclusion inter_subset_left, continuous_inclusion _⟩ a +
          -pull k ⟨inclusion inter_subset_right, continuous_inclusion _⟩ b = pull k ρ' u := hab
      refine ⟨a, -b, ?_⟩
      calc u = pull k o (pull k ρ' u) := by
            rw [pull_pull (h := ContinuousMap.id _), pull_id fun _ => rfl]
            intro x
            induction x using QuotientGroup.induction_on with | H g => exact hρc g
        _ = pull k o (pull k ⟨inclusion inter_subset_left, continuous_inclusion _⟩ a) +
            pull k o (-pull k ⟨inclusion inter_subset_right, continuous_inclusion _⟩ b) := by
          rw [← hab']
          exact map_add _ _ _
        _ = pull k (orbitMapTo hS₁) a + pull k (orbitMapTo hS₂) (-b) := by
          congr 1
          · exact pull_pull (fun _ => rfl) a
          · refine (map_neg _ _).trans (Eq.trans ?_ (map_neg _ _).symm)
            exact congrArg _ (pull_pull (fun _ => rfl) b)
    rcases h₁.dim, h₂.dim with ⟨h3 | h3, h4 | h4⟩
    · exact false_of_dim_lt hG h₁ h₂ hc hS₁ hS₂ hk hsum (hk ▸ h4)
    · exact false_of_dim_lt hG h₂ h₁ hc hS₂ hS₁ hk
        (fun u => (hsum u).elim fun y₁ ⟨y₂, h⟩ => ⟨y₂, y₁, h.trans (add_comm _ _)⟩) (hk ▸ h3)
    · exact false_of_dim_lt hG h₁ h₂ hc hS₁ hS₂ hk hsum (hk ▸ h4)
    · exact hcomp ⟨h3, h4⟩

end Paths

end TopComb

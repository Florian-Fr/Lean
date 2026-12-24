module

public import TopComb.TransformationGroups.VectorBundle.Equivariant
public import TopComb.TransformationGroups.InductionFormulas
public import TopComb.TransformationGroups.FreeActionBundle
public import Mathlib.CategoryTheory.Equivalence

/-!
# Equivariant vector bundles over twisted products

Let `H` be a subgroup of the topological group `G` such that `G → G/H` has a local section, for
instance a closed subgroup of a compact Lie group (`hasLocalSection_of_lieGroup`), and let `S` be an
`H`-space. A `G`-vector bundle over `G ×_H S` restricts to an `H`-vector bundle over
`S = {[e, s]}`. This is an equivalence of categories
(`EquivariantVectorBundle.restrictFiberEquivalence`); an inverse sends
`E → S` to `G ×_H E → G ×_H S` (`EquivariantVectorBundle.induce`,
`EquivariantVectorBundle.induceHomeomorph`). This is T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), Proposition I.(9.2).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction

namespace TopComb

universe u v w t

open LinearBundle TwistedProduct

/-! ### Local sections -/

section LocalSection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

/-- If `G → G/H` has a local section at `eH`, it has one at every point. -/
theorem TwistedProduct.HasLocalSection.exists_section (hs : HasLocalSection H) (q : G ⧸ H) :
    ∃ U : Set (G ⧸ H), IsOpen U ∧ q ∈ U ∧
      ∃ σ : G ⧸ H → G, ContinuousOn σ U ∧ ∀ u ∈ U, ((σ u : G) : G ⧸ H) = u := by
  obtain ⟨U, hU, h1, s, hsc, hsU⟩ := hs
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨(g⁻¹ • ·) ⁻¹' U, hU.preimage (continuous_const_smul _), ?_, fun u => g * s (g⁻¹ • u), ?_,
    fun u hu => ?_⟩
  · change g⁻¹ • ((g : G) : G ⧸ H) ∈ U
    rwa [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]
  · exact continuousOn_const.mul (hsc.comp (continuous_const_smul _).continuousOn fun u hu => hu)
  · change ((g * s (g⁻¹ • u) : G) : G ⧸ H) = u
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hsU _ hu, smul_inv_smul]

omit [IsTopologicalGroup G] in
open scoped Manifold ContDiff in
/-- For a closed subgroup `H` of a compact Lie group `G`, the projection `G → G/H` has a local
section. -/
theorem hasLocalSection_of_lieGroup {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
    [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G] [T2Space G] [I.Boundaryless]
    (hH : IsClosed (H : Set G)) : HasLocalSection H := by
  classical
  obtain ⟨U, hU, h1, σ, hσ, hσU⟩ :=
    exists_localSection_of_lieGroup I H hH ((1 : G) : G ⧸ H)
  refine ⟨U, hU, h1, fun q => if h : q ∈ U then σ ⟨q, h⟩ else 1, ?_, fun u hu => by simp [hu, hσU]⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact hσ.congr fun u => by simp

/-! ### The retraction onto a fibre defined by a local section -/

variable {A : Type*} [MulAction H A]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem TwistedProduct.mk_right_injective (g : G) :
    Injective fun a : A => (mk g a : TwistedProduct H A) := fun a a' h => by
  obtain ⟨k, hk, ha⟩ := mk_eq_mk_iff.1 h
  have : k = 1 := by
    apply Subtype.ext
    simpa using hk.symm
  simpa [this] using ha

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem TwistedProduct.exists_eq_mk (z : TwistedProduct H A) {g : G}
    (hg : ((g : G) : G ⧸ H) = twistedProj z) : ∃ a, mk g a = z := by
  obtain ⟨g', a, rfl⟩ := mk_surjective z
  rw [twistedProj_mk, QuotientGroup.eq] at hg
  refine ⟨(⟨_, hg⟩ : H) • a, ?_⟩
  rw [← mk_mul_smul]
  simp

/-- The coordinate `a` of `z = [g, a]` for a prescribed representative `g` of the coset of `z`. -/
def TwistedProduct.coordinate (g : G) (z : TwistedProduct H A) : A := by
  classical
  exact if h : ((g : G) : G ⧸ H) = twistedProj z then (exists_eq_mk z h).choose else
    (mk_surjective z).choose_spec.choose

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem TwistedProduct.mk_coordinate {g : G} {z : TwistedProduct H A}
    (h : ((g : G) : G ⧸ H) = twistedProj z) : mk g (coordinate g z) = z := by
  rw [coordinate, dite_eq_left h]
  exact (exists_eq_mk z h).choose_spec

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem TwistedProduct.coordinate_mk {g g' : G} {h : H} (hg : g * h = g') (a : A) :
    coordinate g (mk g' a : TwistedProduct H A) = h • a := by
  subst hg
  apply mk_right_injective (H := H) g
  change mk g (coordinate g _) = mk g _
  rw [mk_coordinate (by simp), mk_mul_smul]

/-- The coordinate with respect to a local section is continuous. -/
theorem TwistedProduct.continuousOn_coordinate [TopologicalSpace A] [ContinuousSMul H A]
    {U : Set (G ⧸ H)} (hU : IsOpen U) {σ : G ⧸ H → G} (hσ : ContinuousOn σ U)
    (hσU : ∀ u ∈ U, ((σ u : G) : G ⧸ H) = u) :
    ContinuousOn (fun z : TwistedProduct H A => coordinate (σ (twistedProj z)) z)
      (twistedProj ⁻¹' U) := by
  rw [(isOpenQuotientMap_mk' (H := H) (A := A)).isQuotientMap.continuousOn_isOpen_iff
    (hU.preimage continuous_twistedProj), continuousOn_iff_continuous_domRestrict]
  let P : Set (G × A) := mk' ⁻¹' (twistedProj ⁻¹' U : Set (TwistedProduct H A))
  have hP : ∀ p : P, ((p.1.1 : G) : G ⧸ H) ∈ U := fun p => by
    have h : (twistedProj (mk p.1.1 p.1.2 : TwistedProduct H A) : G ⧸ H) ∈ U := p.2
    rwa [twistedProj_mk] at h
  have hmem : ∀ p : P, (σ (p.1.1 : G ⧸ H))⁻¹ * p.1.1 ∈ H := fun p => by
    rw [← QuotientGroup.eq, hσU _ (hP p)]
  have hc : Continuous fun p : P => (⟨_, hmem p⟩ : H) • p.1.2 := by
    refine Continuous.smul (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_subtype_val)
    exact (hσ.comp_continuous (QuotientGroup.continuous_mk.comp
      (continuous_fst.comp continuous_subtype_val)) hP).inv.mul
      (continuous_fst.comp continuous_subtype_val)
  refine hc.congr fun p => ?_
  change _ = coordinate (σ (twistedProj (mk p.1.1 p.1.2))) (mk p.1.1 p.1.2)
  rw [twistedProj_mk]
  exact (coordinate_mk (by simp) _).symm

end LocalSection

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} {S : Type u} [TopologicalSpace S]
  [MulAction H S] [ContinuousSMul H S]

/-! ### Restriction to the fibre over `eH` -/

variable (𝕜 H S) in
/-- The restriction of `G`-vector bundles over `G ×_H S` to `H`-vector bundles over the
`H`-subspace `S = {[e, s]}` of `G ×_H S`. -/
def restrictFiberFunctor : EquivariantVectorBundle.{u, v, w, u} 𝕜 G (TwistedProduct H S) ⥤
    EquivariantVectorBundle.{u, v, w, u} 𝕜 H S :=
  pullbackFunctor H.subtype continuous_subtype_val ⟨fun s => mk 1 s, continuous_mk_one⟩ mk_one_smul

/-- The restriction `p_S` of a `G`-vector bundle `p` over `G ×_H S` to `S`. -/
abbrev restrictFiber (E : EquivariantVectorBundle.{u, v, w, u} 𝕜 G (TwistedProduct H S)) :
    EquivariantVectorBundle.{u, v, w, u} 𝕜 H S :=
  (restrictFiberFunctor 𝕜 H S).obj E

section Restrict

variable (E F : EquivariantVectorBundle.{u, v, w, u} 𝕜 G (TwistedProduct H S))

/-- The inclusion of the total space of `p_S` in the total space of `p`. -/
def restrictFiberTo (e : E.restrictFiber.Total) : E.Total :=
  E.pullbackTo H.subtype continuous_subtype_val ⟨fun s => mk 1 s, continuous_mk_one⟩ mk_one_smul e

theorem proj_restrictFiberTo (e : E.restrictFiber.Total) :
    (E.restrictFiberTo e).proj = mk 1 e.proj :=
  rfl

theorem restrictFiberTo_mk (s : S) (v : E.Fiber (mk 1 s)) :
    E.restrictFiberTo ⟨s, v⟩ = ⟨mk 1 s, v⟩ :=
  rfl

theorem restrictFiberTo_smul (h : H) (e : E.restrictFiber.Total) :
    E.restrictFiberTo (h • e) = (h : G) • E.restrictFiberTo e :=
  E.pullbackTo_smul H.subtype continuous_subtype_val ⟨fun s => mk 1 s, continuous_mk_one⟩
    mk_one_smul h e

theorem continuous_restrictFiberTo : Continuous E.restrictFiberTo :=
  E.continuous_pullbackTo H.subtype continuous_subtype_val ⟨fun s => mk 1 s, continuous_mk_one⟩
    mk_one_smul

/-- The point of `p_S` defined by a point of `p` over `[e, s]`. -/
def toRestrictFiber (s : S) (e : E.Total) (h : e.proj = mk 1 s) : E.restrictFiber.Total :=
  E.toPullback H.subtype continuous_subtype_val ⟨fun s => mk 1 s, continuous_mk_one⟩ mk_one_smul
    s e h

@[simp]
theorem restrictFiberTo_toRestrictFiber (s : S) (e : E.Total) (h : e.proj = mk 1 s) :
    E.restrictFiberTo (E.toRestrictFiber s e h) = e :=
  E.pullbackTo_toPullback H.subtype continuous_subtype_val ⟨fun s => mk 1 s, continuous_mk_one⟩
    mk_one_smul s e h

theorem proj_toRestrictFiber (s : S) (e : E.Total) (h : e.proj = mk 1 s) :
    (E.toRestrictFiber s e h).proj = s :=
  rfl

variable {E F} in
theorem restrictFiber_ext {e e' : E.restrictFiber.Total}
    (h : E.restrictFiberTo e = E.restrictFiberTo e') : e = e' :=
  pullback_ext continuous_subtype_val mk_one_smul
    (mk_one_injective (H := H) (congrArg TotalSpace.proj h)) h

variable {E F}

variable (E) in
theorem continuous_restrictFiber_iff {Z : Type*} [TopologicalSpace Z]
    {T : Z → E.restrictFiber.Total} :
    Continuous T ↔ Continuous (fun z => (T z).proj) ∧ Continuous fun z => E.restrictFiberTo (T z) :=
  continuous_pullback_iff continuous_subtype_val mk_one_smul

theorem restrictFiberTo_total_map (a : E ⟶ F) (e : E.restrictFiber.Total) :
    F.restrictFiberTo (total ((restrictFiberFunctor 𝕜 H S).map a) e) =
      total a (E.restrictFiberTo e) :=
  rfl

variable (ψ : E.restrictFiber ⟶ F.restrictFiber)

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
theorem inv_smul_proj {g : G} {s : S} {e : E.Total} (h : e.proj = mk g s) :
    (g⁻¹ • e).proj = mk 1 s := by
  rw [proj_smul, h, smul_mk, inv_mul_cancel]

/-- The value `g ψ(g⁻¹ e)` of the extension of `ψ : p_S → q_S` at a point `e` over `[g, s]`. -/
def extendAt (g : G) (s : S) (e : E.Total) (h : e.proj = mk g s) : F.Total :=
  g • F.restrictFiberTo (total ψ (E.toRestrictFiber s (g⁻¹ • e) (inv_smul_proj h)))

theorem extendAt_eq {g g' : G} {s s' : S} {e : E.Total} (h : e.proj = mk g s)
    (h' : e.proj = mk g' s') : extendAt ψ g s e h = extendAt ψ g' s' e h' := by
  obtain ⟨k, rfl, rfl⟩ := mk_eq_mk_iff.1 (h.symm.trans h')
  have h1 : E.toRestrictFiber (k • s') (g⁻¹ • e) (inv_smul_proj h) =
      k • E.toRestrictFiber s' ((g * k)⁻¹ • e) (inv_smul_proj h') := by
    apply restrictFiber_ext
    rw [restrictFiberTo_smul, restrictFiberTo_toRestrictFiber, restrictFiberTo_toRestrictFiber,
      smul_smul, mul_inv_rev, mul_inv_cancel_left]
  rw [extendAt, extendAt, h1, total_smul, restrictFiberTo_smul, smul_smul]

/-- The extension of `ψ : p_S → q_S` to a map `p → q`, on total spaces. -/
def extendTotal (e : E.Total) : F.Total :=
  extendAt ψ (mk_surjective e.proj).choose (mk_surjective e.proj).choose_spec.choose e
    (mk_surjective e.proj).choose_spec.choose_spec.symm

theorem extendTotal_eq {g : G} {s : S} {e : E.Total} (h : e.proj = mk g s) :
    extendTotal ψ e = extendAt ψ g s e h :=
  extendAt_eq ψ _ _

theorem extendTotal_smul (g : G) (e : E.Total) :
    extendTotal ψ (g • e) = g • extendTotal ψ e := by
  obtain ⟨g', s, h⟩ := mk_surjective e.proj
  have h' : (g • e).proj = mk (g * g') s := by rw [proj_smul, ← h, smul_mk]
  rw [extendTotal_eq ψ h.symm, extendTotal_eq ψ h', extendAt, extendAt, mul_smul]
  refine congrArg (fun e => g • g' • F.restrictFiberTo e) ?_
  refine congrArg (total ψ) (restrictFiber_ext ?_)
  rw [restrictFiberTo_toRestrictFiber, restrictFiberTo_toRestrictFiber, mul_inv_rev, mul_smul,
    inv_smul_smul]

theorem linearAt_extendTotal (z : TwistedProduct H S) : LinearAt 𝕜 (extendTotal ψ) z z := by
  obtain ⟨g, s, rfl⟩ := mk_surjective z
  obtain ⟨L₁, hL₁⟩ := (E.linearEquivAt_smul_of_eq (g := g⁻¹) (x := mk g s) (y := mk 1 s)
    (by rw [smul_mk, inv_mul_cancel])).linearAt
  obtain ⟨L₂, hL₂⟩ := (F.linearEquivAt_smul_of_eq (g := g) (x := mk 1 s) (y := mk g s)
    (by rw [smul_mk, mul_one])).linearAt
  refine ⟨L₂ ∘ₗ fiberMap ψ s ∘ₗ L₁, fun v => ?_⟩
  rw [extendTotal_eq ψ (g := g) (s := s) rfl, extendAt]
  have h1 : E.toRestrictFiber s (g⁻¹ • (⟨mk g s, v⟩ : E.Total)) (inv_smul_proj rfl) =
      ⟨s, L₁ v⟩ := restrictFiber_ext (by
    rw [restrictFiberTo_toRestrictFiber]
    exact hL₁ v)
  rw [h1]
  exact hL₂ _

theorem continuous_extendTotal (hs : HasLocalSection H) : Continuous (extendTotal ψ) := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨U, hU, he, σ, hσ, hσU⟩ := hs.exists_section (TwistedProduct.twistedProj e.proj)
  let P : Set E.Total := (fun e => TwistedProduct.twistedProj e.proj) ⁻¹' U
  have hproj : Continuous fun e : E.Total => (TwistedProduct.twistedProj e.proj : G ⧸ H) :=
    TwistedProduct.continuous_twistedProj.comp E.continuous_proj
  have hP : IsOpen P := hU.preimage hproj
  refine ContinuousOn.continuousAt ?_ (hP.mem_nhds he)
  rw [continuousOn_iff_continuous_domRestrict]
  let g : P → G := fun p => σ (TwistedProduct.twistedProj p.1.proj)
  have hg : Continuous g := hσ.comp_continuous (hproj.comp continuous_subtype_val) fun p => p.2
  let s : P → S := fun p => coordinate (g p) p.1.proj
  have hsc : Continuous s := (continuousOn_coordinate hU hσ hσU).comp_continuous
    (E.continuous_proj.comp continuous_subtype_val) fun p => p.2
  have hgs : ∀ p : P, p.1.proj = mk (g p) (s p) := fun p => (mk_coordinate (hσU _ p.2)).symm
  have h1 : Continuous fun p : P =>
      E.toRestrictFiber (s p) ((g p)⁻¹ • p.1) (inv_smul_proj (hgs p)) := by
    refine (continuous_restrictFiber_iff _).2 ⟨hsc, ?_⟩
    exact (hg.inv.smul continuous_subtype_val).congr fun p =>
      (E.restrictFiberTo_toRestrictFiber _ _ _).symm
  exact (hg.smul (F.continuous_restrictFiberTo.comp ((continuous_total ψ).comp h1))).congr
    fun p => (extendTotal_eq ψ (hgs p)).symm

end Restrict

theorem faithful_restrictFiberFunctor : (restrictFiberFunctor.{u, v, w} 𝕜 H S).Faithful where
  map_injective {E F a b} hab := by
    ext1 e
    obtain ⟨g, s, h⟩ := mk_surjective e.proj
    have h1 : total a (g⁻¹ • e) = total b (g⁻¹ • e) := by
      have := congrArg (fun c => F.restrictFiberTo
        (total c (E.toRestrictFiber s (g⁻¹ • e) (inv_smul_proj h.symm)))) hab
      simpa only [restrictFiberTo_total_map, restrictFiberTo_toRestrictFiber] using this
    rw [total_smul, total_smul] at h1
    exact MulAction.injective g⁻¹ h1

theorem full_restrictFiberFunctor (hs : HasLocalSection H) :
    (restrictFiberFunctor.{u, v, w} 𝕜 H S).Full where
  map_surjective {E F} ψ := by
    refine ⟨homMk (extendTotal ψ) (continuous_extendTotal ψ hs) (linearAt_extendTotal ψ)
      (extendTotal_smul ψ), ?_⟩
    ext1 e
    apply restrictFiber_ext
    rw [restrictFiberTo_total_map, total_homMk, extendTotal_eq ψ (E.proj_restrictFiberTo e),
      extendAt, one_smul]
    congr 2
    apply restrictFiber_ext
    rw [restrictFiberTo_toRestrictFiber, inv_one, one_smul]

/-! ### Induced bundles -/

section Induce

variable (E : EquivariantVectorBundle.{u, v, w, u} 𝕜 H S)

/-- A chosen representative `(g, s)` of a point `[g, s]` of `G ×_H S`. -/
def representative (z : TwistedProduct H S) : G × S :=
  ((mk_surjective z).choose, (mk_surjective z).choose_spec.choose)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace S] [ContinuousSMul H S] in
theorem mk_representative (z : TwistedProduct H S) :
    mk (representative z).1 (representative z).2 = z :=
  (mk_surjective z).choose_spec.choose_spec

/-- The fibre of `G ×_H E → G ×_H S` over `[g, s]`, for the chosen representative: `E_s`. -/
abbrev InduceFiber (z : TwistedProduct H S) : Type v :=
  E.Fiber (representative z).2

/-- The map from the family of the `InduceFiber z` to `G ×_H E`. -/
def induceTotal (e : LinearBundle.Total E.InduceFiber) : TwistedProduct H E.Total :=
  mk (representative e.proj).1 ⟨(representative e.proj).2, e.2⟩

/-- The projection `G ×_H p : G ×_H E → G ×_H S`. -/
def induceProj : TwistedProduct H E.Total → TwistedProduct H S :=
  map (fun e => e.proj) E.proj_smul

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
@[simp]
theorem induceProj_mk (g : G) (e : E.Total) : E.induceProj (mk g e) = mk g e.proj :=
  map_mk _ _ g e

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
theorem continuous_induceProj : Continuous E.induceProj :=
  continuous_map E.continuous_proj

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
@[simp]
theorem induceProj_induceTotal (e : LinearBundle.Total E.InduceFiber) :
    E.induceProj (E.induceTotal e) = e.proj := by
  rw [induceTotal, induceProj_mk, mk_representative]

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
/-- The fibre of `G ×_H E` over `z = [g, s]` is `E_s`, for every representative `(g, s)` of `z`. -/
theorem exists_induceFiber {z : TwistedProduct H S} {g : G} {s : S} (h : mk g s = z) :
    ∃ L : E.Fiber s ≃ₗ[𝕜] E.InduceFiber z, ∀ v, E.induceTotal ⟨z, L v⟩ = mk g ⟨s, v⟩ := by
  obtain ⟨k, hk, hs⟩ := mk_eq_mk_iff.1 (h.trans (mk_representative z).symm)
  obtain ⟨L, hL⟩ := E.linearEquivAt_smul_of_eq (g := k⁻¹) (x := s) (y := (representative z).2)
    (by rw [hs, inv_smul_smul])
  refine ⟨L, fun v => ?_⟩
  rw [induceTotal, ← hL, hk, mk_mul_smul, smul_inv_smul]

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
theorem bijective_induceTotal : Bijective E.induceTotal := by
  constructor
  · intro e e' h
    have hz := congrArg E.induceProj h
    rw [induceProj_induceTotal, induceProj_induceTotal] at hz
    obtain ⟨z, v⟩ := e
    obtain ⟨z', v'⟩ := e'
    obtain rfl : z = z' := hz
    have : (⟨_, v⟩ : E.Total) = ⟨_, v'⟩ := mk_right_injective (H := H) _ h
    exact congrArg (TotalSpace.mk z)
      (TotalSpace.mk_injective (F := Unit) (representative z).2 this)
  · intro w
    obtain ⟨g, ⟨s, v⟩, rfl⟩ := mk_surjective w
    obtain ⟨L, hL⟩ := E.exists_induceFiber (g := g) (s := s) rfl
    exact ⟨⟨_, L v⟩, hL v⟩

/-- The family of the `InduceFiber z` is `G ×_H E`. -/
def induceEquiv : LinearBundle.Total E.InduceFiber ≃ TwistedProduct H E.Total :=
  .ofBijective _ E.bijective_induceTotal

/-- The topology of `G ×_H E` on the total space of the family. -/
abbrev induceTopology : TopologicalSpace (LinearBundle.Total E.InduceFiber) :=
  .induced E.induceTotal inferInstance

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
theorem induceEquiv_symm_mk {g : G} {s : S} {z : TwistedProduct H S} (h : mk g s = z)
    (v : E.Fiber s) : (E.induceEquiv.symm (mk g ⟨s, v⟩)).proj = z := by
  have := E.induceProj_induceTotal (E.induceEquiv.symm (mk g ⟨s, v⟩))
  rw [← this]
  change E.induceProj (E.induceEquiv (E.induceEquiv.symm _)) = z
  rw [Equiv.apply_symm_apply, induceProj_mk, h]

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [ContinuousSMul H S] in
theorem linearEquivAt_induceEquiv_symm {g : G} {s : S} {z : TwistedProduct H S}
    (h : mk g s = z) :
    LinearEquivAt 𝕜 (fun e : E.Total => E.induceEquiv.symm (mk g e)) s z := by
  obtain ⟨L, hL⟩ := E.exists_induceFiber h
  exact ⟨L, fun v => E.induceEquiv.symm_apply_eq.2 (hL v).symm⟩

theorem induce_trivialization (hs : HasLocalSection H) (z : TwistedProduct H S) :
    letI := E.induceTopology
    ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit E.InduceFiber)), z ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, IsLinearMap 𝕜 fun v : E.InduceFiber y => (e ⟨y, v⟩).2 := by
  let _ := E.induceTopology
  have hind : IsInducing E.induceTotal := ⟨rfl⟩
  have hπ : Continuous (π Unit E.InduceFiber) :=
    (E.continuous_induceProj.comp hind.continuous).congr E.induceProj_induceTotal
  obtain ⟨U, hU, hz, σ, hσ, hσU⟩ := hs.exists_section (TwistedProduct.twistedProj z)
  let τ : TwistedProduct H S → G := fun z => σ (TwistedProduct.twistedProj z)
  let V : Set (TwistedProduct H S) := TwistedProduct.twistedProj ⁻¹' U
  have hV : IsOpen V := hU.preimage TwistedProduct.continuous_twistedProj
  have hτ : ContinuousOn τ V :=
    hσ.comp TwistedProduct.continuous_twistedProj.continuousOn fun z hz => hz
  have hq : ∀ e : LinearBundle.Total E.InduceFiber,
      (TwistedProduct.twistedProj (E.induceTotal e) : G ⧸ H) =
        TwistedProduct.twistedProj e.proj := fun e => by
    conv_rhs => rw [← mk_representative e.proj]
    rw [induceTotal, TwistedProduct.twistedProj_mk, TwistedProduct.twistedProj_mk]
  refine TopVectorBundle.exists_trivialization_of_model hπ E.toTopVectorBundle hV
    (r := fun z => coordinate (τ z) z) (continuousOn_coordinate hU hσ hσU)
    (T := fun e => coordinate (σ (TwistedProduct.twistedProj (E.induceTotal e)))
      (E.induceTotal e)) ?_
    (S := fun p => E.induceEquiv.symm (mk (τ p.1) p.2)) ?_ (fun y hy => ?_) hz
  · exact (continuousOn_coordinate hU hσ hσU).comp hind.continuous.continuousOn fun e he => by
      change TwistedProduct.twistedProj (E.induceTotal e) ∈ U
      rw [hq]
      exact he
  · rw [hind.continuousOn_iff]
    have h1 : ContinuousOn (fun p : TwistedProduct H S × E.Total =>
        (mk (σ (TwistedProduct.twistedProj p.1)) p.2 : TwistedProduct H E.Total))
        {p | p.1 ∈ V ∧ p.2.proj = coordinate (σ (TwistedProduct.twistedProj p.1)) p.1} :=
      by
      have h2 : ContinuousOn (fun p : TwistedProduct H S × E.Total => τ p.1)
          {p | p.1 ∈ V ∧ p.2.proj = coordinate (τ p.1) p.1} :=
        hτ.comp continuousOn_fst fun p hp => hp.1
      exact continuous_mk'.comp_continuousOn (h2.prodMk continuousOn_snd)
    exact h1.congr fun p _ => E.induceEquiv.apply_symm_apply _
  · have hy' : mk (τ y) (coordinate (τ y) y) = y := mk_coordinate (hσU _ hy)
    obtain ⟨L, hL⟩ := E.exists_induceFiber hy'
    refine ⟨L.symm, fun v => ?_, fun w => ?_⟩
    · have h1 := hL (L.symm v)
      rw [L.apply_symm_apply] at h1
      rw [hq, h1, coordinate_mk (h := 1) (by simp [τ]), one_smul]
    · exact E.induceEquiv.symm_apply_eq.2 (hL w).symm

/-- **The induced bundle** `G ×_H p : G ×_H E → G ×_H S` of an `H`-vector bundle `p : E → S`, for a
subgroup `H` such that `G → G/H` has a local section. -/
def induce (hs : HasLocalSection H) :
    EquivariantVectorBundle.{u, v, w, u} 𝕜 G (TwistedProduct H S) where
  Fiber := E.InduceFiber
  topologicalSpace := E.induceTopology
  exists_trivialization := E.induce_trivialization hs
  mulAction := E.induceEquiv.mulAction G
  continuousSMul := by
    let _ := E.induceTopology
    let _ := E.induceEquiv.mulAction G
    have hind : IsInducing E.induceTotal := ⟨rfl⟩
    refine ⟨hind.continuous_iff.2 ?_⟩
    exact (continuous_fst.smul (hind.continuous.comp continuous_snd)).congr fun p =>
      (E.induceEquiv.apply_symm_apply _).symm
  linearAt_smul g z := by
    refine (E.linearEquivAt_induceEquiv_symm (g := g * (representative z).1)
      (s := (representative z).2) (z := g • z) ?_).linearAt.imp fun L hL v => ?_
    · rw [← smul_mk, mk_representative]
    · refine Eq.trans ?_ (hL v)
      change E.induceEquiv.symm (g • E.induceTotal ⟨z, v⟩) = _
      rw [induceTotal, smul_mk]

/-- The total space of the induced bundle is `G ×_H E`. -/
def induceHomeomorph (hs : HasLocalSection H) :
    (E.induce hs).Total ≃ₜ TwistedProduct H E.Total :=
  letI := E.induceTopology
  E.induceEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

/-- The homeomorphism `induceHomeomorph` lies over `G ×_H S`. -/
theorem induceProj_induceHomeomorph (hs : HasLocalSection H) (e : (E.induce hs).Total) :
    E.induceProj (E.induceHomeomorph hs e) = e.proj :=
  E.induceProj_induceTotal e

theorem proj_induceHomeomorph_symm (hs : HasLocalSection H) (w : TwistedProduct H E.Total) :
    ((E.induceHomeomorph hs).symm w).proj = E.induceProj w := by
  rw [← induceProj_induceHomeomorph, Homeomorph.apply_symm_apply]

/-- The homeomorphism `induceHomeomorph` is equivariant. -/
theorem induceHomeomorph_smul (hs : HasLocalSection H) (g : G) (e : (E.induce hs).Total) :
    E.induceHomeomorph hs (g • e) = g • E.induceHomeomorph hs e :=
  E.induceEquiv.apply_symm_apply _

/-- The linear structure of the induced bundle: `v ↦ [g, v]` is a linear isomorphism from `E_s` to
the fibre over `[g, s]`. -/
theorem linearEquivAt_induce (hs : HasLocalSection H) (g : G) (s : S) :
    LinearEquivAt 𝕜 (fun e : E.Total => (E.induceHomeomorph hs).symm (mk g e)) s
      (TwistedProduct.mk g s) :=
  E.linearEquivAt_induceEquiv_symm rfl

/-- The restriction of `G ×_H E` to `S` is `E`. -/
def restrictInduceIso (hs : HasLocalSection H) : E ≅ (E.induce hs).restrictFiber :=
  isoMk (fun e => (E.induce hs).toRestrictFiber e.proj ((E.induceHomeomorph hs).symm (mk 1 e))
      (by rw [proj_induceHomeomorph_symm, induceProj_mk]))
    ((continuous_restrictFiber_iff _).2 ⟨E.continuous_proj,
      ((E.induceHomeomorph hs).symm.continuous.comp continuous_mk_one).congr fun e =>
        ((E.induce hs).restrictFiberTo_toRestrictFiber _ _ _).symm⟩)
    (fun s => linearEquivAt_pullback continuous_subtype_val mk_one_smul (fun _ => rfl)
      ((E.linearEquivAt_induce hs 1 s).congr fun _ =>
        (E.induce hs).restrictFiberTo_toRestrictFiber _ _ _))
    fun h e => restrictFiber_ext (by
      rw [restrictFiberTo_smul, restrictFiberTo_toRestrictFiber, restrictFiberTo_toRestrictFiber,
        Homeomorph.symm_apply_eq, induceHomeomorph_smul, Homeomorph.apply_symm_apply, mk_one_smul])

end Induce

/-- **Equivariant vector bundles over twisted products** (tom Dieck, *Transformation Groups*,
Proposition I.(9.2)): restriction to `S` is an equivalence from the category of `G`-vector bundles
over `G ×_H S` to the category of `H`-vector bundles over `S`, if `G → G/H` has a local section. -/
theorem isEquivalence_restrictFiberFunctor (hs : HasLocalSection H) :
    (restrictFiberFunctor.{u, v, w} 𝕜 H S).IsEquivalence where
  faithful := faithful_restrictFiberFunctor
  full := full_restrictFiberFunctor hs
  essSurj := ⟨fun E => ⟨E.induce hs, ⟨(E.restrictInduceIso hs).symm⟩⟩⟩

variable (𝕜 S) in
/-- The equivalence of `isEquivalence_restrictFiberFunctor`. -/
def restrictFiberEquivalence (hs : HasLocalSection H) :
    EquivariantVectorBundle.{u, v, w, u} 𝕜 G (TwistedProduct H S) ≌
      EquivariantVectorBundle.{u, v, w, u} 𝕜 H S :=
  haveI := isEquivalence_restrictFiberFunctor.{u, v, w} (𝕜 := 𝕜) (S := S) hs
  (restrictFiberFunctor 𝕜 H S).asEquivalence

end EquivariantVectorBundle

end TopComb

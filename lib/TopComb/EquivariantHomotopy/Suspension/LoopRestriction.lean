module

public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.EquivariantHomotopy.Suspension.MapsRel
public import TopComb.EquivariantHomotopy.Suspension.SmashAdjunction
public import TopComb.GCW.FixedPoints

/-!
# Restriction of equivariant maps on `S^V` to the fixed sphere

Let a finite group `G` act linearly on `V`, let `B` be a `G`-space with a fixed base point `b₀`,
and let `H` be a subgroup of `G`. Restriction to the sphere `S^{V^H}` is a map from the space of
pointed `H`-maps `S^V → B` to the space of pointed maps `S^{V^H} → B^H`. If the homotopy groups
of `B^K` vanish below `q + dim V^K` for all subgroups `K` of `H` with `dim V^K > dim V^H`, then this
map has the disk lifting property in dimension `q`
(`TopComb.LoopRestriction.hasDiskLifting_restrictFixed`).

This is the use of obstruction theory in the proof of II.(2.10) of T. tom Dieck, *Transformation
Groups*, p. 109. The statement is proved for an arbitrary compact Hausdorff `G`-space `S` with
a relative `H`-complex structure on `(S, S^H)` in place of `S^V`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module Filter OnePoint unitInterval TauCeti
open scoped Topology.Homotopy

universe u v

namespace TopComb

namespace LoopRestriction

/-! ### Extension of maps on products of disks -/

section Extension

variable {G : Type v} [Group G] {B : Type*} [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B]

/-- Restriction of maps from the disk to its boundary. -/
def resBoundary (B : Type*) [TopologicalSpace B] (q : ℕ) :
    C(C(CubeDisk q, B), C(CubeDisk.boundary q, B)) where
  toFun w := w.comp (ContinuousMap.subtypeVal _)
  continuous_toFun := ContinuousMap.continuous_precomp _

theorem resBoundary_smul {q : ℕ} (g : G) (w : C(CubeDisk q, B)) :
    resBoundary B q (g • w) = g • resBoundary B q w := rfl

/-- If the homotopy groups of `B^K` vanish below `n + q`, then the restriction map from maps on
`D^q` to maps on `S^{q-1}` has, on `K`-fixed points, the disk lifting property in dimension
`n`. -/
theorem hasDiskLifting_resBoundary {K : Subgroup G} {n q : ℕ}
    (hK : PiVanishBelow (n + q) (MulAction.fixedPoints K B)) :
    HasDiskLifting (fixedRestrict (resBoundary B q) (fun g ↦ resBoundary_smul g) univ K) n := by
  classical
  have hK' := hK
  have : CompactSpace (CubeDisk.boundary q) :=
    isCompact_iff_compactSpace.1 (CubeDisk.isClosed_boundary q).isCompact
  intro α β hαβ
  have hfix : ∀ {T : Type} [TopologicalSpace T] {w : C(T, B)},
      w ∈ MulAction.fixedPoints K C(T, B) → ∀ t, w t ∈ MulAction.fixedPoints K B :=
    fun hw t g ↦ congrArg (fun w : C(_, B) ↦ w t) (hw g)
  set D : Set (CubeDisk n × CubeDisk q) :=
    {w | w.1 ∈ CubeDisk.boundary n ∨ w.2 ∈ CubeDisk.boundary q}
  obtain ⟨⟨e⟩, -⟩ := hK
  -- The map on the boundary of the product.
  let k : CubeDisk n × CubeDisk q → MulAction.fixedPoints K B := fun w ↦
    if hw : w.1 ∈ CubeDisk.boundary n then
      ⟨(α ⟨w.1, hw⟩).1 w.2, hfix (α ⟨w.1, hw⟩).2.2 w.2⟩
    else if hw' : w.2 ∈ CubeDisk.boundary q then
      ⟨(β w.1).1 ⟨w.2, hw'⟩, hfix (β w.1).2 ⟨w.2, hw'⟩⟩
    else e
  have hk1 : ∀ w (hw : w.1 ∈ CubeDisk.boundary n), (k w : B) = (α ⟨w.1, hw⟩).1 w.2 := fun w hw ↦ by
    simp only [k, dite_eq_left hw]
  have hk2 : ∀ w (hw : w.2 ∈ CubeDisk.boundary q), (k w : B) = (β w.1).1 ⟨w.2, hw⟩ := fun w hw ↦ by
    by_cases h1 : w.1 ∈ CubeDisk.boundary n
    · rw [hk1 w h1]
      have h2 := congrArg (fun f : MulAction.fixedPoints K C(CubeDisk.boundary q, B) ↦
        f.1 ⟨w.2, hw⟩) (hαβ ⟨w.1, h1⟩)
      exact h2.symm
    · simp only [k, dite_eq_right h1, dite_eq_left hw]
  have hk : ContinuousOn k D := by
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((CubeDisk.isClosed_boundary n).preimage continuous_fst)
      ((CubeDisk.isClosed_boundary q).preimage continuous_snd)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk (f := fun w : {w : CubeDisk n × CubeDisk q |
        w.1 ∈ CubeDisk.boundary n} ↦ (k w.1 : B)) ?_ _
      have h1 : Continuous fun w : {w : CubeDisk n × CubeDisk q | w.1 ∈ CubeDisk.boundary n} ↦
          (α ⟨w.1.1, w.2⟩).1 := by fun_prop
      exact (h1.eval (by fun_prop : Continuous fun w : {w : CubeDisk n × CubeDisk q |
        w.1 ∈ CubeDisk.boundary n} ↦ w.1.2)).congr fun w ↦ (hk1 w.1 w.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk (f := fun w : {w : CubeDisk n × CubeDisk q |
        w.2 ∈ CubeDisk.boundary q} ↦ (k w.1 : B)) ?_ _
      have h1 : Continuous fun w : {w : CubeDisk n × CubeDisk q | w.2 ∈ CubeDisk.boundary q} ↦
          (β w.1.1).1 := by fun_prop
      let c : {w : CubeDisk n × CubeDisk q | w.2 ∈ CubeDisk.boundary q} → CubeDisk.boundary q :=
        fun w ↦ ⟨w.1.2, w.2⟩
      have h2 : Continuous c := by fun_prop
      exact (h1.eval h2).congr fun w ↦ (hk2 w.1 w.2).symm
  obtain ⟨a', ha', -⟩ := ((isNConnected_toUnit_iff.2 hK').hasDiskLifting le_rfl).exists_lift_pair
    ((IsDiskPair.cubeDisk n).prod (IsDiskPair.cubeDisk q)) ⟨fun w ↦ k w, hk.domRestrict⟩
    (ContinuousMap.const _ PUnit.unit.{1}) fun _ ↦ rfl
  have hav : ∀ w ∈ D, a' w = k w := fun w hw ↦ ha' ⟨w, hw⟩
  -- The extension in adjoint form.
  let A : C(CubeDisk n, C(CubeDisk q, B)) :=
    ((ContinuousMap.subtypeVal _).comp a').curry
  have hA : ∀ x, A x ∈ (univ ∩ MulAction.fixedPoints K C(CubeDisk q, B) : Set _) := fun x ↦
    ⟨mem_univ _, fun g ↦ ContinuousMap.ext fun y ↦ (a' (x, y)).2 g⟩
  have hres : ∀ x y, (β x).1 y = A x y := fun x y ↦ by
    refine Eq.trans ?_ (congrArg Subtype.val (hav (x, y) (.inr y.2))).symm
    exact (hk2 (x, y) y.2).symm
  refine ⟨⟨fun x ↦ ⟨A x, hA x⟩, by fun_prop⟩, fun x ↦ ?_, β.comp ContinuousMap.snd,
    fun _ ↦ rfl, fun x ↦ ?_, fun _ _ ↦ rfl⟩
  · refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    exact (congrArg Subtype.val (hav (x, y) (.inl x.2))).trans (hk1 (x, y) x.2)
  · exact Subtype.ext (ContinuousMap.ext fun y ↦ hres x y)

end Extension

/-! ### Restriction to the fixed point set -/

section Restriction

variable {G : Type v} [Group G] {S : Type u} [TopologicalSpace S] [MulAction G S]
  [ContinuousConstSMul G S] {B : Type*} [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] {s₀ : S} {b₀ : B} {hs₀ : ∀ g : G, g • s₀ = s₀}
  {hb₀ : ∀ g : G, g • b₀ = b₀} (H : Subgroup G)

variable (hs₀ hb₀) in
/-- The restriction of a pointed `H`-map `S → B` to a pointed map `S^H → B^H`. -/
def restrictFixed : C(MulAction.fixedPoints H (PointedMaps hs₀ hb₀),
    RelMaps ({⟨s₀, fun h ↦ hs₀ h⟩} : Set (MulAction.fixedPoints H S))
      fun _ ↦ (⟨b₀, fun h ↦ hb₀ h⟩ : MulAction.fixedPoints H B)) where
  toFun w := ⟨⟨fun s ↦ ⟨w.1 s.1, fun h ↦ by
      have h1 := PointedMaps.mem_fixedPoints_iff.1 w.2 h h.2 s.1
      rw [show (h : G) • (s : S) = s from s.2 h] at h1
      exact h1.symm⟩,
    (w.1.continuous_coe.comp continuous_subtype_val).subtype_mk _⟩, fun s hs ↦ by
      obtain rfl := hs
      exact Subtype.ext w.1.apply_base⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (ContinuousMap.isInducing_postcomp (ContinuousMap.subtypeVal _)
      Topology.IsInducing.subtypeVal).continuous_iff.2 ?_
    exact (ContinuousMap.continuous_precomp (ContinuousMap.subtypeVal _)).comp
      (continuous_subtype_val.comp continuous_subtype_val)

@[simp]
theorem restrictFixed_apply (w : MulAction.fixedPoints H (PointedMaps hs₀ hb₀))
    (s : MulAction.fixedPoints H S) : ((restrictFixed hs₀ hb₀ H w).1 s : B) = w.1 s := rfl

/-- **Restriction of equivariant maps to the fixed point set.** Let `S` be a compact Hausdorff
space with a relative `H`-complex structure on `(S, S^H)`. If for each `n`-cell of type `J` the
homotopy groups of `B^J` vanish below `n + q`, then the restriction from pointed `H`-maps
`S → B` to pointed maps `S^H → B^H` has the disk lifting property in dimension `q`. -/
theorem hasDiskLifting_restrictFixed [CompactSpace S] [T2Space S] [TopologicalSpace G]
    [ContinuousSMul G S] [ContinuousSMul G B] {q : ℕ}
    (K : RelGCWComplex H (univ : Set S) (MulAction.fixedPoints H S))
    (hK : ∀ n (j : K.cell n), PiVanishBelow (n + q) (MulAction.fixedPoints (K.isotropy n j) B)) :
    HasDiskLifting (restrictFixed hs₀ hb₀ H) q := by
  classical
  have : CompactSpace (CubeDisk.boundary q) :=
    isCompact_iff_compactSpace.1 (CubeDisk.isClosed_boundary q).isCompact
  have : CompactSpace (MulAction.fixedPoints H S) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedPoints_of_subgroup H).isCompact
  intro α β hαβ
  have hαβ' : ∀ (x : CubeDisk.boundary q) (s : MulAction.fixedPoints H S),
      ((β x).1 s : B) = (α x).1 s := fun x s ↦
    congrArg (fun w ↦ ((Subtype.val w) s : B)) (hαβ x)
  -- The data on the relative complex.
  let h : I × S → C(CubeDisk.boundary q, B) := fun p ↦
    ⟨fun x ↦ (α x).1 p.2, PointedMaps.continuous_apply (continuous_subtype_val.comp α.continuous)
      continuous_const⟩
  have hh : Continuous h := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact PointedMaps.continuous_apply (T := (I × S) × CubeDisk.boundary q)
      (continuous_subtype_val.comp (α.continuous.comp continuous_snd))
      (continuous_snd.comp continuous_fst)
  let κ : S → C(CubeDisk q, B) := fun s ↦
    if hs : s ∈ MulAction.fixedPoints H S then
      ⟨fun x ↦ ((β x).1 ⟨s, hs⟩ : B), by
        have h1 : Continuous fun x ↦ (β x).1 := continuous_subtype_val.comp β.continuous
        exact continuous_subtype_val.comp (h1.eval continuous_const)⟩
    else ContinuousMap.const _ b₀
  have hκe : ∀ (s : S) (hs : s ∈ MulAction.fixedPoints H S) (x : CubeDisk q),
      κ s x = ((β x).1 ⟨s, hs⟩ : B) := fun s hs x ↦ by
    simp only [κ, dite_eq_left hs]
    rfl
  have hκ : ContinuousOn κ (MulAction.fixedPoints H S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun p : MulAction.fixedPoints H S × CubeDisk q ↦ (β p.2).1 :=
      continuous_subtype_val.comp (β.continuous.comp continuous_snd)
    exact (continuous_subtype_val.comp (h1.eval continuous_fst)).congr
      fun p ↦ (hκe p.1 p.1.2 p.2).symm
  have hequiv : ∀ x (g : H) s, (α x).1 (g • s) = g • (α x).1 s := fun x g s ↦
    PointedMaps.mem_fixedPoints_iff.1 (α x).2 g g.2 s
  obtain ⟨F, L, hF, hFG, hFh, hL, hLG, hLκ, -, hFL⟩ := K.exists_extend_lift (resBoundary B q)
    (fun g ↦ resBoundary_smul g) (S := fun _ ↦ univ) monotone_const (fun _ _ _ _ ↦ mem_univ _)
    (fun n j ↦ hasDiskLifting_resBoundary (hK n j)) h hh.continuousOn
    (fun g t s _ ↦ ContinuousMap.ext fun x ↦ hequiv x g s) κ hκ
    (fun g s hs ↦ by
      rw [show g • s = s from hs g]
      refine ContinuousMap.ext fun x ↦ ?_
      change _ = g • κ s x
      rw [hκe s hs]
      exact (((β x).1 ⟨s, hs⟩).2 g).symm)
    (fun _ _ ↦ mem_univ _)
    (fun s hs ↦ ContinuousMap.ext fun x ↦ (hκe s hs x).trans (hαβ' x ⟨s, hs⟩))
  have hs₀' : s₀ ∈ MulAction.fixedPoints H S := fun g ↦ hs₀ g
  have hF' : Continuous F := by
    rwa [univ_prod_univ, continuousOn_univ] at hF
  have hL' : Continuous L := continuousOn_univ.1 hL
  -- The extension over the disk, with boundary values homotopic to the given ones.
  let Φ : C(CubeDisk q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun x ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ L s x, (by fun_prop)⟩ (by
        change L s₀ x = b₀
        rw [hLκ s₀ hs₀', hκe s₀ hs₀']
        exact congrArg Subtype.val ((β x).2 rfl)),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLG ⟨g, hg⟩ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : CubeDisk q × S ↦ L p.2 p.1
      fun_prop)) _⟩
  have hFs : ∀ t, ∀ s ∈ MulAction.fixedPoints H S, F (t, s) = h (t, s) := fun t s hs ↦
    hFh (t, s) (.inr ⟨mem_univ _, hs⟩)
  let Ψ : C(I × CubeDisk.boundary q, MulAction.fixedPoints H (PointedMaps hs₀ hb₀)) :=
    ⟨fun p ↦ ⟨PointedMaps.ofMap ⟨fun s ↦ F (σ p.1, s) p.2, (by fun_prop)⟩ (by
        change F (σ p.1, s₀) p.2 = b₀
        rw [hFs _ s₀ hs₀']
        exact (α p.2).1.apply_base),
      PointedMaps.mem_fixedPoints_iff.2 fun g hg s ↦
        congrArg (fun w : C(CubeDisk.boundary q, B) ↦ w p.2) (hFG ⟨g, hg⟩ _ s (mem_univ s))⟩,
    Continuous.subtype_mk (PointedMaps.continuous_mk (by
      change Continuous fun p : (I × CubeDisk.boundary q) × S ↦ F (σ p.1.1, p.2) p.1.2
      fun_prop)) _⟩
  obtain ⟨Γ, hΓ0, hΓ⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_extension Φ Ψ fun x ↦ by
    refine Subtype.ext (PointedMaps.ext fun s ↦ ?_)
    change F (σ 0, s) x = L s x
    rw [symm_zero, ← hFL s (mem_univ s)]
    rfl
  refine ⟨Γ.comp ⟨fun x ↦ (1, x), by fun_prop⟩, fun x ↦ ?_,
    (restrictFixed hs₀ hb₀ H).comp Γ, fun x ↦ ?_, fun _ ↦ rfl, fun t x ↦ ?_⟩
  · refine (hΓ 1 x).trans (Subtype.ext (PointedMaps.ext fun s ↦ ?_))
    change F (σ 1, s) x = (α x).1 s
    rw [symm_one, hFh (0, s) (.inl ⟨rfl, mem_univ s⟩)]
    rfl
  · refine Subtype.ext (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
    change (Γ (0, x)).1 s = ((β x).1 s : B)
    rw [hΓ0]
    exact (congrArg (fun w : C(CubeDisk q, B) ↦ w x) (hLκ s s.2)).trans (hκe s s.2 x)
  · refine Subtype.ext (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
    change (Γ (t, (x : CubeDisk q))).1 s = ((β x).1 s : B)
    rw [hΓ t x]
    change F (σ t, s) x = _
    rw [hFs _ s s.2]
    exact (hαβ' x s).symm

end Restriction

end LoopRestriction

end TopComb

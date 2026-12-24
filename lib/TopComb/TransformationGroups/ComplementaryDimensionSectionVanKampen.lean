module

public import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import TopComb.TransformationGroups.ComplementaryDimensionSectionModelSphere

/-!
# Simple connectivity of the model

Let `X` be a compact simply connected manifold with boundary whose boundary is path connected. Then
the model `M = {(w, x) | ‖w‖ = φ(x)}` over `X`, `φ⁻¹(0) = ∂X`, is simply connected. This is the
last statement of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 230, proved with the theorem of van Kampen (p. 232).

Let `N ⊆ M` be the part over a collar of `∂X`, and for a unit vector `u` let `A(u)` be the set of
the `(w, x)` with `w ≠ ‖w‖ u`. The set `A(u)` is homotopy equivalent to `X`, and `N` is path
connected. The union `A(u) ∪ N` contains the copy `{(-φ(x) u, x)}` of `X`, and the inclusion of `N`
into the union is homotopic to the projection of `N` to `∂X ⊆ X`. So loops in `N` are trivial in the
union, which is simply connected. Finally `M` is the union of `A(u) ∪ N` and `A(-u) ∪ N`, with path
connected intersection.

## Main results

* `TopComb.fundamentalGroup_map_eq_one_of_homotopic`: a map homotopic to one through a simply
  connected space is trivial on fundamental groups.
* `TopComb.isSimplyConnected_union_of_homotopic`: a van Kampen criterion.
* `TopComb.ComplementaryModel.simplyConnectedSpace`: the model is simply connected.
* `TopComb.IsComplementaryAction.simplyConnectedSpace`: `M` is simply connected if `M/G` is.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction TauCeti CategoryTheory unitInterval
open scoped Manifold

namespace TopComb

section VanKampen

/-- **Maps through simply connected spaces.** A map homotopic to a composition `X → S → Y` with `S`
simply connected is trivial on fundamental groups. -/
theorem fundamentalGroup_map_eq_one_of_homotopic {X Y S : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace S] [SimplyConnectedSpace S] {j : C(X, Y)} (f : C(X, S))
    (g : C(S, Y)) (h : j.Homotopic (g.comp f)) (x : X) (γ : FundamentalGroup X x) :
    FundamentalGroup.map j x γ = 1 := by
  obtain ⟨H⟩ := h
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  have hγ : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
    rw [hp]
  have h₁ : (p.map f.continuous).Homotopic (Path.refl (f x)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have h₂ : (p.map (g.comp f).continuous).Homotopic (Path.refl (g (f x))) := h₁.map g
  have h₃ := Path.Homotopic.map_trans_evalAt H p
  have h₄ : (p.map j.continuous).Homotopic (Path.refl (j x)) := by
    rw [← Path.Homotopic.Quotient.eq] at h₂ h₃ ⊢
    have h₅ : Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (p.map j.continuous))
        (Path.Homotopic.Quotient.mk (H.evalAt x)) =
          Path.Homotopic.Quotient.mk (H.evalAt x) := by
      refine h₃.trans ?_
      change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (H.evalAt x))
        (Path.Homotopic.Quotient.mk (p.map (g.comp f).continuous)) = _
      rw [h₂]
      exact Path.Homotopic.Quotient.trans_refl _
    have h₆ := congrArg (fun q => Path.Homotopic.Quotient.trans q
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (H.evalAt x)))) h₅
    simpa using h₆
  rw [hγ]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h₄)

/-- **A van Kampen criterion.** Let `A` be a simply connected and `N` a path connected open set with
path connected intersection. If the inclusion `N → A ∪ N` is homotopic to a map through a simply
connected space, then `A ∪ N` is simply connected. -/
theorem isSimplyConnected_union_of_homotopic {Z S : Type*} [TopologicalSpace Z]
    [TopologicalSpace S] [SimplyConnectedSpace S] {A N : Set Z} (hA : IsOpen A) (hN : IsOpen N)
    (hAs : IsSimplyConnected A) (hNp : IsPathConnected N) (hAN : IsPathConnected (A ∩ N))
    (f : C(N, S)) (g : C(S, (A ∪ N : Set Z)))
    (h : (⟨inclusion subset_union_right, continuous_inclusion subset_union_right⟩ :
      C(N, (A ∪ N : Set Z))).Homotopic (g.comp f)) :
    IsSimplyConnected (A ∪ N) := by
  let v : (A ∪ N : Set Z) → Z := Subtype.val
  have hpre : ∀ {T : Set Z}, T ⊆ A ∪ N → IsPathConnected T → IsPathConnected (v ⁻¹' T) :=
    fun {T} hT hTp => by
      rwa [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_val,
        inter_eq_right.2 hT]
  have hA' : IsOpen (v ⁻¹' A) := hA.preimage continuous_subtype_val
  have hN' : IsOpen (v ⁻¹' N) := hN.preimage continuous_subtype_val
  obtain ⟨z, hzA, hzN⟩ := hAN.nonempty
  let x : (A ∪ N : Set Z) := ⟨z, .inl hzA⟩
  have hcover : v ⁻¹' A ∪ v ⁻¹' N = univ := eq_univ_of_forall fun y => y.2
  have hAsc : SimplyConnectedSpace (v ⁻¹' A) := by
    have h₁ : IsSimplyConnected (v ⁻¹' A) := by
      rwa [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_val,
        inter_eq_right.2 subset_union_left]
    exact h₁
  have hgen := TauCeti.FundamentalGroup.range_map_subtypeVal_sup_eq_top (x := x)
    (by rwa [hA'.interior_eq, hN'.interior_eq]) (hpre subset_union_left hAs.isPathConnected)
    (hpre subset_union_right hNp) (hpre (inter_subset_left.trans subset_union_left) hAN) hzA hzN
  have hN₁ : (FundamentalGroup.map (ContinuousMap.subtypeVal (v ⁻¹' N)) ⟨x, hzN⟩).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨γ, rfl⟩
    let i : C(v ⁻¹' N, N) := ⟨fun y => ⟨y.1.1, y.2⟩, by fun_prop⟩
    exact fundamentalGroup_map_eq_one_of_homotopic (f.comp i) g
      (h.comp (ContinuousMap.Homotopic.refl i)) _ γ
  have hA₁ : (FundamentalGroup.map (ContinuousMap.subtypeVal (v ⁻¹' A)) ⟨x, hzA⟩).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨γ, rfl⟩
    rw [Subsingleton.elim γ 1, map_one]
    exact one_mem _
  have hbot : ∀ γ : FundamentalGroup (A ∪ N : Set Z) x, γ = 1 := fun γ => by
    have h₁ := hgen.ge (Subgroup.mem_top γ)
    exact Subgroup.mem_bot.1 ((sup_le hA₁.le hN₁.le) h₁)
  have : Subsingleton (FundamentalGroup (A ∪ N : Set Z) x) :=
    ⟨fun a b => (hbot a).trans (hbot b).symm⟩
  have : PathConnectedSpace (A ∪ N : Set Z) := isPathConnected_iff_pathConnectedSpace.1
    (hAs.isPathConnected.union hNp ⟨z, hzA, hzN⟩)
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup x

end VanKampen

namespace ComplementaryModel

variable {G : Type*} [Group G] {k : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {X : Type*}
  {φ : X → ℝ} [TopologicalSpace X] {u : EuclideanSpace ℝ (Fin k)}

/-- For a unit vector `u`, a point `(w, x)` off the ray of `u` is joined to `(-φ(x) u, x)` by a path
off the ray in the fibre over `x`. -/
theorem joinedIn_offRay (hu : ‖u‖ = 1) {p q : ComplementaryModel ρ φ} (hp : p ∈ offRay ρ φ u)
    (hq : q.vec = -(φ p.base • u)) (hb : q.base = p.base) :
    JoinedIn (offRay ρ φ u ∩ {z | z.base = p.base}) p q := by
  have h₀ : 0 < φ p.base := pos_of_mem_offRay hp
  have hv : ∀ t : I, ∀ s : ℝ, 0 ≤ s →
      (1 - (t : ℝ)) • p.vec - ((t : ℝ) * φ p.base) • u ≠ s • u := fun t s hs =>
    segment_ne_norm_smul hu hp h₀ t.2.1 t.2.2 hs
  have hv₀ : ∀ t : I, (1 - (t : ℝ)) • p.vec - ((t : ℝ) * φ p.base) • u ≠ 0 := fun t h =>
    hv t 0 le_rfl (by rw [h, zero_smul])
  have hn : ∀ t : I, ‖normScale (φ p.base)
      ((1 - (t : ℝ)) • p.vec - ((t : ℝ) * φ p.base) • u)‖ = φ p.base := fun t =>
    norm_normScale h₀.le fun h => absurd h (hv₀ t)
  refine ⟨⟨⟨fun t => mk (normScale (φ p.base) ((1 - (t : ℝ)) • p.vec -
    ((t : ℝ) * φ p.base) • u)) p.base (hn t), ?_⟩, ext ?_ rfl, ext ?_ hb.symm⟩,
    fun t => ⟨mk_mem_offRay _ (normScale_ne_norm_smul h₀ (hv t)), rfl⟩⟩
  · exact continuous_mk (continuous_normScale continuous_const (by fun_prop) (fun _ => h₀.le)
      fun t h => absurd h (hv₀ t)) continuous_const hn
  · change normScale (φ p.base) ((1 - ((0 : I) : ℝ)) • p.vec -
      (((0 : I) : ℝ) * φ p.base) • u) = p.vec
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_mul, zero_smul, sub_zero, ← norm_vec p,
      normScale_norm]
  · change normScale (φ p.base) ((1 - ((1 : I) : ℝ)) • p.vec -
      (((1 : I) : ℝ) * φ p.base) • u) = q.vec
    have h₁ : ‖-(φ p.base • u)‖ = φ p.base := by
      rw [norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg h₀.le]
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_mul, zero_sub, hq]
    nth_rw 1 [← h₁]
    exact normScale_norm _

variable (ρ φ) in
/-- The part of the model over the image of a collar. -/
def overCollar {B : Set X} (c : B × Ico (0 : ℝ) 1 → X) : Set (ComplementaryModel ρ φ) :=
  base ⁻¹' range c

section Collar

variable (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x) {B : Set X} (hB : ∀ x, φ x = 0 ↔ x ∈ B)
  {c : B × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : B → X) c)

include hB hc in
theorem collar_eq_zero_iff (b : B) (t : Ico (0 : ℝ) 1) : φ (c (b, t)) = 0 ↔ (t : ℝ) = 0 := by
  rw [hB]
  constructor
  · intro h
    have h₁ := hc.apply_zero ⟨c (b, t), h⟩
    have h₂ := congrArg (fun z => (z.2 : ℝ)) (hc.isOpenEmbedding.injective h₁)
    exact h₂.symm
  · intro h
    have h₁ : t = ⟨0, by norm_num⟩ := Subtype.ext h
    rw [h₁, hc.apply_zero]
    exact b.2

include hB hc in
theorem mem_overCollar_of_eq_zero {p : ComplementaryModel ρ φ} (hp : φ p.base = 0) :
    p ∈ overCollar ρ φ c :=
  ⟨(⟨p.base, (hB _).1 hp⟩, ⟨0, by norm_num⟩), hc.apply_zero _⟩

include hc in
theorem isOpen_overCollar : IsOpen (overCollar ρ φ c) :=
  hc.isOpenEmbedding.isOpen_range.preimage continuous_base

variable (ρ φ) in
/-- The collar coordinates of the points over a collar. -/
def collarCoord : C(overCollar ρ φ c, B × Ico (0 : ℝ) 1) :=
  ⟨fun p => hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨p.1.base, p.2⟩,
    (Homeomorph.continuous _).comp
      ((continuous_base.comp continuous_subtype_val).subtype_mk _)⟩

theorem apply_collarCoord (p : overCollar ρ φ c) : c (collarCoord ρ φ hc p) = p.1.base :=
  congrArg Subtype.val (hc.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨p.1.base, p.2⟩)

omit [TopologicalSpace X] in
include hB in
/-- The point `(0, b)` for `b ∈ ∂X`. -/
theorem norm_zero_eq (b : B) : ‖(0 : EuclideanSpace ℝ (Fin k))‖ = φ b := by
  rw [norm_zero, (hB _).2 b.2]

variable (ρ) in
/-- The inclusion `b ↦ (0, b)` of the boundary in the part over a collar. -/
def collarZero : C(B, overCollar ρ φ c) :=
  ⟨fun b => ⟨mk 0 b (norm_zero_eq hB b), ⟨(b, ⟨0, by norm_num⟩), hc.apply_zero b⟩⟩,
    (continuous_mk continuous_const continuous_subtype_val (norm_zero_eq hB)).subtype_mk _⟩

include hφ hφ₀ in
/-- **The part over a collar deforms to the boundary.** -/
theorem homotopic_collarZero : (ContinuousMap.id (overCollar ρ φ c)).Homotopic
    ((collarZero ρ hB hc).comp (ContinuousMap.fst.comp (collarCoord ρ φ hc))) := by
  let s : I × overCollar ρ φ c → Ico (0 : ℝ) 1 := fun q =>
    ⟨(1 - (q.1 : ℝ)) * (collarCoord ρ φ hc q.2).2, mul_nonneg (sub_nonneg.2 q.1.2.2)
      (collarCoord ρ φ hc q.2).2.2.1, (mul_le_of_le_one_left (collarCoord ρ φ hc q.2).2.2.1
        (sub_le_self _ q.1.2.1)).trans_lt (collarCoord ρ φ hc q.2).2.2.2⟩
  let y : I × overCollar ρ φ c → X := fun q => c ((collarCoord ρ φ hc q.2).1, s q)
  have hs : Continuous s := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hy : Continuous y := hc.isOpenEmbedding.continuous.comp
    ((continuous_fst.comp ((collarCoord ρ φ hc).continuous.comp continuous_snd)).prodMk hs)
  have h₀ : ∀ q : I × overCollar ρ φ c, q.2.1.vec = 0 → φ (y q) = 0 := fun q h => by
    rw [vec_eq_zero_iff, ← apply_collarCoord hc q.2] at h
    have h₁ : ((collarCoord ρ φ hc q.2).2 : ℝ) = 0 := (collar_eq_zero_iff hB hc _ _).1 h
    exact (collar_eq_zero_iff hB hc _ _).2 (by
      change (1 - (q.1 : ℝ)) * ((collarCoord ρ φ hc q.2).2 : ℝ) = 0
      rw [h₁, mul_zero])
  have hn : ∀ q : I × overCollar ρ φ c, ‖normScale (φ (y q)) q.2.1.vec‖ = φ (y q) := fun q =>
    norm_normScale (hφ₀ _) (h₀ q)
  refine ⟨{
    toFun := fun q => ⟨mk (normScale (φ (y q)) q.2.1.vec) (y q) (hn q), mem_range_self _⟩
    continuous_toFun := (continuous_mk (continuous_normScale (hφ.comp hy) (continuous_vec.comp
      (continuous_subtype_val.comp continuous_snd)) (fun _ => hφ₀ _) h₀) hy hn).subtype_mk _
    map_zero_left := fun p => ?_
    map_one_left := fun p => ?_ }⟩
  · have hy₀ : y (0, p) = p.1.base := by
      rw [← apply_collarCoord hc p]
      refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
      change (1 - ((0 : I) : ℝ)) * _ = _
      rw [Set.Icc.coe_zero, sub_zero, one_mul]
    refine Subtype.ext (ext ?_ hy₀)
    change normScale (φ (y (0, p))) p.1.vec = p.1.vec
    rw [hy₀, ← norm_vec p.1, normScale_norm]
  · have hy₁ : y (1, p) = (collarCoord ρ φ hc p).1 := by
      rw [← hc.apply_zero]
      refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
      change (1 - ((1 : I) : ℝ)) * _ = 0
      rw [Set.Icc.coe_one, sub_self, zero_mul]
    refine Subtype.ext (ext ?_ hy₁)
    change normScale (φ (y (1, p))) p.1.vec = 0
    rw [hy₁, (hB _).2 (collarCoord ρ φ hc p).1.2, normScale_zero_left]

include hφ hφ₀ hB hc in
theorem isPathConnected_overCollar [PathConnectedSpace B] :
    IsPathConnected (overCollar ρ φ c) := by
  obtain ⟨H⟩ := homotopic_collarZero (ρ := ρ) hφ hφ₀ hB hc
  refine isPathConnected_iff_pathConnectedSpace.2 ?_
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  have h₁ : ∀ p : overCollar ρ φ c, Joined p (collarZero ρ hB hc b₀) := fun p =>
    Joined.trans ⟨H.evalAt p⟩ ((PathConnectedSpace.joined (collarCoord ρ φ hc p).1 b₀).map
      (collarZero ρ hB hc).continuous)
  exact ⟨⟨collarZero ρ hB hc b₀⟩, fun p q => (h₁ p).trans (h₁ q).symm⟩

include hφ hφ₀ hB hc in
theorem isPathConnected_offRay_inter_overCollar [PathConnectedSpace B] (hu : ‖u‖ = 1) :
    IsPathConnected (offRay ρ φ u ∩ overCollar ρ φ c) := by
  have hpos : ∀ z : B × Ioo (0 : ℝ) 1, 0 < φ (c (z.1, ⟨z.2, z.2.2.1.le, z.2.2.2⟩)) := fun z =>
    lt_of_le_of_ne (hφ₀ _) fun h => z.2.2.1.ne' ((collar_eq_zero_iff hB hc _ _).1 h.symm)
  have hn : ∀ z : B × Ioo (0 : ℝ) 1, ‖-(φ (c (z.1, ⟨z.2, z.2.2.1.le, z.2.2.2⟩)) • u)‖ =
      φ (c (z.1, ⟨z.2, z.2.2.1.le, z.2.2.2⟩)) := fun z => by
    rw [norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg (hφ₀ _)]
  have hy : Continuous fun z : B × Ioo (0 : ℝ) 1 => c (z.1, ⟨z.2, z.2.2.1.le, z.2.2.2⟩) :=
    hc.isOpenEmbedding.continuous.comp (by fun_prop)
  let q : B × Ioo (0 : ℝ) 1 → ComplementaryModel ρ φ := fun z =>
    mk (-(φ (c (z.1, ⟨z.2, z.2.2.1.le, z.2.2.2⟩)) • u)) _ (hn z)
  have hq : Continuous q := continuous_mk ((continuous_neg_smul hφ u).comp hy) hy hn
  have hqm : ∀ z, q z ∈ offRay ρ φ u ∩ overCollar ρ φ c := fun z =>
    ⟨mk_mem_offRay _ (neg_smul_ne hu (hpos z)), mem_range_self _⟩
  have : PathConnectedSpace (Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo 0 1).isPathConnected ⟨1 / 2, by norm_num⟩)
  have hjoin : ∀ z z', JoinedIn (offRay ρ φ u ∩ overCollar ρ φ c) (q z) (q z') := fun z z' =>
    ⟨(PathConnectedSpace.somePath z z').map hq, fun _ => hqm _⟩
  have hp : ∀ p ∈ offRay ρ φ u ∩ overCollar ρ φ c,
      ∃ z, JoinedIn (offRay ρ φ u ∩ overCollar ρ φ c) p (q z) := by
    rintro p ⟨hp₁, ⟨b, t⟩, hbt⟩
    have ht : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h =>
      (pos_of_mem_offRay hp₁).ne' (hbt ▸ (collar_eq_zero_iff hB hc b t).2 h.symm)
    refine ⟨(b, ⟨t, ht, t.2.2⟩),
      (joinedIn_offRay (q := q (b, ⟨t, ht, t.2.2⟩)) hu hp₁ ?_ hbt).mono ?_⟩
    · change -(φ (c (b, t)) • u) = _
      rw [hbt]
    · rintro y ⟨hy₁, hy₂⟩
      exact ⟨hy₁, (b, t), hbt.trans hy₂.symm⟩
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  let z₀ : B × Ioo (0 : ℝ) 1 := (b₀, ⟨1 / 2, by norm_num⟩)
  refine ⟨q z₀, hqm z₀, fun {p} h => ?_⟩
  obtain ⟨z, hz⟩ := hp p h
  exact (hjoin z₀ z).trans hz.symm

include hφ hφ₀ hB hc in
/-- **The points off a ray and the part over a collar have a simply connected union.** -/
theorem isSimplyConnected_offRay_union_overCollar [T2Space X] [CompactSpace B]
    [PathConnectedSpace B] [SimplyConnectedSpace X] (hu : ‖u‖ = 1) :
    IsSimplyConnected (offRay ρ φ u ∪ overCollar ρ φ c) := by
  have hA : IsSimplyConnected (offRay ρ φ u) :=
    ((offRayEquiv ρ hφ hφ₀ hu hB).trans (collarPushEquiv hc)).simplyConnectedSpace
  have hn : ∀ x, ‖-(φ x • u)‖ = φ x := fun x => by
    rw [norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg (hφ₀ x)]
  have hg : ∀ x, (mk (-(φ x • u)) x (hn x) : ComplementaryModel ρ φ) ∈
      offRay ρ φ u ∪ overCollar ρ φ c := fun x => by
    rcases (hφ₀ x).eq_or_lt with h | h
    · exact .inr (mem_overCollar_of_eq_zero hB hc h.symm)
    · exact .inl (mk_mem_offRay _ (neg_smul_ne hu h))
  let g : C(X, (offRay ρ φ u ∪ overCollar ρ φ c : Set (ComplementaryModel ρ φ))) :=
    ⟨fun x => ⟨mk (-(φ x • u)) x (hn x), hg x⟩,
      (continuous_mk (continuous_neg_smul hφ u) continuous_id hn).subtype_mk hg⟩
  refine isSimplyConnected_union_of_homotopic (isOpen_offRay u) (isOpen_overCollar hc) hA
    (isPathConnected_overCollar hφ hφ₀ hB hc)
    (isPathConnected_offRay_inter_overCollar hφ hφ₀ hB hc hu)
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)).comp
      (ContinuousMap.fst.comp (collarCoord ρ φ hc))) g ?_
  have h₁ := (ContinuousMap.Homotopic.refl (⟨inclusion subset_union_right,
    continuous_inclusion subset_union_right⟩ : C(overCollar ρ φ c,
      (offRay ρ φ u ∪ overCollar ρ φ c : Set (ComplementaryModel ρ φ))))).comp
        (homotopic_collarZero (ρ := ρ) hφ hφ₀ hB hc)
  convert! h₁ using 1
  refine ContinuousMap.ext fun p => Subtype.ext (ext ?_
    ((base_mk _ _ _).trans (base_mk _ _ _).symm))
  symm
  change (0 : EuclideanSpace ℝ (Fin k)) = -(φ (collarCoord ρ φ hc p).1 • u)
  rw [(hB _).2 (collarCoord ρ φ hc p).1.2, zero_smul, neg_zero]

include hφ hφ₀ hB hc in
/-- **The model over a simply connected space is simply connected**, if the zero set `B` of `φ` is
compact, path connected and collared. -/
theorem simplyConnectedSpace [NeZero k] [T2Space X] [CompactSpace B] [PathConnectedSpace B]
    [SimplyConnectedSpace X] : SimplyConnectedSpace (ComplementaryModel ρ φ) := by
  let u : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h₁ := isSimplyConnected_offRay_union_overCollar (ρ := ρ) hφ hφ₀ hB hc hu
  have h₂ := isSimplyConnected_offRay_union_overCollar (ρ := ρ) hφ hφ₀ hB hc hu'
  have hN := isPathConnected_overCollar (ρ := ρ) hφ hφ₀ hB hc
  have ho : ∀ v, IsOpen (offRay ρ φ v ∪ overCollar ρ φ c) := fun v =>
    (isOpen_offRay v).union (isOpen_overCollar hc)
  have : SimplyConnectedSpace (offRay ρ φ u ∪ overCollar ρ φ c : Set _) := h₁
  have : SimplyConnectedSpace (offRay ρ φ (-u) ∪ overCollar ρ φ c : Set _) := h₂
  refine simplyConnectedSpace_of_interior_union (A := offRay ρ φ u ∪ overCollar ρ φ c)
    (B := offRay ρ φ (-u) ∪ overCollar ρ φ c) ?_ ?_
  · rw [(ho _).interior_eq, (ho _).interior_eq]
    refine eq_univ_of_forall fun p => ?_
    by_cases h₃ : p ∈ offRay ρ φ u
    · exact .inl (.inl h₃)
    by_cases h₄ : p ∈ offRay ρ φ (-u)
    · exact .inr (.inl h₄)
    refine .inl (.inr (mem_overCollar_of_eq_zero hB hc ?_))
    have h₅ : p.vec = ‖p.vec‖ • u := not_not.1 h₃
    have h₆ : p.vec = ‖p.vec‖ • -u := not_not.1 h₄
    have h₇ : (2 * ‖p.vec‖) • u = 0 := by
      rw [smul_neg] at h₆
      rw [two_mul, add_smul]
      exact add_eq_zero_iff_eq_neg.2 (h₅.symm.trans h₆)
    rw [← norm_vec p]
    linarith [(smul_eq_zero.1 h₇).resolve_right hu₀]
  · obtain ⟨p₀, hp₀⟩ := hN.nonempty
    have hsub : overCollar ρ φ c ⊆ (offRay ρ φ u ∪ overCollar ρ φ c) ∩
        (offRay ρ φ (-u) ∪ overCollar ρ φ c) := fun _ h => ⟨.inr h, .inr h⟩
    have hjoin : ∀ p ∈ (offRay ρ φ u ∪ overCollar ρ φ c) ∩ (offRay ρ φ (-u) ∪ overCollar ρ φ c),
        ∃ q ∈ overCollar ρ φ c, JoinedIn ((offRay ρ φ u ∪ overCollar ρ φ c) ∩
          (offRay ρ φ (-u) ∪ overCollar ρ φ c)) p q := by
      intro p hp
      by_cases hpN : p ∈ overCollar ρ φ c
      · exact ⟨p, hpN, .refl hp⟩
      have hp₁ : p ∈ offRay ρ φ u := hp.1.resolve_right hpN
      have hp₂ : p ∈ offRay ρ φ (-u) := hp.2.resolve_right hpN
      have hw : p.vec ≠ 0 := vec_ne_zero_of_mem_offRay hp₁
      have hray : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 → p ∈ offRay ρ φ v →
          ∀ s : ℝ, 0 ≤ s → p.vec ≠ s • v := fun v hv hpv s hs h => hpv (by
        have h₃ : ‖p.vec‖ = s := by rw [h, norm_smul, hv, mul_one, Real.norm_of_nonneg hs]
        rw [h₃]
        exact h)
      obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
      let γ : Path p.base (b₀ : X) := PathConnectedSpace.somePath _ _
      have hn : ∀ t, ‖normScale (φ (γ t)) p.vec‖ = φ (γ t) := fun t =>
        norm_normScale (hφ₀ _) fun h => absurd h hw
      have hmem : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 → p ∈ offRay ρ φ v → ∀ t,
          (mk (normScale (φ (γ t)) p.vec) (γ t) (hn t) : ComplementaryModel ρ φ) ∈
            offRay ρ φ v ∪ overCollar ρ φ c := fun v hv hpv t => by
        rcases (hφ₀ (γ t)).eq_or_lt with h | h
        · exact .inr (mem_overCollar_of_eq_zero hB hc h.symm)
        · exact .inl (mk_mem_offRay _ (normScale_ne_norm_smul h (hray v hv hpv)))
      refine ⟨mk (normScale (φ (γ 1)) p.vec) (γ 1) (hn 1),
        mem_overCollar_of_eq_zero hB hc ?_, ⟨⟨⟨fun t => mk (normScale (φ (γ t)) p.vec) (γ t) (hn t),
          ?_⟩, ext ?_ γ.source, rfl⟩, fun t => ⟨hmem u hu hp₁ t, hmem (-u) hu' hp₂ t⟩⟩⟩
      · change φ (γ 1) = 0
        rw [γ.target]
        exact (hB _).2 b₀.2
      · exact continuous_mk (continuous_normScale (hφ.comp γ.continuous) continuous_const
          (fun _ => hφ₀ _) fun _ h => absurd h hw) γ.continuous hn
      · change normScale (φ (γ 0)) p.vec = p.vec
        rw [γ.source, ← norm_vec p, normScale_norm]
    refine ⟨p₀, hsub hp₀, fun {p} hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := hjoin p hp
    exact ((hN.joinedIn p₀ hp₀ q hq).mono hsub).trans hpq.symm

end Collar

end ComplementaryModel

namespace IsComplementaryAction

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {d m : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MulAction G M] [ContinuousSMul G M]
  (h : IsComplementaryAction ρ m M)
include h

/-- The fixed point set is an integral cohomology sphere, of dimension `m`. -/
theorem isIntCohomologySphere_fixedPoints (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hm : m ≠ 0) : Cech.IsIntCohomologySphere (fixedPoints G M) m := by
  have := hG.isTopologicalGroup
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  obtain ⟨x₀, hx₀, hloc⟩ := h.exists_fixedPoint
  let := (nonempty_chartedSpace_of_isLocallyEuclideanAt h.isLocallyEuclideanAt).some
  have hdm : m + d + 1 - d - 1 = m := by omega
  have h₁ := complementaryDimension_sphere hG h.isLocallySmooth h.isIntCohomologySphere
    (h.isPrincipalIsotropy hu) (h.coveringDim_quotient_vectorStabilizer hu) (by omega) hx₀
    (by rwa [hdm])
  rwa [hdm] at h₁

/-- The boundary of the orbit space is path connected. -/
theorem pathConnectedSpace_manifoldBoundary (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hm : m ≠ 0) : PathConnectedSpace (manifoldBoundary (orbitRel.Quotient G M) m) := by
  obtain ⟨hX, hB⟩ := h.isManifoldWithBoundaryOfDim_and_boundary hG hm
  have h₁ := (h.isIntCohomologySphere_fixedPoints hG hm).preconnectedSpace hm
  have h₂ : ConnectedSpace (manifoldBoundary (orbitRel.Quotient G M) m) := by
    obtain ⟨x, hx, -⟩ := h.exists_fixedPoint
    rw [hB]
    exact isConnected_iff_connectedSpace.1 ⟨⟨_, x, hx, rfl⟩,
      (isPreconnected_iff_preconnectedSpace.2 h₁).image _ continuous_quotient_mk'.continuousOn⟩
  let := hX.chartedSpace
  rw [manifoldBoundary_eq_boundary] at h₂ ⊢
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m))
    ((𝓡∂ (m + 1)).boundary (orbitRel.Quotient G M))
  exact pathConnectedSpace_iff_connectedSpace.2 h₂

omit [CompactSpace G] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ContinuousSMul G M] in
/-- The representation `ρ` is transitive on the unit sphere. -/
theorem exists_orthogonalOp_eq {u v : EuclideanSpace ℝ (Fin (d + 1))} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : ∃ g, orthogonalOp ρ g u = v := by
  obtain ⟨x, hx⟩ := h.exists_notMem_fixedPoints
  obtain ⟨e, he⟩ := h.exists_orbit_homeomorph x hx
  obtain ⟨y, hy⟩ := e.surjective ⟨u, by simpa using hu⟩
  obtain ⟨z, hz⟩ := e.surjective ⟨v, by simpa using hv⟩
  obtain ⟨g, hg⟩ := exists_smul_eq G y z
  refine ⟨g, ?_⟩
  have h₁ := he g y
  rw [hg, hy, hz] at h₁
  exact h₁.symm

/-- **`M` is simply connected if `M/G` is** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.2.1, p. 230). By uniqueness `M` is homeomorphic to the model over `M/G`. -/
theorem simplyConnectedSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hm : m ≠ 0)
    (hρ : Continuous ρ) [SimplyConnectedSpace (orbitRel.Quotient G M)] :
    SimplyConnectedSpace M := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : CompactSpace (orbitRel.Quotient G M) := inferInstanceAs (CompactSpace (Quotient _))
  have hX := (h.isManifoldWithBoundaryOfDim_and_boundary hG hm).1
  have hXa := h.isAcyclic_quotient hG hm
  have := hX.secondCountableTopology
  have := h.pathConnectedSpace_manifoldBoundary hG hm
  have : CompactSpace (manifoldBoundary (orbitRel.Quotient G M) m) :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  have hρt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ g, orthogonalOp ρ g u = v := fun _ _ => h.exists_orthogonalOp_eq
  obtain ⟨φ, hφ, hφ₀, hB⟩ := hX.exists_boundaryFunction hXa
  obtain ⟨c, hc⟩ := hX.exists_isCollar
  have := ComplementaryModel.simplyConnectedSpace (ρ := ρ) hφ hφ₀ hB hc
  have := ComplementaryModel.compactSpace (ρ := ρ) hφ
  have := ComplementaryModel.continuousSMul (φ := φ) hρ
  obtain ⟨e, -⟩ := ComplementaryModel.exists_quotientHomeomorph (ρ := ρ) hρt hφ hφ₀
  obtain ⟨F, -⟩ := h.exists_homeomorph hG hm
    (ComplementaryModel.isComplementaryAction hG hρ hρt hX hXa hφ hφ₀ hB) e.symm
  exact F.toHomotopyEquiv.simplyConnectedSpace

end IsComplementaryAction

end TopComb

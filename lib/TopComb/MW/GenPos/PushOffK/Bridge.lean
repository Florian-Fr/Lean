module

public import TopComb.MW.GenPos.PushOffK.Collar
public import TopComb.MW.GenPos.PushOffK.Links
public import TopComb.PLMfd.Geometric
public import TopComb.Unknot.LinkPair

@[expose] public section

/-!
# From a triangulation to barycentric coordinates

Let `K` be a finite geometric simplicial complex. Its vertex set `V = K.vertices` and the
predicate `KF K` (faces of `vertexComplex K`) describe `K` in barycentric coordinates: the
coordinate realization `Xs (KF K)` is mapped onto `|K|` by the linear map `baryMap K`, injectively
(`TopComb.injOn_baryMap`). This file translates what the collar theorem
(`TopComb.MW.PushOffK.exists_collar`) needs:
* `TopComb.MW.PushOffK.baryMap_mem_full_iff`: for a full subcomplex `J`, a point lies in `|J|` exactly
  when its coordinates are supported on the vertices of `K` in `|J|`;
* `TopComb.MW.PushOffK.dimLE_preimage`: `baryMap K` is injective on each simplex, so preimages do not
  raise dimension;
* `TopComb.MW.PushOffK.isPLSphere_Lk`: the coordinate link of a face is PL homeomorphic, by `baryMap`,
  to the geometric link `faceLink K σ` (`TopComb.MW.PushOffK.image_baryMap_Lk`).
-/

noncomputable section

open Set Module TopComb Finset Geometry TauCeti PreAbstractSimplicialComplex

namespace TopComb.MW.PushOffK

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} [Fintype K.vertices] [DecidableEq K.vertices]

/-- The faces of `K`, in coordinates on its vertex set. -/
def KF (K : SimplicialComplex ℝ E) : Finset K.vertices → Prop := fun σ => σ ∈ vertexComplex K

omit [FiniteDimensional ℝ E] [Fintype K.vertices] [DecidableEq K.vertices] in
theorem isFaces_KF : IsFaces (KF K) := fun _ _ hτ hστ hσ =>
  ((vertexComplex K).isRelLowerSet_faces hτ).2 hστ hσ

omit [FiniteDimensional ℝ E] in
theorem xs_KF : Xs (KF K) = realizedCoords (vertexComplex K) := by
  ext z
  rw [mem_realizedCoords_iff]
  rfl

omit [FiniteDimensional ℝ E] [DecidableEq K.vertices] in
theorem supp_map_eq_suppFace (z : K.vertices → ℝ) :
    (supp z).map (Function.Embedding.subtype _) = suppFace z := rfl

omit [FiniteDimensional ℝ E] in
theorem baryMap_mem_space {z : K.vertices → ℝ} (hz : z ∈ Xs (KF K)) : baryMap K z ∈ K.space := by
  rw [← image_baryMap]
  exact ⟨z, xs_KF (K := K) ▸ hz, rfl⟩

omit [FiniteDimensional ℝ E] [DecidableEq K.vertices] in
/-- **Coordinates of a point of a simplex.** -/
theorem exists_coords {ρ : Finset E} (hρ : ρ ∈ K.faces) {y : E}
    (hy : y ∈ convexHull ℝ (ρ : Set E)) :
    ∃ z ∈ Xs (KF K), (∀ v : K.vertices, z v ≠ 0 → (v : E) ∈ ρ) ∧ baryMap K z = y := by
  classical
  obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull.1 hy
  set ρ' : Finset K.vertices := univ.filter fun v => (v : E) ∈ ρ
  have hρ' : ρ'.map (Function.Embedding.subtype _) = ρ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, ρ']
    exact ⟨fun ⟨v, hv, hvy⟩ => hvy ▸ hv, fun hy' =>
      ⟨⟨y, mem_vertices_of_mem_faces hρ hy'⟩, hy', rfl⟩⟩
  set z : K.vertices → ℝ := fun v => if (v : E) ∈ ρ then w v else 0
  have hsum : ∀ (f : E → E), ∑ v, z v • f v = ∑ y ∈ ρ, w y • f y := by
    intro f
    rw [← hρ', Finset.sum_map]
    rw [← Finset.sum_subset (subset_univ ρ') fun v _ hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ'] at hv
      simp [z, hv]]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ'] at hv
    simp [z, hv]
  have hz1 : ∑ v, z v = 1 := by
    rw [← hw1, ← hρ', Finset.sum_map]
    rw [← Finset.sum_subset (subset_univ ρ') fun v _ hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ'] at hv
      simp [z, hv]]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ'] at hv
    simp [z, hv]
  have hsuppρ : supp z ⊆ ρ' := fun v hv => by
    rw [mem_supp] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ']
    by_contra h; exact hv (by simp [z, h])
  refine ⟨z, ⟨fun v => ?_, hz1, ?_⟩, fun v hv => ?_, ?_⟩
  · simp only [z]; split_ifs with h; exacts [hw0 _ h, le_rfl]
  · refine isFaces_KF _ _ ?_ hsuppρ (supp_nonempty_of_sum hz1)
    change ρ'.map (Function.Embedding.subtype _) ∈ K.faces
    rw [hρ']; exact hρ
  · by_contra h; exact hv (by simp [z, h])
  · rw [baryMap_apply, ← hwy, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    simpa using hsum id

/-- The vertices of `K` lying in `X`. -/
def vtxIn (K : SimplicialComplex ℝ E) [Fintype K.vertices] (X : Set E) : Finset K.vertices :=
  open Classical in univ.filter fun v => (v : E) ∈ X

omit [FiniteDimensional ℝ E] [DecidableEq K.vertices] in
theorem mem_vtxIn {X : Set E} {v : K.vertices} : v ∈ vtxIn K X ↔ (v : E) ∈ X := by
  classical
  simp [vtxIn]

omit [FiniteDimensional ℝ E] in
/-- **Full subcomplexes in coordinates.** If `J` is full in `K`, a point of `|K|` lies in `|J|`
exactly when its coordinates are supported on the vertices in `|J|`. -/
theorem baryMap_mem_full_iff {J : SimplicialComplex ℝ E} (hJK : IsFullIn J K)
    {z : K.vertices → ℝ} (hz : z ∈ Xs (KF K)) :
    baryMap K z ∈ J.space ↔ SuppIn z (vtxIn K J.space) := by
  have hzR : z ∈ realizedCoords (vertexComplex K) := xs_KF (K := K) ▸ hz
  constructor
  · intro hy
    obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨z', hz', hz'τ, hz'y⟩ := exists_coords (hJK.1 hτ) hyτ
    have hzz : z = z' := injOn_baryMap (K := K) hzR (xs_KF (K := K) ▸ hz') hz'y.symm
    intro v hv
    by_contra h
    apply hv
    rw [mem_vtxIn]
    exact J.convexHull_subset_space hτ (subset_convexHull ℝ _ (hz'τ v (hzz ▸ h)))
  · intro hW
    have hσ := suppFace_mem hzR
    obtain ⟨v₀, hv₀⟩ := supp_nonempty hz
    have hv₀J : (v₀ : E) ∈ J.space := by
      by_contra h
      exact mem_supp.1 hv₀ (hW v₀ (by rwa [mem_vtxIn]))
    have hv₀σ : (v₀ : E) ∈ suppFace z := Finset.mem_map_of_mem _ hv₀
    obtain ⟨τ, hτJ, hτσ, -, hall⟩ := hJK.2 _ hσ _ (subset_convexHull ℝ _ hv₀σ) hv₀J
    have hστ : suppFace z ⊆ τ := fun y hy => by
      refine hall y hy ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      by_contra h
      exact mem_supp.1 hv (hW v (by rwa [mem_vtxIn]))
    rw [le_antisymm hτσ hστ] at hτJ
    exact J.convexHull_subset_space hτJ (baryMap_mem_convexHull hzR)

omit [FiniteDimensional ℝ E] in
/-- `TopComb.MW.PushOffK.baryMap_mem_full_iff`, for a set `X = |J|`. -/
theorem baryMap_mem_full_iff' {J : SimplicialComplex ℝ E} (hJK : IsFullIn J K) {X : Set E}
    (hJX : J.space = X) {z : K.vertices → ℝ} (hz : z ∈ Xs (KF K)) :
    baryMap K z ∈ X ↔ SuppIn z (vtxIn K X) := by
  subst hJX
  exact baryMap_mem_full_iff hJK hz

omit [FiniteDimensional ℝ E] in
/-- `baryMap K` is injective on the directions of a simplex. -/
theorem eq_zero_of_baryMap_eq_zero {σ : Finset K.vertices} (hσ : KF K σ) {w : K.vertices → ℝ}
    (hw : SuppIn w σ) (hw0 : ∑ x, w x = 0) (hb : baryMap K w = 0) : w = 0 := by
  have hσne : σ.Nonempty := ((vertexComplex K).isRelLowerSet_faces hσ).1
  have hc : (0 : ℝ) < σ.card := by exact_mod_cast hσne.card_pos
  set S := ∑ x, |w x|
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => abs_nonneg _
  set ε := ((σ.card : ℝ) * (S + 1))⁻¹
  have hε : 0 < ε := inv_pos.2 (by positivity)
  have hεw : ∀ x, ε * |w x| ≤ (σ.card : ℝ)⁻¹ := by
    intro x
    have h1 : |w x| ≤ S + 1 := by
      have := Finset.single_le_sum (fun y _ => abs_nonneg (w y)) (mem_univ x); linarith
    calc ε * |w x| ≤ ε * (S + 1) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = (σ.card : ℝ)⁻¹ := by simp only [ε]; field_simp
  have hmem : ∀ c : ℝ, |c| ≤ 1 → bary σ + (c * ε) • w ∈ Xs (KF K) := by
    intro c hc1
    have hsum : ∑ x, (bary σ + (c * ε) • w) x = 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw0, mul_zero, add_zero, sum_bary hσne]
    have hsupp : supp (bary σ + (c * ε) • w) ⊆ σ := fun x hx => by
      by_contra h
      apply mem_supp.1 hx
      simp [bary_of_notMem h, hw x h]
    refine ⟨fun x => ?_, hsum, isFaces_KF _ _ hσ hsupp (supp_nonempty_of_sum hsum)⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ σ
    · rw [bary_of_mem hx]
      have h1 := hεw x
      have h2 : |c * ε * w x| ≤ ε * |w x| := by
        rw [abs_mul, abs_mul, abs_of_pos hε]
        have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hε.le (abs_nonneg (w x)))
        linarith
      have := neg_abs_le (c * ε * w x)
      linarith
    · simp [bary_of_notMem hx, hw x hx]
  have heq := injOn_baryMap (K := K) (xs_KF (K := K) ▸ hmem 1 (by simp))
    (xs_KF (K := K) ▸ hmem (-1) (by simp)) (by simp [map_add, map_smul, hb])
  have : (2 * ε) • w = 0 := by
    have := congrArg (fun x => x - bary σ + ε • w) heq
    simp only [add_sub_cancel_left, neg_mul, one_mul, neg_smul, neg_add_cancel] at this
    rw [← this, two_mul, add_smul]
  exact (smul_eq_zero.1 this).resolve_left (by positivity)

/-- **Preimages under `baryMap` do not raise dimension.** -/
theorem dimLE_preimage {Y : Set E} {d : ℤ} (hY : DimLE Y d) :
    DimLE (Xs (KF K) ∩ baryMap K ⁻¹' Y) d := by
  classical
  obtain ⟨n, Q, hYQ, hQ⟩ := hY
  set Sf : Finset (Finset K.vertices) := univ.filter fun σ => KF K σ
  set T : Finset (Finset K.vertices × Fin n) := Sf ×ˢ (univ : Finset (Fin n))
  have hsub : Xs (KF K) ∩ baryMap K ⁻¹' Y ⊆ ⋃ p ∈ (T : Set (Finset K.vertices × Fin n)),
      {z | SuppIn z p.1 ∧ ∑ x, z x = 1 ∧ baryMap K z ∈ Q p.2} := by
    rintro z ⟨hz, hzY⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hYQ hzY)
    exact mem_iUnion₂.2 ⟨(supp z, i), by simp [T, Sf, hz.2.2], suppIn_supp z, hz.2.1, hi⟩
  refine (DimLE.biUnion (Finset.finite_toSet _) fun p hp => ?_).mono hsub le_rfl
  obtain ⟨σ, i⟩ := p
  have hσ : KF K σ := by
    have hp' : (σ, i) ∈ T := hp
    rw [Finset.mem_product, Finset.mem_filter] at hp'
    exact hp'.1.2
  let N : Submodule ℝ (K.vertices → ℝ) :=
    slabDir σ ∅ ⊓ (Q i).direction.comap (baryMap K).toLinearMap
  refine dimLE_of_sub_mem N (fun a ha b hb => ⟨⟨fun x hx => ?_, ?_, by simp⟩, ?_⟩) ?_
  · simp [ha.1 x hx, hb.1 x hx]
  · simp [Finset.sum_sub_distrib, ha.2.1, hb.2.1]
  · change baryMap K (a - b) ∈ (Q i).direction
    rw [map_sub]
    exact AffineSubspace.vsub_mem_direction ha.2.2 hb.2.2
  · let f : N →ₗ[ℝ] (Q i).direction :=
      { toFun := fun w => ⟨baryMap K w, w.2.2⟩
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      have h0 : baryMap K w = 0 := congrArg Subtype.val hw
      exact Subtype.ext (eq_zero_of_baryMap_eq_zero hσ w.2.1.1 w.2.1.2.1 h0)
    have := LinearMap.finrank_le_finrank_of_injective hf
    have := hQ i
    omega

/-! ### Links -/

omit [FiniteDimensional ℝ E] in
theorem isCompactPolyhedron_Lk (σ : Finset K.vertices) : IsCompactPolyhedron (Lk (KF K) σ) := by
  classical
  set T : Finset (Finset K.vertices) :=
    univ.filter fun τ => Disjoint τ σ ∧ KF K (τ ∪ σ) ∧ τ.Nonempty
  have heq : Lk (KF K) σ = ⋃ τ ∈ T, dualCell τ ∅ := by
    ext c
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hc, h0, hF⟩
      refine ⟨supp c, ?_, hc.1, suppIn_supp c, hc.2.1, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
      refine ⟨Finset.disjoint_left.2 fun x hx hxσ => mem_supp.1 hx (h0 x hxσ), hF,
        supp_nonempty hc⟩
    · rintro ⟨τ, hτ, h0, hτc, h1, -⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hτ
      obtain ⟨hdis, hF, -⟩ := hτ
      have hsub := supp_subset_of_suppIn hτc
      refine ⟨⟨h0, h1, isFaces_KF _ _ hF (hsub.trans Finset.subset_union_left)
        (supp_nonempty_of_sum h1)⟩, fun v hv => hτc v (Finset.disjoint_right.1 hdis hv),
        isFaces_KF _ _ hF (Finset.union_subset_union hsub le_rfl) ?_⟩
      exact (supp_nonempty_of_sum h1).mono Finset.subset_union_left
  rw [heq]
  exact isCompactPolyhedron_biUnion T fun τ _ => (isCell_dualCell τ ∅).isCompactPolyhedron

omit [FiniteDimensional ℝ E] in
/-- The coordinate link is carried onto the geometric link. -/
theorem image_baryMap_Lk [DecidableEq E] (σ : Finset K.vertices) :
    baryMap K '' Lk (KF K) σ = (TopComb.faceLink K (σ.map (Function.Embedding.subtype _))).space := by
  classical
  ext y
  constructor
  · rintro ⟨c, ⟨hc, h0, hF⟩, rfl⟩
    have hcR : c ∈ realizedCoords (vertexComplex K) := xs_KF (K := K) ▸ hc
    refine SimplicialComplex.mem_space_iff.2 ⟨suppFace c, ?_, baryMap_mem_convexHull hcR⟩
    rw [mem_faceLink_faces]
    refine ⟨suppFace_mem hcR, ?_, ?_⟩
    · rw [← supp_map_eq_suppFace, Finset.disjoint_map]
      exact Finset.disjoint_left.2 fun x hx hxσ => mem_supp.1 hx (h0 x hxσ)
    · rw [← supp_map_eq_suppFace, ← Finset.map_union]
      exact hF
  · intro hy
    obtain ⟨ρ, hρ, hyρ⟩ := SimplicialComplex.mem_space_iff.1 hy
    rw [mem_faceLink_faces] at hρ
    obtain ⟨hρK, hdis, hρσ⟩ := hρ
    obtain ⟨c, hc, hcρ, rfl⟩ := exists_coords hρK hyρ
    refine ⟨c, ⟨hc, fun v hv => ?_, ?_⟩, rfl⟩
    · by_contra h
      exact Finset.disjoint_left.1 hdis (hcρ v h) (Finset.mem_map_of_mem _ hv)
    · set ρ' : Finset K.vertices := univ.filter fun v => (v : E) ∈ ρ
      have hsub : supp c ∪ σ ⊆ ρ' ∪ σ := Finset.union_subset_union (fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ']
        exact hcρ v (mem_supp.1 hv)) le_rfl
      have hF : KF K (ρ' ∪ σ) := by
        change (ρ' ∪ σ).map (Function.Embedding.subtype _) ∈ K.faces
        rw [Finset.map_union]
        convert hρσ using 2
        ext y
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.subtype_apply, ρ']
        exact ⟨fun ⟨v, hv, hvy⟩ => hvy ▸ hv, fun hy' =>
          ⟨⟨y, mem_vertices_of_mem_faces hρK hy'⟩, hy', rfl⟩⟩
      exact isFaces_KF _ _ hF hsub ((supp_nonempty hc).mono Finset.subset_union_left)

/-- **Coordinate links are PL spheres** at faces whose vertices are interior points. -/
theorem isPLSphere_Lk [DecidableEq E] {m : ℕ} {M : Set E} (hM : IsPLManifold m M)
    (hK : Triangulates K M) {σ : Finset K.vertices} (hσ : KF K σ)
    (hint : ∀ v ∈ σ, IsPLInteriorPoint m M v) (hm : σ.card + 1 ≤ m) :
    IsPLSphere (m - σ.card) (Lk (KF K) σ) := by
  have hσne : σ.Nonempty := ((vertexComplex K).isRelLowerSet_faces hσ).1
  have hσc := hσne.card_pos
  have hS := isPLSphere_faceLink_of_interior hM hK (σ.card - 1) (σ := σ.map
    (Function.Embedding.subtype _)) hσ (by rw [Finset.card_map]; have := hσne.card_pos; omega)
    (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      exact hint w hw) (by omega)
  rw [Finset.card_map] at hS
  have e := PLEquiv.ofInjOn' (isCompactPolyhedron_Lk σ)
    (isPLOn_continuousAffineMap (baryMap K).toContinuousAffineMap _)
    ((injOn_baryMap (K := K)).mono fun c hc => xs_KF (K := K) ▸ hc.1) (image_baryMap_Lk σ)
  exact hS.of_plEquiv e.symm

end TopComb.MW.PushOffK

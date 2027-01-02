import SphericalRips.RipsMarkLadderTetGeo
import SphericalRips.RipsSweepQ3

/-!
# The pole subspace `K_B ⊆ B₈(r₇)` of the rotation sweep

Manuscript, Section "The rotation sweep", Proposition `prop:sweep`: a step of an elementary proof
of `prop:sweep` (not the manuscript's, which uses the Borel construction and the Serre spectral
sequence; the subspace `K_B` does not occur in the manuscript). Let `B₇ = B₈(r₇)` be the
non-merging balanced law space at `r₇` (`SphericalRips.SweepLaw.B7`), on which the rotations `K`
about the pole `e₀` act (`SphericalRips.SweepLaw.actB`). The marked lift `L_a` (module
`RipsMarkLiftLaw`) sends a circle law to the law with apex `e₀` of weight `a / (1 + a)` and the
circle law on the ring at height `-a`. The subspace

`K_B = L_{[1/3, a₇]}(T₃) ∪ L_{a₇}(T₇)`

(`SphericalRips.SweepLaw.KB`) is the union of the *parameter cylinder* of the circle laws
`T₃ = C₇(u₃)` of the regular triangles over the lift parameters `a ∈ [1/3, a₇]` and the lift of the
circle law space `T₇ = C₇(u₇)` at `a = a₇`.

* `SphericalRips.SweepLaw.parK_liftKey`, `SphericalRips.SweepLaw.liftKey_injective`: the lift
  parameter and the circle law are read off the law (the apex has first coordinate `1`, the ring
  points `-a`, and `∑ pᵢ (xᵢ)₀² = a`); hence the two lifts are closed embeddings.
* `SphericalRips.SweepLaw.homotopy_KB`: pushing the lift parameter up to `a₇` deforms `K_B` into
  `L_{a₇}(T₇) ≅ T₇`, which has the homology of `S⁵` (`hasSphereHomology_circ`). Hence
  **`H₁(K_B) = H₃(K_B) = 0`** (`SphericalRips.SweepLaw.isZero_KB`).
* `SphericalRips.SweepLaw.mapsTo_actB_KB`: `K_B` is invariant under `K`.
* `SphericalRips.SweepLaw.tetraSeven_actQ`: the regular-tetrahedron map `j : Q₃ → B₇` is
  `K`-equivariant, and `SphericalRips.SweepLaw.mapsTo_tetraSeven_CQ`: it maps the circle `C_Q` of
  the tetrahedra with a vertex at the pole into `K_B` (at `a = 1/3` the lift of the regular
  triangle is a regular tetrahedron with apex `e₀`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Real Set unitInterval
open scoped RealInnerProductSpace

namespace SphericalRips.SweepLaw

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.Marked
open SphericalRips.CircLaw SphericalRips.MarkLift SphericalRips.MarkLadder SphericalRips.Sweep
open TopComb.Rips.Plateau TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame

/-! ### The spaces -/

/-- The law space `B₈(r₇)`. -/
abbrev B7 : Type := BLaw 3 8 α7 fun _ => True

/-- The circle laws with seven labels and pair bound `-cos u₃` (the regular triangles). -/
abbrev T3 : Type := BLaw 2 7 (-cos (uP 3)) fun _ => True

/-- The circle law space `T₇ = C₇(u₇)`. -/
abbrev T7 : Type := BLaw 2 7 (-cos (uP 7)) fun _ => True

instance : CompactSpace T3 := compactSpace_circ (p := 3) (by norm_num) 7

instance : CompactSpace T7 := compactSpace_circ (p := 7) (by norm_num) 7

theorem third_le_α7 : (1 : ℝ) / 3 ≤ α7 := by
  rw [α7_eq, ← aP_three]; exact (aP_lt_aP (by norm_num) (by norm_num)).le

/-- The lift parameters of the cylinder. -/
abbrev Par : Type := Icc ((1 : ℝ) / 3) α7

theorem liftData_cyl : LiftData 7 (-cos (uP 3)) α7 (1 / 3) α7 (fun _ => True) fun _ => True :=
  ⟨fun _ ha => liftParam_of (p := 3) (by norm_num) (by rw [aP_three]; exact ha.1) ha.2
    α7_lt_one, fun _ _ _ _ _ _ => trivial⟩

theorem liftData_top : LiftData 7 (-cos (uP 7)) α7 α7 α7 (fun _ => True) fun _ => True :=
  ⟨fun _ ha => liftParam_of (p := 7) (by norm_num) (by rw [← α7_eq]; exact ha.1) ha.2
    α7_lt_one, fun _ _ _ _ _ _ => trivial⟩

/-- The top parameter `a₇` of the cylinder. -/
def aTop : Par := ⟨α7, third_le_α7, le_rfl⟩

/-- The bottom parameter `1/3` of the cylinder. -/
def aBot : Par := ⟨1 / 3, le_rfl, third_le_α7⟩

/-- `a₇` as the only lift parameter of `T₇`. -/
def aTop' : Icc α7 α7 := ⟨α7, le_rfl, le_rfl⟩

/-- **The parameter cylinder** `(a, t) ↦ L_a(t)`, `a ∈ [1/3, a₇]`, `t ∈ T₃`. -/
def cylMap : C(Par × T3, B7) := liftB liftData_cyl

/-- **The lift `L_{a₇} : T₇ → B₇`.** -/
def topMap : C(T7, B7) :=
  (liftB liftData_top).comp ⟨fun t => (aTop', t), continuous_const.prodMk continuous_id⟩

/-- **The pole subspace `K_B = L_{[1/3, a₇]}(T₃) ∪ L_{a₇}(T₇)`.** -/
def KB : Set B7 := range cylMap ∪ range topMap

theorem key_cylMap (q : Par × T3) : (cylMap q).key = liftKey (q.1 : ℝ) q.2.key :=
  key_liftB liftData_cyl q.1 q.2

theorem key_topMap (t : T7) : (topMap t).key = liftKey α7 t.key :=
  key_liftB liftData_top aTop' t

/-! ### Reading off the lift parameter and the circle law -/

/-- The total weight of a law is one. -/
theorem sum_key {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (q : BLaw m N α C) :
    (q.key.map fun b => b.2).sum = 1 := by
  induction q using BLaw.ind with
  | h z =>
    rw [BLaw.key_mk]
    have h1 := sum_eq_lawKey z.1 (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1]
    exact z.2.2.2.2.2.1

/-- `∑ pᵢ (xᵢ)₀²` on keys. -/
def parK (κ : Multiset (Eu 3 × ℝ)) : ℝ := (κ.map fun b => b.2 * b.1 0 ^ 2).sum

/-- **The lift parameter of a lifted law**: `∑ pᵢ (xᵢ)₀² = a / (1 + a) + a² / (1 + a) = a`. -/
theorem parK_liftKey {a : ℝ} (ha : 0 ≤ a) {κ : Multiset (Eu 2 × ℝ)}
    (hκ : (κ.map fun b => b.2).sum = 1) : parK (liftKey a κ) = a := by
  have h1 : (1 : ℝ) + a ≠ 0 := by linarith
  unfold parK liftKey
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  have e1 : ((({(apexPt, a / (1 + a))} : Multiset (Eu 3 × ℝ)).filter fun b => b.2 ≠ 0).map
      fun b => b.2 * b.1 0 ^ 2).sum = a / (1 + a) := by
    by_cases h : a / (1 + a) = 0
    · rw [Multiset.filter_singleton, ite_eq_right (not_not.2 h)]
      simp [h]
    · rw [Multiset.filter_singleton, ite_eq_left h]
      simp
  have e2 : (κ.map ((fun b : Eu 3 × ℝ => b.2 * b.1 0 ^ 2) ∘
      fun b : Eu 2 × ℝ => (MarkLift.ringPt a b.1, b.2 / (1 + a)))).sum =
      (κ.map fun b => b.2).sum * (a ^ 2 / (1 + a)) := by
    rw [← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp_apply, MarkLift.ringPt_zero]
    field_simp
  rw [e1, e2, hκ]
  field_simp

/-- **The circle law of a lifted law**: `liftKey a` is injective. -/
theorem liftKey_injective {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : Function.Injective (liftKey a) := by
  intro κ κ' h
  have h1 : (1 : ℝ) + a ≠ 0 := by linarith
  refine Multiset.map_injective ?_ (add_left_cancel h)
  intro b b' hb
  simp only [Prod.mk.injEq] at hb
  exact Prod.ext (ringPt_injective (by nlinarith) hb.1) ((div_left_inj₀ h1).1 hb.2)

theorem par_nonneg (a : Par) : 0 ≤ (a : ℝ) := by linarith [a.2.1]

theorem par_lt_one (a : Par) : (a : ℝ) < 1 := lt_of_le_of_lt a.2.2 α7_lt_one

theorem α7_nonneg : 0 ≤ α7 := by linarith [third_le_α7]

theorem cylMap_injective : Function.Injective cylMap := by
  rintro ⟨a, t⟩ ⟨a', t'⟩ h
  have hk : liftKey (a : ℝ) t.key = liftKey (a' : ℝ) t'.key := by
    have := congrArg BLaw.key h
    rwa [key_cylMap, key_cylMap] at this
  have ha : (a : ℝ) = a' := by
    have := congrArg parK hk
    rwa [parK_liftKey (par_nonneg a) (sum_key t), parK_liftKey (par_nonneg a') (sum_key t')]
      at this
  have haa : a = a' := Subtype.ext ha
  subst haa
  rw [BLaw.eq_of_key_eq (liftKey_injective (par_nonneg a) (par_lt_one a) hk)]

theorem topMap_injective : Function.Injective topMap := by
  intro t t' h
  have hk := congrArg BLaw.key h
  rw [key_topMap, key_topMap] at hk
  exact BLaw.eq_of_key_eq (liftKey_injective α7_nonneg α7_lt_one hk)

/-- A point of the cylinder on `L_{a₇}(T₇)` has parameter `a₇`. -/
theorem eq_aTop_of_cylMap_eq {q : Par × T3} {t : T7} (h : cylMap q = topMap t) : q.1 = aTop := by
  have hk := congrArg BLaw.key h
  rw [key_cylMap, key_topMap] at hk
  have := congrArg parK hk
  rw [parK_liftKey (par_nonneg q.1) (sum_key q.2), parK_liftKey α7_nonneg (sum_key t)] at this
  exact Subtype.ext this

/-- The top of the cylinder lies in `L_{a₇}(T₇)`. -/
theorem cylMap_aTop (t : T3) :
    cylMap (aTop, t) = topMap (BLaw.mono (neg_cos_uP_le (q := 3) (r := 7) (by norm_num)
      (by norm_num)) t) := by
  apply BLaw.eq_of_key_eq
  rw [key_cylMap, key_topMap, BLaw.key_mono]
  rfl

/-! ### The deformation of `K_B` into `L_{a₇}(T₇)` -/

/-- The cylinder as a homeomorphism onto its image. -/
def cylE : (Par × T3) ≃ₜ range cylMap :=
  (cylMap.continuous.isClosedEmbedding cylMap_injective).isEmbedding.toHomeomorph

/-- `L_{a₇}` as a homeomorphism onto its image. -/
def topE : T7 ≃ₜ range topMap :=
  (topMap.continuous.isClosedEmbedding topMap_injective).isEmbedding.toHomeomorph

theorem cylMap_cylE_symm (x : range cylMap) : cylMap (cylE.symm x) = x := by
  have := congrArg Subtype.val (cylE.apply_symm_apply x)
  exact this

theorem cylE_symm_cylMap (q : Par × T3) : cylE.symm ⟨cylMap q, mem_range_self q⟩ = q :=
  cylMap_injective (cylMap_cylE_symm _)

/-- Pushing the lift parameter towards `a₇`: `a ↦ a + s (a₇ - a)`. -/
def flowP (p : I × Par) : Par :=
  ⟨p.2 + p.1 * (α7 - p.2), by nlinarith [p.1.2.1, p.2.2.1, p.2.2.2],
    by nlinarith [p.1.2.2, p.2.2.2]⟩

theorem continuous_flowP : Continuous flowP :=
  Continuous.subtype_mk (by fun_prop) _

theorem flowP_zero (a : Par) : flowP (0, a) = a := Subtype.ext (by simp [flowP])

theorem flowP_one (a : Par) : flowP (1, a) = aTop := Subtype.ext (by simp [flowP, aTop])

theorem flowP_aTop (s : I) : flowP (s, aTop) = aTop := Subtype.ext (by simp [flowP, aTop])

open Classical in
/-- The deformation of `K_B`, on the ambient space. -/
def defo (p : I × B7) : B7 :=
  if h : p.2 ∈ range cylMap then
    cylMap (flowP (p.1, (cylE.symm ⟨p.2, h⟩).1), (cylE.symm ⟨p.2, h⟩).2)
  else p.2

theorem defo_cyl (s : I) (q : Par × T3) : defo (s, cylMap q) = cylMap (flowP (s, q.1), q.2) := by
  rw [defo, dite_eq_left (mem_range_self q), cylE_symm_cylMap]

theorem defo_top (s : I) (t : T7) : defo (s, topMap t) = topMap t := by
  by_cases h : topMap t ∈ range cylMap
  · obtain ⟨q, hq⟩ := h
    have ha := eq_aTop_of_cylMap_eq hq
    rw [← hq, defo_cyl, ha, flowP_aTop]
    obtain ⟨a, t'⟩ := q
    simp only at ha
    rw [← ha]
  · rw [defo, dite_eq_right h]

theorem defo_mem (p : I × KB) : defo (p.1, p.2) ∈ KB := by
  obtain ⟨s, x, hx⟩ := p
  rcases hx with ⟨q, rfl⟩ | ⟨t, rfl⟩
  · rw [defo_cyl]; exact Or.inl (mem_range_self _)
  · rw [defo_top]; exact Or.inr (mem_range_self _)

theorem isClosed_range_cylMap : IsClosed (range cylMap) :=
  (isCompact_range cylMap.continuous).isClosed

theorem isClosed_range_topMap : IsClosed (range topMap) :=
  (isCompact_range topMap.continuous).isClosed

theorem continuous_defo_KB : Continuous fun p : I × KB => defo (p.1, p.2) := by
  rw [← continuousOn_univ]
  have hcov : (univ : Set (I × KB)) = {p | (p.2 : B7) ∈ range cylMap} ∪
      {p | (p.2 : B7) ∈ range topMap} := by
    ext ⟨s, x, hx⟩
    simp only [mem_univ, mem_union, true_iff]
    exact hx
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_range_cylMap.preimage (continuous_subtype_val.comp continuous_snd))
    (isClosed_range_topMap.preimage (continuous_subtype_val.comp continuous_snd))
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : {p : I × KB | (p.2 : B7) ∈ range cylMap} =>
        cylE.symm ⟨p.1.2, p.2⟩ :=
      cylE.symm.continuous.comp ((continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    refine (cylMap.continuous.comp ((continuous_flowP.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_fst.comp hc))).prodMk
        (continuous_snd.comp hc))).congr fun p => ?_
    simp only [Function.comp_apply, Set.domRestrict_apply]
    have hp : ((p : I × KB).2 : B7) ∈ range cylMap := p.2
    rw [defo]
    dsimp only
    rw [dite_eq_left hp]
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).congr
      fun p => ?_
    obtain ⟨t, ht⟩ := p.2
    have h : ((p.1.2 : KB) : B7) = topMap t := ht.symm
    simp only [Function.comp_apply, Set.domRestrict_apply]
    rw [h, defo_top]

/-- The final stage of the deformation, with values in `L_{a₇}(T₇)`. -/
theorem defo_one_mem (x : KB) : defo (1, x) ∈ range topMap := by
  obtain ⟨x, hx⟩ := x
  rcases hx with ⟨q, rfl⟩ | ⟨t, rfl⟩
  · rw [defo_cyl, flowP_one, cylMap_aTop]; exact mem_range_self _
  · rw [defo_top]; exact mem_range_self _

/-- The retraction `K_B → L_{a₇}(T₇)`. -/
def retr : C(KB, range topMap) :=
  ⟨fun x => ⟨defo (1, x), defo_one_mem x⟩,
    (continuous_defo_KB.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- The inclusion `L_{a₇}(T₇) ⊆ K_B`. -/
def topIn : C(range topMap, KB) :=
  ⟨fun x => ⟨x.1, Or.inr x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- **`K_B` deforms into `L_{a₇}(T₇)`.** -/
theorem homotopy_KB : (ContinuousMap.id KB).Homotopic (topIn.comp retr) :=
  ⟨{ toFun := fun p => ⟨defo (p.1, p.2), defo_mem p⟩
     continuous_toFun := continuous_defo_KB.subtype_mk _
     map_zero_left := fun x => by
       obtain ⟨x, hx⟩ := x
       apply Subtype.ext
       rcases hx with ⟨q, rfl⟩ | ⟨t, rfl⟩
       · change defo (0, cylMap q) = cylMap q
         rw [defo_cyl, flowP_zero]
       · change defo (0, topMap t) = topMap t
         rw [defo_top]
     map_one_left := fun x => rfl }⟩

/-- **`H₁(K_B) = H₃(K_B) = 0`** (and more generally `Hₖ(K_B) = 0` for `k ∉ {0, 5}`): `K_B`
deforms into `L_{a₇}(T₇) ≅ T₇`, which has the homology of `S⁵`. -/
theorem isZero_KB {k : ℕ} (hk0 : k ≠ 0) (hk5 : k ≠ 5) : IsZero (HS (TopCat.of KB) k) := by
  have hT := (hasSphereHomology_circ 7 (by decide) (by norm_num) 7 le_rfl).isZero k hk0 hk5
  have hA : IsZero (HS (TopCat.of (range topMap)) k) := hT.of_iso (hsIso topE k).symm
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y => ?_⟩
  have hid : ∀ z : HS (TopCat.of KB) k, z = (hs (TopCat.ofHom topIn) k).hom
      ((hs (TopCat.ofHom retr) k).hom z) := by
    intro z
    rw [hs_apply_comp, ← hs_eq_of_homotopic homotopy_KB]
    have : hs (TopCat.ofHom (ContinuousMap.id KB)) k = 𝟙 _ := by
      change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of KB))) Rz k = _
      rw [CategoryTheory.Functor.map_id]
      exact SSet.homologyMap_id _ _ _
    rw [this]
    rfl
  rw [hid x, hid y, Subsingleton.elim (h := ModuleCat.subsingleton_of_isZero hA)
    ((hs (TopCat.ofHom retr) k).hom x) ((hs (TopCat.ofHom retr) k).hom y)]

/-! ### The action of `K` -/

/-- **The action of `K` on `B₇`** by rotation, `(x, k) ↦ k x`. -/
def actB : C(B7 × K, B7) :=
  rotBMap.comp ⟨fun p => (soCast (p.2 : SO3), p.1),
    (continuous_soCast.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst⟩

theorem actB_apply (x : B7) (k : K) : actB (x, k) = rotB (kS k) x := rfl

/-- **`K_B` is invariant under `K`.** -/
theorem mapsTo_actB_KB : MapsTo actB (Prod.fst ⁻¹' KB) KB := by
  rintro ⟨x, k⟩ hx
  simp only [mem_preimage] at hx
  rw [actB_apply]
  rcases hx with ⟨q, rfl⟩ | ⟨t, rfl⟩
  · refine Or.inl ⟨(q.1, k • q.2), ?_⟩
    exact liftB_kSmul liftData_cyl q.1 k q.2
  · refine Or.inr ⟨k • t, ?_⟩
    exact liftB_kSmul liftData_top aTop' k t

/-! ### The regular-tetrahedron map -/

/-- Keys of rotated uniform regular-tetrahedron laws. -/
theorem key_simplexIncl_rotateLaw (r : SO3) (μ : SimplexSpace 2) :
    (simplexIncl (n := 2) (N := 8) (by norm_num) one_third_le_α7 (rotateLaw (toRot r) μ)).key =
      (simplexIncl (n := 2) (N := 8) (by norm_num) one_third_le_α7 μ).key.map
        fun q => (rot 3 (soCast r) q.1, q.2) := by
  obtain ⟨b, rfl⟩ := LabelledSimplex.law_surjective (card_fin_vert 2) μ
  rw [← law_rotLS, ← key_simplexInclPF, ← key_simplexInclPF, law_rotLS,
    key_simplexInclPF_rotateLaw]

theorem qLaw_smul (g : SO3) (q : Q3) : qLaw (g • q) = rotateLaw (toRot g) (qLaw q) := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    change qLaw (QuotientGroup.mk (toRot (g * h))) = _
    rw [qLaw_mk, show toRot (g * h) = toRot g * toRot h from rfl, rotateLaw_mul]
    rfl

theorem key_tetraSeven_smul (g : SO3) (q : Q3) :
    (tetraSeven (g • q)).key = (tetraSeven q).key.map fun b => (rot 3 (soCast g) b.1, b.2) := by
  change (simplexIncl _ _ (qLaw (g • q))).key = (simplexIncl _ _ (qLaw q)).key.map _
  rw [qLaw_smul, key_simplexIncl_rotateLaw]

/-- **The regular-tetrahedron map `j : Q₃ → B₇` is `K`-equivariant.** -/
theorem tetraSeven_actQ (q : Q3) (k : K) : tetraSeven (actQ (q, k)) = actB (tetraSeven q, k) := by
  apply BLaw.eq_of_key_eq
  rw [actQ_apply, key_tetraSeven_smul, actB_apply, key_rotB]
  rfl

/-- The regular triangle `t₀ ∈ T₃`. -/
def triT : T3 := triBase (by norm_num) half_le_u3

theorem key_triT : triT.key = triC.key := by
  rw [← key_forgetC triC, forgetC_triC, triT, triBase, triBase, triIncl_mk, triIncl_mk,
    BLaw.key_mk, BLaw.key_mk]
  exact lawKey_eq_of_lawFun_eq' fun f =>
    (sum_simplexTup (N := 7) (by norm_num) _ (fun a => a.2 * f a) fun _ => zero_mul _).trans
      (sum_simplexTup (N := 5) (by norm_num) _ (fun a => a.2 * f a) fun _ => zero_mul _).symm

/-- **`j` maps the tetrahedra with a vertex at the pole into `K_B`**: `j(k r⁻¹ A₄)` is the lift at
`a = 1/3` of a rotated regular triangle. -/
theorem mapsTo_tetraSeven_CQ : MapsTo tetraSeven CQ KB := by
  obtain ⟨κ, hκ⟩ := exists_kappa
  intro q hq
  obtain ⟨k, rfl⟩ := (mem_CQ_iff q).1 hq
  refine Or.inl ⟨(aBot, (k * κ⁻¹) • triT), ?_⟩
  apply BLaw.eq_of_key_eq
  have hq : psiC (k : SO3) = ((k * κ⁻¹ : K) : SO3) • (QuotientGroup.mk (toRot ((κ : SO3) * rv⁻¹)) :
      Q3) := by
    rw [psiC_apply]
    change _ = (QuotientGroup.mk (toRot ((k * κ⁻¹ : K) : SO3) * toRot ((κ : SO3) * rv⁻¹)) : Q3)
    congr 1
    change (k : SO3) * rv⁻¹ = ((k : SO3) * (κ : SO3)⁻¹) * ((κ : SO3) * rv⁻¹)
    group
  have h1 : (tetraSeven (QuotientGroup.mk (toRot ((κ : SO3) * rv⁻¹)))).key =
      liftKey (1 / 3) triC.key := by
    change (simplexIncl _ _ (qLaw (QuotientGroup.mk (toRot ((κ : SO3) * rv⁻¹))))).key = _
    rw [qLaw_mk, hκ, ← key_simplexInclPF, key_tetLS]
  rw [key_cylMap, hq, key_tetraSeven_smul, h1]
  change liftKey (1 / 3) ((k * κ⁻¹) • triT).key = _
  rw [key_kSmul, key_triT, liftKey_kS]
  rfl

end SphericalRips.SweepLaw

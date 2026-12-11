module

public import TopComb.Unknot.Lemma23Sigma

@[expose] public section

/-!
# Lemma 23 assembly: the blisters onto their tops as a sunny chain (step S5)

After steps S3–S4 (`Lemma23Sigma.lean`) the current polyhedron is `g (|C₀| ∪ ⋃ Z)`. Each blister
`Z B` now collapses onto its top, in an order fixed by Zeeman's Sublemma. The result is a sunny
chain to `g ((|C₀| ∪ ⋃ Z) \ ⋃ (Z B \ top B))` (`TopComb.Stage23.sunnyChain_raise_all`).

**The Sublemma** (`TopComb.Stage23.exists_above`). Suppose `x ↦ (g x).1` maps every simplex of `TL`
onto a simplex of one complex `K₀` (`FstSimplicial.lean`), and the pulled-back double points lie
in `|TL|`. If a point `y` of `|C|` lies strictly above a point `x` of the open simplex of a top
simplex `B` of `TL`, then:
* `y` lies in the open simplex of another top simplex `B'`, with the same projected simplex;
* the centroid of `B'` lies strictly above the centroid of `B`.

So, processed in order of decreasing centroid height (`TopComb.Stage23.cHeight`), everything above a
removed point of `B̊` has already been removed.

*Proof.* The carriers of `(g x).1` and `(g y).1` in `K₀` coincide, because `x` is in an open
simplex. `x ↦ (g x).1` is injective on every simplex: the vertical fibres are finite. So the
carrier of `y` has `c` vertices, and both simplices project onto the same simplex `τ` with
centroid `(g cB).1 = (g cB').1`. Along the segments from `x` to `cB` and from `y` to `cB'`, the two
image points stay on one vertical line, and their height difference is affine in the parameter.
If it changed sign, the two segments would meet in a common point of the two open simplices.

**One step** (`TopComb.Stage23.step_raise`) is `TopComb.Stage.sunnyChain_blister`, for the
direction `u'` of the blister's clause (T).
* Freeness (`hloc`) comes from (B1), (Fr1) and (Fr2): near a point of `Z B \ top B` the current
  polyhedron is `Z B`.
* Sunniness comes from (B3), (Fr1) and the Sublemma.
-/

noncomputable section

open Set Geometry Metric

namespace TopComb

namespace Stage23

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### Centroids -/

theorem finsetCentroid_eq_centroid {s : Finset E} (hne : s.Nonempty) :
    finsetCentroid s = Finset.univ.centroid ℝ ((↑) : s → E) := by
  have : Nonempty s := hne.to_subtype
  rw [Finset.centroid, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_card_ne_zero ℝ Finset.univ_nonempty.card_pos.ne')]
  rw [finsetCentroid, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_coe]

/-- The centroid of a simplex of a complex lies in its open simplex. -/
theorem finsetCentroid_mem_intrinsicInterior {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) :
    finsetCentroid s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have hne := K.nonempty_of_mem_faces hs
  have : Nonempty s := hne.to_subtype
  have h := (K.indep hs).centroid_mem_intrinsicInterior_convexHull
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h
  rw [finsetCentroid_eq_centroid hne]
  exact h

/-- An affine map commutes with weighted sums of total weight one. -/
theorem affineMap_sum_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (π : E →ᵃ[ℝ] G) {s : Finset E} {w : E → ℝ} (hw : ∑ y ∈ s, w y = 1) :
    π (∑ y ∈ s, w y • y) = ∑ y ∈ s, w y • π y := by
  have h1 : ∑ y ∈ s, w y • y = s.affineCombination ℝ id w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]; rfl
  have h2 : ∑ y ∈ s, w y • π y = s.affineCombination ℝ (π ∘ id) w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]; rfl
  rw [h1, h2, Finset.map_affineCombination _ _ _ hw]

/-- **An affine map injective on the vertices carries the centroid to the centroid.** -/
theorem affineMap_finsetCentroid {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [DecidableEq G] (π : E →ᵃ[ℝ] G) {s : Finset E} (hne : s.Nonempty) (hinj : InjOn π s) :
    π (finsetCentroid s) = finsetCentroid (s.image π) := by
  have hcard : (s.image π).card = s.card := Finset.card_image_of_injOn hinj
  have hw : ∑ _y ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast hne.card_pos.ne'
  rw [finsetCentroid, affineMap_sum_smul π hw, finsetCentroid, Finset.sum_image
    (fun x hx y hy h => hinj hx hy h), hcard]

/-- A point on the segment from a point of the open simplex to another point of it is in the open
simplex. -/
theorem lineMap_mem_intrinsicInterior {S : Set E} (hS : Convex ℝ S) {x y : E}
    (hx : x ∈ intrinsicInterior ℝ S) (hy : y ∈ intrinsicInterior ℝ S) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : AffineMap.lineMap x y t ∈ intrinsicInterior ℝ S := by
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rwa [AffineMap.lineMap_apply_one]
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rwa [AffineMap.lineMap_apply_zero]
  refine hS.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (subset_intrinsicClosure (intrinsicInterior_subset hy)) ?_
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩

/-! ### The Sublemma -/

section Sublemma

variable {TL : SimplicialComplex ℝ E} {g : E → F × ℝ} {X : Set E}

/-- **`x ↦ (g x).1` is injective on a simplex** on which `g` is affine and injective, when the
vertical fibres of `g X` are finite. -/
theorem fst_injOn {s : Finset E} {A : E →ᵃ[ℝ] F × ℝ} (hA : EqOn g A (convexHull ℝ (s : Set E)))
    (hsX : convexHull ℝ (s : Set E) ⊆ X) (hinj : InjOn g X)
    (hfin : ∀ y : F, {q ∈ g '' X | q.1 = y}.Finite) :
    InjOn (fun x => (g x).1) (convexHull ℝ (s : Set E)) := by
  intro a ha b hb hab
  by_contra hne
  have hconv := convex_convexHull ℝ (s : Set E)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ convexHull ℝ (s : Set E) :=
    fun t ht => hconv.lineMap_mem ha hb ht
  refine (Set.infinite_of_injOn_mapsTo (s := Icc (0 : ℝ) 1)
    (f := fun t => g (AffineMap.lineMap a b t)) (t := {q ∈ g '' X | q.1 = (g a).1}) ?_ ?_
    (Set.Icc_infinite (zero_lt_one' ℝ))) (hfin _)
  · intro t ht t' ht' h
    have := hinj (hsX (hseg t ht)) (hsX (hseg t' ht')) h
    exact (AffineMap.lineMap_injective ℝ hne) this
  · intro t ht
    refine ⟨mem_image_of_mem g (hsX (hseg t ht)), ?_⟩
    simp only at hab ⊢
    rw [hA (hseg t ht), AffineMap.apply_lineMap, ← hA ha, ← hA hb]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst,
      Prod.fst_sub, hab, sub_self, smul_zero, zero_add]

/-- **Zeeman's Sublemma.** Let `x ↦ (g x).1` map the simplices of `TL` onto simplices of one
complex `K₀`, and let `g` be affine on the simplices of `TL` and injective with finite vertical
fibres on `X ⊇ |TL|`. If `y ∈ |TL|` lies strictly above a point `x` of the open simplex of a
simplex `B` with `c` vertices (the maximum), then `y` lies in the open simplex of another simplex
`B'` with `c` vertices, whose centroid lies strictly above the centroid of `B`. -/
theorem exists_above [DecidableEq E] [DecidableEq F] {K₀ : SimplicialComplex ℝ F} {c : ℕ}
    (hTLaff : ∀ s ∈ TL.faces, ∃ A : E →ᵃ[ℝ] F × ℝ, EqOn g A (convexHull ℝ (s : Set E)))
    (hsimp : ∀ s ∈ TL.faces, s.image (fun x => (g x).1) ∈ K₀.faces)
    (hcard : ∀ s ∈ TL.faces, s.card ≤ c) (hTLX : TL.space ⊆ X) (hinj : InjOn g X)
    (hfin : ∀ y : F, {q ∈ g '' X | q.1 = y}.Finite) {B : Finset E} (hB : B ∈ TL.faces)
    (hBc : B.card = c) {x y : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (B : Set E)))
    (hy : y ∈ TL.space) (hxy1 : (g y).1 = (g x).1) (hxy2 : (g x).2 < (g y).2) :
    ∃ B' ∈ TL.faces, B'.card = c ∧ B' ≠ B ∧
      y ∈ intrinsicInterior ℝ (convexHull ℝ (B' : Set E)) ∧
      (g (finsetCentroid B)).2 < (g (finsetCentroid B')).2 := by
  obtain ⟨σ, ⟨hσ, hyσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hy
  obtain ⟨A, hA⟩ := hTLaff B hB
  obtain ⟨A', hA'⟩ := hTLaff σ hσ
  set π : E →ᵃ[ℝ] F := (AffineMap.fst : F × ℝ →ᵃ[ℝ] F).comp A
  set π' : E →ᵃ[ℝ] F := (AffineMap.fst : F × ℝ →ᵃ[ℝ] F).comp A'
  have hBX : convexHull ℝ (B : Set E) ⊆ X :=
    (SimplicialComplex.convexHull_subset_space hB).trans hTLX
  have hσX : convexHull ℝ (σ : Set E) ⊆ X :=
    (SimplicialComplex.convexHull_subset_space hσ).trans hTLX
  have hπ : EqOn (fun z => (g z).1) π (convexHull ℝ (B : Set E)) := fun z hz => by
    simp [π, hA hz]
  have hπ' : EqOn (fun z => (g z).1) π' (convexHull ℝ (σ : Set E)) := fun z hz => by
    simp [π', hA' hz]
  have hBim : B.image (fun z => (g z).1) = B.image π :=
    Finset.image_congr fun z hz => hπ (subset_convexHull ℝ _ hz)
  have hσim : σ.image (fun z => (g z).1) = σ.image π' :=
    Finset.image_congr fun z hz => hπ' (subset_convexHull ℝ _ hz)
  have hBK : B.image π ∈ K₀.faces := hBim ▸ hsimp B hB
  have hσK : σ.image π' ∈ K₀.faces := hσim ▸ hsimp σ hσ
  have hinjB := fst_injOn hA hBX hinj hfin
  have hinjσ := fst_injOn hA' hσX hinj hfin
  have hxB : x ∈ convexHull ℝ (B : Set E) := intrinsicInterior_subset hx
  have hyσ' : y ∈ convexHull ℝ (σ : Set E) := intrinsicInterior_subset hyσ
  -- the carriers of the projections coincide
  have hp : π x ∈ intrinsicInterior ℝ (convexHull ℝ ((B.image π : Finset F) : Set F)) :=
    Cyl.image_mem_intrinsicInterior π hBK hx
  have hq : π x ∈ convexHull ℝ ((σ.image π' : Finset F) : Set F) := by
    rw [← hπ hxB]
    simp only
    have e : (g y).1 = π' y := hπ' hyσ'
    rw [← hxy1, e, Finset.coe_image, ← π'.image_convexHull]
    exact mem_image_of_mem _ hyσ'
  have hsub := Stage.subset_of_mem_intrinsicInterior hBK hσK hp hq
  have hBcard : (B.image π).card = c := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinjB (subset_convexHull ℝ _ ha)
      (subset_convexHull ℝ _ hb) (by rw [hπ (subset_convexHull ℝ _ ha),
        hπ (subset_convexHull ℝ _ hb)]; exact h)), hBc]
  have h1 := Finset.card_le_card hsub
  have h2 : (σ.image π').card ≤ σ.card := Finset.card_image_le
  have h3 := hcard σ hσ
  have hσc : σ.card = c := by omega
  have himeq : B.image π = σ.image π' := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hinjσv : InjOn π' σ := by
    intro a ha b hb h
    exact hinjσ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (by rw [hπ' (subset_convexHull ℝ _ ha), hπ' (subset_convexHull ℝ _ hb)]; exact h)
  have hinjBv : InjOn π B := by
    intro a ha b hb h
    exact hinjB (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (by rw [hπ (subset_convexHull ℝ _ ha), hπ (subset_convexHull ℝ _ hb)]; exact h)
  -- `σ ≠ B`
  have hne : σ ≠ B := by
    rintro rfl
    have : y = x := hinjB hyσ' hxB hxy1
    subst this
    exact lt_irrefl _ hxy2
  -- the centroids lie over the same point
  set cB := finsetCentroid B
  set cσ := finsetCentroid σ
  have hcB := finsetCentroid_mem_intrinsicInterior hB
  have hcσ := finsetCentroid_mem_intrinsicInterior hσ
  have hcB' : cB ∈ convexHull ℝ (B : Set E) := intrinsicInterior_subset hcB
  have hcσ' : cσ ∈ convexHull ℝ (σ : Set E) := intrinsicInterior_subset hcσ
  have hc1 : (g cσ).1 = (g cB).1 := by
    have e1 : (g cB).1 = π cB := hπ hcB'
    have e2 : (g cσ).1 = π' cσ := hπ' hcσ'
    rw [e1, e2, affineMap_finsetCentroid π (TL.nonempty_of_mem_faces hB) hinjBv,
      affineMap_finsetCentroid π'
      (TL.nonempty_of_mem_faces hσ) hinjσv, himeq]
  refine ⟨σ, hσ, hσc, hne, hyσ, ?_⟩
  by_contra hle
  push Not at hle
  -- the height difference along the two segments vanishes somewhere
  set H0 := (g y).2 - (g x).2
  set H1 := (g cσ).2 - (g cB).2
  have hH0 : 0 < H0 := by simp only [H0]; linarith
  have hH1 : H1 ≤ 0 := by simp only [H1]; linarith
  set t := H0 / (H0 - H1)
  have ht0 : 0 ≤ t := div_nonneg hH0.le (by linarith)
  have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hxt := lineMap_mem_intrinsicInterior (convex_convexHull ℝ _) hx hcB ht0 ht1
  have hyt := lineMap_mem_intrinsicInterior (convex_convexHull ℝ _) hyσ hcσ ht0 ht1
  have hgx : g (AffineMap.lineMap x cB t) = AffineMap.lineMap (g x) (g cB) t := by
    rw [hA (intrinsicInterior_subset hxt), AffineMap.apply_lineMap, hA hxB, hA hcB']
  have hgy : g (AffineMap.lineMap y cσ t) = AffineMap.lineMap (g y) (g cσ) t := by
    rw [hA' (intrinsicInterior_subset hyt), AffineMap.apply_lineMap, hA' hyσ', hA' hcσ']
  have heq : g (AffineMap.lineMap x cB t) = g (AffineMap.lineMap y cσ t) := by
    rw [hgx, hgy]
    have hden : H0 - H1 ≠ 0 := by linarith
    ext
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, hxy1, hc1]
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, smul_eq_mul]
      have : t * (H0 - H1) = H0 := div_mul_cancel₀ _ hden
      simp only [H0, H1] at this
      linarith
  have := hinj (hBX (intrinsicInterior_subset hxt)) (hσX (intrinsicInterior_subset hyt)) heq
  rw [this] at hxt
  exact hne (SimplicialComplex.eq_of_mem_intrinsicInterior hσ hB hyt hxt)

end Sublemma

/-! ### The blister steps -/

section Raise

variable [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq F] {C TL : SimplicialComplex ℝ E}
  {v : E} {c : ℕ} {DB : Finset E → Finset E} {Z bot top : Finset E → Set E}
  {e : Finset E → E → E} {Qb : Set F}

omit [FiniteDimensional ℝ E] [DecidableEq F] in
theorem isClosed_coneSkelSpace (hCf : C.faces.Finite) : IsClosed (coneSkelSpace C v c) := by
  have : coneSkelSpace C v c = ⋃ f ∈ {f | f ∈ C.faces ∧ (f.erase v).card ≤ c},
      convexHull ℝ (f : Set E) := by
    ext x; simp only [coneSkelSpace, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc]
  rw [this]
  exact Set.Finite.isClosed_biUnion (hCf.subset fun _ h => h.1)
    fun f _ => (f.finite_toSet).isClosed_convexHull ℝ

/-- The set after steps S3–S4. -/
def Y₁ (C TL : SimplicialComplex ℝ E) (v : E) (c : ℕ) (Z : Finset E → Set E) : Set E :=
  coneSkelSpace C v c ∪ ⋃ B ∈ {B | B ∈ TL.faces ∧ B.card = c}, Z B

/-- The set after the blisters in `done` have been collapsed onto their tops. -/
def Yr (C TL : SimplicialComplex ℝ E) (v : E) (c : ℕ) (Z top : Finset E → Set E)
    (done : Set (Finset E)) : Set E :=
  Y₁ C TL v c Z \ ⋃ B ∈ done, (Z B \ top B)

/-- The height of the centroid of `B`: blisters are processed in decreasing order. -/
def cHeight (g : E → F × ℝ) (B : Finset E) : ℝ := (g (finsetCentroid B)).2

omit [FiniteDimensional ℝ E] [DecidableEq F] in
theorem blister_subset_space (hZ : IsBlisterFamily C v c TL DB Z bot top e) {B : Finset E}
    (hB : B ∈ TL.faces) (hc : B.card = c) : Z B ⊆ C.space := by
  have hsimp := hZ.simplex B hB hc
  have hBtop : IsTop C v c (DB B) := ⟨hsimp.1, hsimp.2.1, hsimp.2.2.1⟩
  exact hsimp.2.2.2.trans hBtop.simplex_subset

omit [FiniteDimensional ℝ E] [DecidableEq F] in
theorem Y₁_subset (hZ : IsBlisterFamily C v c TL DB Z bot top e) :
    Y₁ C TL v c Z ⊆ C.space := by
  rintro x (hx | hx)
  · exact coneSkelSpace_subset hx
  · obtain ⟨B, ⟨hB, hc⟩, hxB⟩ := mem_iUnion₂.1 hx
    exact blister_subset_space hZ hB hc hxB

omit [FiniteDimensional ℝ E] [DecidableEq F] in
/-- Distinct blisters meet only in kept points. -/
theorem blister_inter_subset_top (hZ : IsBlisterFamily C v c TL DB Z bot top e) {B B' : Finset E}
    (hB : B ∈ TL.faces) (hc : B.card = c) (hB' : B' ∈ TL.faces) (hc' : B'.card = c)
    (hne : B' ≠ B) : Z B ∩ Z B' ⊆ top B := fun x hx =>
  hZ.bdry_sub B hB hc (inter_subset_bdry hB hB' (by rw [hc, hc']) hne (hZ.inter B hB hc B' hB' hc' hne hx))

omit [FiniteDimensional ℝ E] [DecidableEq F] in
/-- The open simplex of `B` is removed with its blister. -/
theorem intrinsicInterior_subset_removed (hZ : IsBlisterFamily C v c TL DB Z bot top e)
    {B : Finset E} (hB : B ∈ TL.faces) (hc : B.card = c) :
    intrinsicInterior ℝ (convexHull ℝ (B : Set E)) ⊆ Z B \ top B := by
  intro x hx
  have hxB := intrinsicInterior_subset hx
  refine ⟨hZ.bot_sub B hB hc (hZ.conv_sub_bot B hB hc hxB), fun hxt => ?_⟩
  exact not_mem_bdry_of_mem_intrinsicInterior hB hx (hZ.top_inter B hB hc ⟨hxt, hxB⟩)

/-- **One blister onto its top**, transported through `g`:
`TopComb.Stage.sunnyChain_blister`. -/
theorem step_raise (hZ : IsBlisterFamily C v c TL DB Z bot top e) (hCf : C.faces.Finite)
    (hTL : TL.faces.Finite) {P : Finset E → Finset E}
    (hP : ∀ B ∈ TL.faces, B.card = c → Z B = convexHull ℝ (P B : Set E)) {g : E → F × ℝ}
    (hfin : ∀ y : F, {q ∈ g '' C.space | q.1 = y}.Finite) (hproj : ∀ q ∈ g '' C.space, q.1 ∈ Qb)
    (hinj : InjOn g C.space) (hTLC : TL.space ⊆ C.space) {K₀ : SimplicialComplex ℝ F}
    (hTLaff : ∀ s ∈ TL.faces, ∃ A : E →ᵃ[ℝ] F × ℝ, EqOn g A (convexHull ℝ (s : Set E)))
    (hsimp : ∀ s ∈ TL.faces, s.image (fun x => (g x).1) ∈ K₀.faces)
    (hcard : ∀ s ∈ TL.faces, s.card ≤ c)
    (hLTL : ∀ x ∈ C.space, g x ∈ closure (doublePts (g '' C.space)) → x ∈ TL.space)
    {done : Set (Finset E)} {B : Finset E} (hB : B ∈ TL.faces) (hc : B.card = c)
    (hdone : ∀ B' ∈ done, B' ∈ TL.faces ∧ B'.card = c) (hBd : B ∉ done)
    (hhigh : ∀ B' ∈ TL.faces, B'.card = c → cHeight g B < cHeight g B' → B' ∈ done)
    {Q : SimplicialComplex ℝ E} (hQ : Q.faces.Finite) (hg : IsPLEmbedding Q g)
    (hQsp : Q.space = Yr C TL v c Z top done) :
    SunnyChain Qb (g '' Yr C TL v c Z top done) (g '' Yr C TL v c Z top (insert B done)) ∧
      ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧
        Q'.space = Yr C TL v c Z top (insert B done) := by
  obtain ⟨u, -, hu, hut⟩ := hZ.topSet B hB hc
  have hYC : Yr C TL v c Z top done ⊆ C.space := fun x hx => Y₁_subset hZ hx.1
  have hQC : Q.space ⊆ C.space := hQsp ▸ hYC
  have hfinQ : ∀ y : F, {q ∈ g '' Q.space | q.1 = y}.Finite := fun y =>
    (hfin y).subset fun q ⟨hq, hqy⟩ => ⟨image_mono hQC hq, hqy⟩
  have hprojQ : ∀ q ∈ g '' Q.space, q.1 ∈ Qb := fun q hq => hproj q (image_mono hQC hq)
  have hZconv : Convex ℝ (Z B) := by rw [hP B hB hc]; exact convex_convexHull ℝ _
  -- the blister is still there
  have hZQ : Z B ⊆ Q.space := by
    rw [hQsp]
    refine fun x hx => ⟨Or.inr (mem_iUnion₂.2 ⟨B, ⟨hB, hc⟩, hx⟩), fun h => ?_⟩
    obtain ⟨B', hB', hxB'⟩ := mem_iUnion₂.1 h
    have hne : B' ≠ B := fun h' => hBd (h' ▸ hB')
    obtain ⟨hB'1, hB'2⟩ := hdone B' hB'
    exact hxB'.2 (blister_inter_subset_top hZ hB'1 hB'2 hB hc hne.symm ⟨hxB'.1, hx⟩)
  have hfinite : Finite ↥(pieces (P B)) := (pieces_finite (P B)).to_subtype
  obtain ⟨Q₁, hQ₁f, hg₁, hQ₁sp, had⟩ := exists_adapted hQ hg (pieces_finite (P B))
    (fun t ht => ht.2)
  rw [← hQ₁sp] at hZQ hQsp hfinQ hprojQ
  have key := Stage.sunnyChain_blister (κ := ↥(pieces (P B))) (Qb := Qb) hQ₁f hg₁ hfinQ hprojQ
    hZconv hZQ (Δ := fun k => convexHull ℝ ((k : Finset E) : Set E))
    (fun k => by rw [hP B hB hc]; exact convexHull_pieces_subset k.2)
    (fun x hx => by
      rw [hP B hB hc, convexHull_eq_iUnion_pieces] at hx
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩)
    (fun q hq k hne => had q hq k.1 k.2 hne) hu (by rw [hut]; exact hZ.closed_top B hB hc)
    (by
      rw [hut]
      rintro x ⟨hxZ, hxt⟩
      -- the other blisters miss `x`
      set O := ⋃ B' ∈ {B' | B' ∈ TL.faces ∧ B'.card = c ∧ B' ≠ B}, Z B'
      have hOc : IsClosed O := Set.Finite.isClosed_biUnion (hTL.subset fun _ h => h.1)
        fun B' hB' => hZ.isClosed hB'.1 hB'.2.1
      have hxO : x ∉ O := by
        intro h
        obtain ⟨B', ⟨hB'1, hB'2, hne⟩, hxB'⟩ := mem_iUnion₂.1 h
        exact hxt (blister_inter_subset_top hZ hB hc hB'1 hB'2 hne ⟨hxZ, hxB'⟩)
      obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hOc.isOpen_compl x hxO
      -- near `x`, `|C₀|` lies in the bottom
      obtain ⟨ε₂, hε₂, hb₂⟩ : ∃ ε > (0 : ℝ), ball x ε ∩ coneSkelSpace C v c ⊆ Z B := by
        by_cases hx0 : x ∈ coneSkelSpace C v c
        · have hxbot : x ∈ bot B := by rw [← hZ.bot_eq B hB hc]; exact ⟨hxZ, hx0⟩
          obtain ⟨ε, hε, hb⟩ := hZ.fr B hB hc x ⟨hxbot, hxt⟩
          exact ⟨ε, hε, hb.trans (hZ.bot_sub B hB hc)⟩
        · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isClosed_coneSkelSpace hCf).isOpen_compl x hx0
          exact ⟨ε, hε, fun y hy => absurd hy.2 (hb hy.1)⟩
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y ⟨hyb, hyQ⟩ => ?_⟩
      rw [hQsp] at hyQ
      rcases hyQ.1 with hy0 | hyZ
      · exact hb₂ ⟨ball_subset_ball (min_le_right _ _) hyb, hy0⟩
      · obtain ⟨B', ⟨hB'1, hB'2⟩, hyB'⟩ := mem_iUnion₂.1 hyZ
        by_cases hBB' : B' = B
        · rw [← hBB']; exact hyB'
        · exact absurd (mem_iUnion₂.2 ⟨B', ⟨hB'1, hB'2, hBB'⟩, hyB'⟩)
            (hb₁ (ball_subset_ball (min_le_left _ _) hyb)))
    (by
      rw [hut]
      rintro q ⟨x, hxQ, rfl⟩ hq p ⟨y, hyQ, rfl⟩ hpq
      have hxR : x ∈ Z B \ top B := by
        by_contra h
        exact hq (mem_image_of_mem g ⟨hxQ, h⟩)
      by_contra hlt
      push Not at hlt
      have hxC := hQC (hQ₁sp ▸ hxQ)
      have hyC := hQC (hQ₁sp ▸ hyQ)
      obtain ⟨hdx, hdy⟩ := mem_doublePts_of_lt (mem_image_of_mem g hyC) (mem_image_of_mem g hxC)
        hpq hlt
      have hxTL := hLTL x hxC (subset_closure hdx)
      have hyTL := hLTL y hyC (subset_closure hdy)
      have hxB : x ∈ convexHull ℝ (B : Set E) := by
        rw [← hZ.inter_TL B hB hc]; exact ⟨hxR.1, hxTL⟩
      have hxri : x ∈ intrinsicInterior ℝ (convexHull ℝ (B : Set E)) :=
        mem_intrinsicInterior_of_not_mem_bdry hB hxB fun h => hxR.2 (hZ.bdry_sub B hB hc h)
      obtain ⟨B', hB', hB'c, -, hyri, hlt'⟩ := exists_above hTLaff hsimp hcard hTLC hinj hfin hB hc
        hxri hyTL hpq hlt
      have hB'd := hhigh B' hB' hB'c hlt'
      rw [hQsp] at hyQ
      exact hyQ.2 (mem_iUnion₂.2 ⟨B', hB'd, intrinsicInterior_subset_removed hZ hB' hB'c hyri⟩))
  rw [hut] at key
  have heq : Q₁.space \ (Z B \ top B) = Yr C TL v c Z top (insert B done) := by
    rw [hQsp, Yr, Yr, Set.biUnion_insert, sdiff_sdiff, union_comm]
  rw [heq, hQsp] at key
  exact key

/-- **Step S5 for all blisters**, in order of decreasing centroid height:
`g (|C₀| ∪ ⋃ Z) ↘ g ((|C₀| ∪ ⋃ Z) \ ⋃ (Z B \ top B))` sunnily. -/
theorem sunnyChain_raise_all (hZ : IsBlisterFamily C v c TL DB Z bot top e)
    (hCf : C.faces.Finite) (hTL : TL.faces.Finite) {P : Finset E → Finset E}
    (hP : ∀ B ∈ TL.faces, B.card = c → Z B = convexHull ℝ (P B : Set E)) {g : E → F × ℝ}
    (hfin : ∀ y : F, {q ∈ g '' C.space | q.1 = y}.Finite) (hproj : ∀ q ∈ g '' C.space, q.1 ∈ Qb)
    (hinj : InjOn g C.space) (hTLC : TL.space ⊆ C.space) {K₀ : SimplicialComplex ℝ F}
    (hTLaff : ∀ s ∈ TL.faces, ∃ A : E →ᵃ[ℝ] F × ℝ, EqOn g A (convexHull ℝ (s : Set E)))
    (hsimp : ∀ s ∈ TL.faces, s.image (fun x => (g x).1) ∈ K₀.faces)
    (hcard : ∀ s ∈ TL.faces, s.card ≤ c)
    (hLTL : ∀ x ∈ C.space, g x ∈ closure (doublePts (g '' C.space)) → x ∈ TL.space)
    {Q : SimplicialComplex ℝ E} (hQ : Q.faces.Finite) (hg : IsPLEmbedding Q g)
    (hQsp : Q.space = Y₁ C TL v c Z) :
    SunnyChain Qb (g '' Y₁ C TL v c Z)
        (g '' Yr C TL v c Z top {B | B ∈ TL.faces ∧ B.card = c}) ∧
      ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧
        Q'.space = Yr C TL v c Z top {B | B ∈ TL.faces ∧ B.card = c} := by
  set tops : Finset (Finset E) :=
    (hTL.subset (t := {B | B ∈ TL.faces ∧ B.card = c}) fun _ h => h.1).toFinset
  have htops : ∀ B, B ∈ tops ↔ B ∈ TL.faces ∧ B.card = c := fun B => Set.Finite.mem_toFinset _
  have key : ∀ n (R : Finset (Finset E)), R.card = n → R ⊆ tops →
      ∀ Q : SimplicialComplex ℝ E, Q.faces.Finite → IsPLEmbedding Q g →
        Q.space = Yr C TL v c Z top ((tops : Set (Finset E)) \ R) →
        SunnyChain Qb (g '' Yr C TL v c Z top ((tops : Set (Finset E)) \ R))
            (g '' Yr C TL v c Z top tops) ∧
          ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧
            Q'.space = Yr C TL v c Z top tops := by
    intro n
    induction n with
    | zero =>
      intro R hR _ Q hQ hg hQsp
      rw [Finset.card_eq_zero.1 hR, Finset.coe_empty, sdiff_empty] at hQsp ⊢
      exact ⟨Relation.ReflTransGen.refl, Q, hQ, hg, hQsp⟩
    | succ n ih =>
      intro R hR hRt Q hQ hg hQsp
      have hRne : R.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨B, hBR, hBmax⟩ := Finset.exists_max_image R (cHeight g) hRne
      obtain ⟨hB, hc⟩ := (htops B).1 (hRt hBR)
      have hstep := step_raise (Qb := Qb) (done := (tops : Set (Finset E)) \ R) hZ hCf hTL hP hfin
        hproj hinj hTLC hTLaff hsimp hcard hLTL hB hc
        (fun B' hB' => (htops B').1 hB'.1) (fun h => h.2 hBR)
        (fun B' hB' hc' hlt => ⟨(htops B').2 ⟨hB', hc'⟩, fun hB'R =>
          absurd (hBmax B' hB'R) (not_le.2 hlt)⟩) hQ hg hQsp
      have heq : insert B ((tops : Set (Finset E)) \ R) = (tops : Set (Finset E)) \ (R.erase B) := by
        ext B'
        simp only [mem_insert_iff, mem_sdiff, Finset.mem_coe, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hRt hBR, fun h => h.1 rfl⟩
          · exact ⟨h1, fun h => h2 h.2⟩
        · rintro ⟨h1, h2⟩
          by_cases hB' : B' = B
          · exact Or.inl hB'
          · exact Or.inr ⟨h1, fun h => h2 ⟨hB', h⟩⟩
      rw [heq] at hstep
      obtain ⟨hch, Q', hQ'f, hgQ', hQ'sp⟩ := hstep
      obtain ⟨hch', hrest⟩ := ih (R.erase B) (by rw [Finset.card_erase_of_mem hBR, hR]; rfl)
        ((Finset.erase_subset B R).trans hRt) Q' hQ'f hgQ' hQ'sp
      exact ⟨hch.trans hch', hrest⟩
  have hY : Yr C TL v c Z top ((tops : Set (Finset E)) \ tops) = Y₁ C TL v c Z := by
    simp [Yr]
  have htopsSet : ((tops : Set (Finset E))) = {B | B ∈ TL.faces ∧ B.card = c} := by
    ext B; exact htops B
  obtain ⟨hch, hrest⟩ := key _ tops rfl subset_rfl Q hQ hg (by rw [hY]; exact hQsp)
  rw [hY, htopsSet] at hch
  rw [htopsSet] at hrest
  exact ⟨hch, hrest⟩

end Raise

end Stage23

end TopComb

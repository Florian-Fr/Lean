module

public import TopComb.MW.Global.Ball.ConeFn
public import TopComb.MW.Global.Ball.Generic
public import TopComb.MW.Global.Ball.Pieces
public import TopComb.MW.Global.Ball.Compare
public import TopComb.MW.Global.Ball.StarDisk
public import TopComb.MW.Global.Ball.Annulus
public import TopComb.MW.Global.Ball.Radial
public import TopComb.PLApprox.Map
public import TopComb.RegNbhd.Input

@[expose] public section

/-!
# The Ball Lemma (Ball package)

`TopComb.MW.exists_ballLemma` is BallLemma♭ + Annulus♭ (the interface between the PL foundations
and the globalization): the use-site form of [Sk17, arXiv:1704.00143v5, Lemma 4.2] and of the
annulus step of the proof of Thm 4.1.

Let `f : |K| → ℝ^d` be PL and strongly in general position, all faces of dimension `≤ k`,
`rd ≥ (r+1)k + 3`, `k + 2 ≤ d`, and let `σ₁, …, σ_r` be pairwise disjoint faces with every
`r`-fold point in the open faces. Then there are `q ∈ ℝ^d` and a homogeneous PL gauge `γ`, positive
off `0`, such that for `β = q + {γ ≤ 1}` (a star body, hence a PL ball with an `ℝ^d`-retraction):
* (b2) the `r`-fold points of `f` on `σ` map into `int β`;
* (b3) `f⁻¹β` lies in the open stars of the `σᵢ`;
* (b4) each `Nᵢ = σᵢ ∩ f⁻¹β` is a face disk (`IsFaceDisk`): a PL `dim σᵢ`-ball in the open face,
  with an injective PL parametrization by the cube, its open cube going onto `σᵢ ∩ f⁻¹(int β)`;
  in particular `f|Nᵢ` is proper;
* (b5) `∂(σ₁ × ⋯ × σ_r)` is a strong deformation retract of `σ^× − Int N^×`.

Route: cones `Cᵢ` over the `r`-fold preimages from generic apices `pᵢ` in the open faces; a
cone `C` over `⋃ f Cᵢ` from a generic apex `q`; `β = {ρ ≤ ε}` for the cone function `ρ` of `C`.
Strong general position gives `f⁻¹ C ∩ |K| = ⋃ Cᵢ`. In each face, `ρ ∘ f` and the cone function of
`Cᵢ` have the same zero set; the comparison map (fixing the boundary of the face) carries `Nᵢ`
onto a star body, which gives (b4) and, radially, (b5). No collapses, no RS 3.27, no annulus
theorem. The case without `r`-fold points (`Z = ∅`) is included: then `Cᵢ = {pᵢ}`.

The hypothesis `k + 2 ≤ d` is needed when there are no `r`-fold points: for `(r, k, d) = (4, 0, 1)`
the metastable inequality holds, but in `ℝ¹` an interval containing four image points may contain
others, and [Sk17, Lemma 4.2] fails. It holds in the range of `MWPosInput`.
-/

noncomputable section

open Set Finset Filter Topology Module TopComb TopComb.RegNbhd

namespace TopComb.MW

variable {N d r : ℕ}

/-! ### Small facts -/

/-- An affine map injective on a simplex maps it onto a simplex (as a finset). -/
theorem affineIndependent_image_of_injOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [DecidableEq F] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (A : E →ᵃ[ℝ] F)
    (hA : InjOn A (convexHull ℝ (s : Set E))) :
    AffineIndependent ℝ ((↑) : ↥(s.image A) → F) := by
  have h := (AffineIndependent.map_of_injOn hs A hA).range
  refine h.mono ?_
  intro y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨⟨v, hv⟩, rfl⟩

theorem coneOver_iUnion {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} (a : E)
    (S : ι → Set E) : coneOver a (⋃ i, S i) = ⋃ i, coneOver a (S i) := by
  ext x
  simp only [coneOver, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨i, hz⟩, t, ht, rfl⟩
    exact ⟨i, z, hz, t, ht, rfl⟩
  · rintro ⟨i, z, hz, t, ht, rfl⟩
    exact ⟨z, ⟨i, hz⟩, t, ht, rfl⟩

/-- A closed face misses the open faces of disjoint faces. -/
theorem face_inter_openFace_eq_empty {σ τ : Finset (Fin (N + 1))} (h : Disjoint σ τ)
    (hτ : τ.Nonempty) {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hx' : x ∈ openFace τ) : False := by
  obtain ⟨u, hu⟩ := hτ
  have h1 : u ∈ supp x := by rw [hx'.2]; exact hu
  exact Finset.disjoint_left.1 h (hx.2 h1) hu

/-- A point of the closed face off the open face has a vanishing coordinate in the face. -/
theorem exists_eq_zero_of_not_mem_openFace {σ : Finset (Fin (N + 1))}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hx' : x ∉ openFace σ) : ∃ u ∈ σ, x u = 0 := by
  by_contra h
  push Not at h
  refine hx' ⟨hx.1, Finset.Subset.antisymm hx.2 fun u hu => ?_⟩
  simpa [supp] using h u hu

/-- A point of the closed face whose coordinates on the face are positive is in the open face. -/
theorem mem_openFace_of_mem_face_of_pos {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face σ) (hpos : ∀ u ∈ σ, 0 < x u) : x ∈ openFace σ :=
  mem_openFace_of_pos hpos (inAff_of_mem_face hx).1 hx.1.2

theorem isCompact_face_poly (σ : Finset (Fin (N + 1))) : IsCompact (face σ) := by
  rw [face_eq_convexHull]
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (σ.finite_toSet.image _)

theorem isOpen_posOn (σ : Finset (Fin (N + 1))) :
    IsOpen {x : Fin (N + 1) → ℝ | ∀ u ∈ σ, 0 < x u} := by
  have : {x : Fin (N + 1) → ℝ | ∀ u ∈ σ, 0 < x u} = ⋂ u ∈ σ, {x | 0 < x u} := by
    ext x
    simp
  rw [this]
  exact isOpen_biInter_finset fun u _ => isOpen_lt continuous_const (continuous_apply u)

/-- **Injectivity near a compact set.** A map continuous on a compact set `F`, injective on a
compact `C ⊆ F` and locally injective on `F` at the points of `C`, is injective on `V ∩ F` for an
open `V ⊇ C`. -/
theorem exists_isOpen_injOn {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {F C : Set X} (hF : IsCompact F) (hC : IsCompact C) (hCF : C ⊆ F) {g : X → Y}
    (hg : ContinuousOn g F) (hinj : InjOn g C) (hloc : ∀ c ∈ C, ∃ U ∈ 𝓝 c, InjOn g (U ∩ F)) :
    ∃ V, IsOpen V ∧ C ⊆ V ∧ InjOn g (V ∩ F) := by
  by_contra hno
  push Not at hno
  have hbad : ∀ n : ℕ, ∃ xy : X × X, xy.1 ∈ Metric.thickening (1 / (n + 1)) C ∩ F ∧
      xy.2 ∈ Metric.thickening (1 / (n + 1)) C ∩ F ∧ g xy.1 = g xy.2 ∧ xy.1 ≠ xy.2 := by
    intro n
    have h := hno (Metric.thickening (1 / (n + 1)) C) Metric.isOpen_thickening
      (Metric.self_subset_thickening (by positivity) C)
    simp only [InjOn, not_forall] at h
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
    exact ⟨(x, y), hx, hy, hxy, hne⟩
  choose xy hx hy hxy hne using hbad
  obtain ⟨⟨a, b⟩, hab, φ, hφ, hlim⟩ := (hF.prod hF).tendsto_subseq (x := xy)
    fun n => ⟨(hx n).2, (hy n).2⟩
  have hlim1 : Tendsto (fun n => (xy (φ n)).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hlim2 : Tendsto (fun n => (xy (φ n)).2) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  -- the limits lie in `C`
  have hinC : ∀ {z : ℕ → X} {c : X}, Tendsto z atTop (𝓝 c) →
      (∀ n, z n ∈ Metric.thickening (1 / (φ n + 1)) C) → c ∈ C := by
    intro z c hz hzC
    have hCne : C.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have := hzC 0
      simp [h] at this
    rw [← hC.isClosed.closure_eq, Metric.mem_closure_iff_infDist_zero hCne]
    have hd : Tendsto (fun n => Metric.infDist (z n) C) atTop (𝓝 (Metric.infDist c C)) :=
      ((Metric.continuous_infDist_pt C).tendsto c).comp hz
    have hup : Tendsto (fun n : ℕ => (1 : ℝ) / (φ n + 1)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact this.comp hφ.tendsto_atTop
    refine le_antisymm (le_of_tendsto_of_tendsto' hd hup fun n => ?_) Metric.infDist_nonneg
    exact ((Metric.mem_thickening_iff_infDist_lt hCne).1 (hzC n)).le
  have haC : a ∈ C := hinC hlim1 fun n => (hx (φ n)).1
  have hbC : b ∈ C := hinC hlim2 fun n => (hy (φ n)).1
  have hgab : g a = g b := by
    have h1 := ((hg a (hCF haC)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim1,
      Eventually.of_forall fun n => (hx (φ n)).2⟩))
    have h2 := ((hg b (hCF hbC)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim2,
      Eventually.of_forall fun n => (hy (φ n)).2⟩))
    exact tendsto_nhds_unique (h1.congr fun n => hxy (φ n)) h2
  obtain rfl := hinj haC hbC hgab
  obtain ⟨U, hU, hUinj⟩ := hloc a haC
  obtain ⟨n, hn⟩ := ((hlim1.eventually hU).and (hlim2.eventually hU)).exists
  exact hne (φ n) (hUinj ⟨hn.1, (hx (φ n)).2⟩ ⟨hn.2, (hy (φ n)).2⟩ (hxy (φ n)))

/-! ### The Ball Lemma -/

/-- The Ball Lemma with injectivity on the disks under local injectivity at the `r`-fold points
of each face (the common core of `exists_ballLemma` and `exists_ballLemma_injOn`). -/
theorem exists_ballLemma_core (hr : 2 ≤ r) {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsPLOn K f) (hgp : IsStrongGP K f) {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1)
    (hrange : (r + 1) * k + 3 ≤ r * d) (hkd : k + 2 ≤ d) (σ : Fin r → Finset (Fin (N + 1)))
    (hσ : ∀ i, σ i ∈ K.faces) (hdisj : Pairwise fun i j => Disjoint (σ i) (σ j))
    (hbd : ∀ x ∈ coinSet f σ, ∀ i, x i ∈ openFace (σ i)) :
    ∃ (q : Fin d → ℝ) (γ : (Fin d → ℝ) → ℝ),
      TauCeti.IsPiecewiseAffineOn γ univ ∧ (∀ (t : ℝ) y, 0 ≤ t → γ (t • y) = t * γ y) ∧
      (∀ y, y ≠ 0 → 0 < γ y) ∧
      (∀ x ∈ coinSet f σ, ∀ i, γ (f (x i) - q) < 1) ∧
      (∀ y ∈ K.space, γ (f y - q) ≤ 1 → ∃ i, y ∈ upCone (σ i)) ∧
      (∀ i, IsFaceDisk (σ i) {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1}
        {x | x ∈ face (σ i) ∧ γ (f x - q) < 1}) ∧
      (∀ i, ∃ (Λ : (Fin (N + 1) → ℝ) → Fin (#(σ i) - 1) → ℝ)
        (Λ' : (Fin (#(σ i) - 1) → ℝ) → Fin (N + 1) → ℝ),
        ContinuousOn Λ (face (σ i)) ∧ ContinuousOn Λ' (Metric.closedBall 0 1) ∧
        MapsTo Λ (face (σ i)) (Metric.closedBall 0 1) ∧ MapsTo Λ' (Metric.closedBall 0 1) (face (σ i)) ∧
        (∀ x ∈ face (σ i), Λ' (Λ x) = x) ∧ (∀ u ∈ Metric.closedBall (0 : Fin (#(σ i) - 1) → ℝ) 1,
          Λ (Λ' u) = u) ∧
        ∀ x ∈ face (σ i), (‖Λ x‖ ≤ 1 / 2 ↔ γ (f x - q) ≤ 1) ∧
          (‖Λ x‖ < 1 / 2 ↔ γ (f x - q) < 1) ∧ (‖Λ x‖ = 1 ↔ x ∉ openFace (σ i))) ∧
      (∀ i, (∀ x ∈ coinSet f σ, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))) →
        InjOn f {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1}) ∧
      ∃ H, IsSDR {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (f (x i) - q)} (prodFaceBd σ) H := by
  classical
  have : NeZero r := ⟨by omega⟩
  have hσne : ∀ i, (σ i).Nonempty := fun i => K.nonempty_of_mem _ (hσ i)
  have hfc : ContinuousOn f K.space := hf.isPiecewiseAffineOn.continuousOn
  have hfaceK : ∀ i, face (σ i) ⊆ K.space := fun i => face_subset_space (hσ i)
  /- ## Arithmetic -/
  set w : ℤ := ∑ j, ((#(σ j) : ℤ) - 1) - ((r : ℤ) - 1) * d with hw
  have hσk : ∀ j, (#(σ j) : ℤ) ≤ k + 1 := fun j => by exact_mod_cast hk _ (hσ j)
  have hrange' : ((r : ℤ) + 1) * k + 3 ≤ r * d := by exact_mod_cast hrange
  have hkd' : (k : ℤ) + 2 ≤ d := by exact_mod_cast hkd
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hsum_le : ∀ i, ∑ j, ((#(σ j) : ℤ) - 1) ≤ ((#(σ i) : ℤ) - 1) + ((r : ℤ) - 1) * k := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ Finset.univ.erase i, ((#(σ j) : ℤ) - 1) ≤
        ∑ _j ∈ Finset.univ.erase i, (k : ℤ) := Finset.sum_le_sum fun j _ => by
      have := hσk j; omega
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [hcast] at this
    linarith
  have hw_face : ∀ i, w + 2 ≤ #(σ i) := fun i => by
    have := hsum_le i
    have h1 : ((r : ℤ) - 1) * k + 1 ≤ ((r : ℤ) - 1) * d := by nlinarith
    simp only [hw]
    linarith
  have hw_amb : w + k + 3 ≤ d := by
    have := hsum_le ⟨0, by omega⟩
    have := hσk ⟨0, by omega⟩
    simp only [hw]
    nlinarith
  have hrk : (r + 1) * k < r * d := by omega
  /- ## The `r`-fold set and its projections -/
  have hdimZ : DimLE (coinSet f σ) w := hgp r σ hr hσ
  obtain ⟨T, hTind, hTeq⟩ := exists_simplices_coinSet hf σ hσ hdisj
  set π : Fin r → (Fin r → Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) := fun i =>
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin (N + 1) → ℝ) i).toAffineMap
  set X : Fin r → Set (Fin (N + 1) → ℝ) := fun i => (π i) '' coinSet f σ
  have hXdim : ∀ i, DimLE (X i) w := fun i => hdimZ.image (π i)
  have hXo : ∀ i, X i ⊆ openFace (σ i) := by
    rintro i _ ⟨x, hx, rfl⟩
    exact hbd x hx i
  set TX : Fin r → Finset (Finset (Fin (N + 1) → ℝ)) := fun i =>
    (T.filter fun s => s.Nonempty).image fun s : Finset (Fin r → Fin (N + 1) → ℝ) => s.image (π i)
  have hTXind : ∀ i, ∀ t ∈ TX i, AffineIndependent ℝ ((↑) : t → Fin (N + 1) → ℝ) := by
    intro i t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have hsT := (Finset.mem_filter.1 hs).1
    refine affineIndependent_image_of_injOn (hTind s hsT) (π i) ?_
    exact (injOn_eval_coinSet hgp hk hrk hσ hdisj i).mono (by
      rw [hTeq]; exact fun _ hx => mem_iUnion₂.2 ⟨s, hsT, hx⟩)
  have hTXne : ∀ i, ∀ t ∈ TX i, t.Nonempty := by
    intro i t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact (Finset.mem_filter.1 hs).2.image _
  have hXeq : ∀ i, X i = ⋃ t ∈ TX i, convexHull ℝ (t : Set (Fin (N + 1) → ℝ)) := by
    intro i
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hTeq] at hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      have hsne : s.Nonempty := by
        rcases s.eq_empty_or_nonempty with rfl | h
        · simp at hxs
        · exact h
      refine mem_iUnion₂.2 ⟨s.image (π i), Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs, hsne⟩,
        rfl⟩, ?_⟩
      rw [Finset.coe_image, ← AffineMap.image_convexHull]
      exact Set.mem_image_of_mem _ hxs
    · intro y hy
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      rw [Finset.coe_image, ← AffineMap.image_convexHull] at hyt
      obtain ⟨x, hx, rfl⟩ := hyt
      exact ⟨x, by rw [hTeq]; exact mem_iUnion₂.2 ⟨s, (Finset.mem_filter.1 hs).1, hx⟩, rfl⟩
  /- ## Generic apices in the faces -/
  have hgenp : ∀ i, ∃ p ∈ openFace (σ i), coneOver p (X i) ∩ closure (selfInt K f (σ i)) ⊆ X i ∧
      p ∉ closure (selfInt K f (σ i)) ∧
      ∀ Q ∈ (TX i).image fun t : Finset (Fin (N + 1) → ℝ) =>
        affineSpan ℝ (t : Set (Fin (N + 1) → ℝ)), p ∉ Q := by
    intro i
    refine exists_mem_openFace_generic (hσne i) (hXdim i)
      (DimLE.closure (IsStrongGP.dimLE_selfInt' hgp hk (hσ i)))
      (by have := hσk i; omega) (by have := hw_amb; omega) _ fun Q hQ => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
    have h1 := finrank_direction_affineSpan_le (hTXind i t ht) (hTXne i t ht)
    have h2 := DimLE.card_le (hXdim i) (hTXind i t ht) (hTXne i t ht) (by
      rw [hXeq i]; exact fun _ hx => mem_iUnion₂.2 ⟨t, ht, hx⟩)
    have := hw_face i
    omega
  choose p hpO hpcone hpS hpQ using hgenp
  have hpnot : ∀ i, ∀ t ∈ TX i, p i ∉ affineSpan ℝ (t : Set (Fin (N + 1) → ℝ)) :=
    fun i t ht => hpQ i _ (Finset.mem_image_of_mem _ ht)
  /- ## The cones `Cᵢ` -/
  set C : Fin r → Set (Fin (N + 1) → ℝ) := fun i => insert (p i) (coneOver (p i) (X i))
  have hCo : ∀ i, C i ⊆ openFace (σ i) := by
    rintro i y (rfl | ⟨z, hz, t, ht, rfl⟩)
    · exact hpO i
    · exact (convex_openFace (σ i)).lineMap_mem (hpO i) (hXo i hz) ht
  have hCK : ∀ i, C i ⊆ K.space := fun i =>
    (hCo i).trans ((openFace_subset_face _).trans (hfaceK i))
  have hXC : ∀ i, X i ⊆ C i := fun i _ hy => Or.inr (subset_coneOver _ _ hy)
  -- a point of `Cᵢ` with a second preimage is an `r`-fold point
  have hCself : ∀ i, ∀ c ∈ C i, ∀ y ∈ K.space, y ≠ c → f y = f c → c ∈ X i := by
    intro i c hc y hy hyc hfy
    have hcs : c ∈ selfInt K f (σ i) :=
      ⟨openFace_subset_face _ (hCo i hc), y, hy, hyc, hfy⟩
    rcases hc with rfl | hc
    · exact absurd (subset_closure hcs) (hpS i)
    · exact hpcone i ⟨hc, subset_closure hcs⟩
  -- preimages of points of the cones
  have hpre : ∀ i, ∀ c ∈ C i, ∀ y ∈ K.space, f y = f c → ∃ j, y ∈ C j := by
    intro i c hc y hy hfy
    by_cases hyc : y = c
    · exact ⟨i, hyc ▸ hc⟩
    obtain ⟨x, hx, rfl⟩ := hCself i c hc y hy hyc hfy
    obtain ⟨j, rfl⟩ := coinSet_eq_of_strongGP hgp hk hrk hσ hx hy i hfy
    exact ⟨j, hXC j ⟨x, hx, rfl⟩⟩
  have hCinj : ∀ i, InjOn f (C i) := by
    intro i c hc c' hc' hfc'
    by_contra hne
    obtain ⟨x, hx, rfl⟩ := hCself i _ hc c' (hCK i hc') (Ne.symm hne) hfc'.symm
    obtain ⟨j, hj⟩ := coinSet_eq_of_strongGP hgp hk hrk hσ hx (hCK i hc') i hfc'.symm
    by_cases hji : j = i
    · subst hji
      exact hne hj.symm
    · exact face_inter_openFace_eq_empty (hdisj hji) (hσne i) (hx.1 j)
        (hj ▸ hCo i hc') |>.elim
  /- ## Simplices of the cones, refined so that `f` is affine on them -/
  set UC : Fin r → Finset (Finset (Fin (N + 1) → ℝ)) := fun i =>
    insert {p i} ((TX i).image fun t : Finset (Fin (N + 1) → ℝ) => insert (p i) t)
  have hUCind : ∀ i, ∀ u ∈ UC i, AffineIndependent ℝ ((↑) : u → Fin (N + 1) → ℝ) := by
    intro i u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      exact affineIndependent_insert (hTXind i t ht) (hpnot i t ht)
  have hUCeq : ∀ i, (⋃ u ∈ UC i, convexHull ℝ (u : Set (Fin (N + 1) → ℝ))) = C i := by
    intro i
    simp only [UC, Finset.mem_insert, Finset.mem_image, iUnion_iUnion_eq_or_left,
      Finset.coe_singleton, convexHull_singleton]
    ext y
    simp only [mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
    constructor
    · rintro (rfl | ⟨u, ⟨t, ht, rfl⟩, hy⟩)
      · exact Or.inl rfl
      · rw [Finset.coe_insert, convexHull_insert_eq] at hy
        rcases hy with rfl | ⟨z, hz, s, hs, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨z, ?_, s, hs, rfl⟩
          rw [hXeq i]
          exact mem_biUnion ht hz
    · rintro (rfl | ⟨z, hz, s, hs, rfl⟩)
      · exact Or.inl rfl
      · rw [hXeq i] at hz
        obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
        refine Or.inr ⟨insert (p i) t, ⟨t, ht, rfl⟩, ?_⟩
        rw [Finset.coe_insert, convexHull_insert_eq]
        exact Or.inr ⟨z, hzt, s, hs, rfl⟩
  have hrefine : ∀ i, ∃ U : Finset (Finset (Fin (N + 1) → ℝ)),
      (∀ u ∈ U, AffineIndependent ℝ ((↑) : u → Fin (N + 1) → ℝ)) ∧
      (⋃ u ∈ U, convexHull ℝ (u : Set (Fin (N + 1) → ℝ))) = C i ∧
      ∀ u ∈ U, ∃ A : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
        EqOn f A (convexHull ℝ (u : Set (Fin (N + 1) → ℝ))) := fun i => by
    obtain ⟨U, hUind, hUeq, hUaff⟩ := exists_refine_affine hf (UC i) (hUCind i) fun u hu =>
      Set.Subset.trans (b := ⋃ u ∈ UC i, convexHull ℝ (u : Set (Fin (N + 1) → ℝ)))
        (fun _ hx => mem_iUnion₂.2 ⟨u, hu, hx⟩) ((hUCeq i).le.trans (hCK i))
    exact ⟨U, hUind, hUeq.trans (hUCeq i), hUaff⟩
  choose U hUind hUeq hUaff using hrefine
  have hUC : ∀ i, ∀ u ∈ U i, convexHull ℝ (u : Set (Fin (N + 1) → ℝ)) ⊆ C i := fun i u hu =>
    Set.Subset.trans (b := ⋃ u ∈ U i, convexHull ℝ (u : Set (Fin (N + 1) → ℝ)))
      (fun _ hx => mem_iUnion₂.2 ⟨u, hu, hx⟩) (hUeq i).le
  /- ## The images and the cone `C` -/
  set V : Finset (Finset (Fin d → ℝ)) := Finset.univ.biUnion fun i => (U i).image (Finset.image f)
  have hVind : ∀ v ∈ V, AffineIndependent ℝ ((↑) : v → Fin d → ℝ) := by
    intro v hv
    obtain ⟨i, -, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨A, hA⟩ := hUaff i u hu
    have : u.image f = u.image A := Finset.image_congr fun x hx =>
      hA (subset_convexHull ℝ _ hx)
    rw [this]
    exact affineIndependent_image_of_injOn (hUind i u hu) A fun x hx y hy hxy =>
      hCinj i (hUC i u hu hx) (hUC i u hu hy) (by rw [hA hx, hA hy]; exact hxy)
  set Y : Set (Fin d → ℝ) := ⋃ i, f '' C i
  have hYeq : Y = ⋃ v ∈ V, convexHull ℝ (v : Set (Fin d → ℝ)) := by
    ext z
    simp only [Y, V, mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨i, y, hy, rfl⟩
      rw [← hUeq i] at hy
      obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy
      obtain ⟨A, hA⟩ := hUaff i u hu
      refine ⟨u.image f, ⟨i, u, hu, rfl⟩, ?_⟩
      have : u.image f = u.image A := Finset.image_congr fun x hx => hA (subset_convexHull ℝ _ hx)
      rw [this, Finset.coe_image, ← AffineMap.image_convexHull, hA hyu]
      exact mem_image_of_mem _ hyu
    · rintro ⟨v, ⟨i, u, hu, rfl⟩, hz⟩
      obtain ⟨A, hA⟩ := hUaff i u hu
      have : u.image f = u.image A := Finset.image_congr fun x hx => hA (subset_convexHull ℝ _ hx)
      rw [this, Finset.coe_image, ← AffineMap.image_convexHull] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨i, y, hUC i u hu hy, hA hy⟩
  set a' : ℤ := max (w + 1) 0
  have hCdim : ∀ i, DimLE (C i) a' := fun i => by
    have h1 : DimLE (coneOver (p i) (X i)) a' :=
      (DimLE.coneOver (hXdim i) (p i)).mono subset_rfl (le_max_left _ _)
    have h2 : DimLE ({p i} : Set (Fin (N + 1) → ℝ)) a' :=
      dimLE_of_subset (P := affineSpan ℝ {p i}) (subset_affineSpan ℝ _) (by
        rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
        exact le_max_right _ _)
    rw [show C i = {p i} ∪ coneOver (p i) (X i) from Set.insert_eq _ _]
    exact h2.union h1
  have hYdim : DimLE Y a' := by
    have := DimLE.biUnion (s := (univ : Set (Fin r))) finite_univ (k := a')
      fun i _ => DimLE.image_of_isPLOn hf (hCK i) (hCdim i)
    simpa [Y] using this
  have hfKdim : DimLE (f '' K.space) k := DimLE.image_of_isPLOn hf subset_rfl (dimLE_space K hk)
  have hVne : ∀ v ∈ V, v.Nonempty → (finrank ℝ (affineSpan ℝ (v : Set (Fin d → ℝ))).direction :
      ℤ) ≤ a' := fun v hv hvne => by
    have h1 := finrank_direction_affineSpan_le (hVind v hv) hvne
    have h2 := DimLE.card_le hYdim (hVind v hv) hvne (by
      rw [hYeq]; exact fun _ hx => mem_iUnion₂.2 ⟨v, hv, hx⟩)
    omega
  obtain ⟨q, hqcone, hqS, hqQ⟩ := exists_generic hYdim hfKdim
    (by simp only [Module.finrank_fin_fun]; omega)
    (by simp only [Module.finrank_fin_fun]; omega)
    ((V.filter fun v => v.Nonempty).image fun v : Finset (Fin d → ℝ) =>
      affineSpan ℝ (v : Set (Fin d → ℝ)))
    fun Q hQ => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hQ
      have := hVne v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
      simp only [Module.finrank_fin_fun]
      omega
  have hqnot : ∀ v ∈ V, q ∉ affineSpan ℝ (v : Set (Fin d → ℝ)) := by
    intro v hv
    rcases v.eq_empty_or_nonempty with rfl | hvne
    · simpa using AffineSubspace.notMem_bot ℝ (Fin d → ℝ) q
    · exact hqQ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hvne⟩))
  /- ## The cone functions -/
  obtain ⟨ρ, hρPL, hρ0, hρZ, hρε⟩ := exists_cone_fn q V hVind hqnot
  have hρZ' : ∀ y, ρ y = 0 ↔ y ∈ insert q (coneOver q Y) := fun y => by rw [hρZ, hYeq]
  have hcone_i : ∀ i, ∃ ρi : (Fin (N + 1) → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ρi univ ∧
      (∀ x, 0 ≤ ρi x) ∧ (∀ x, ρi x = 0 ↔ x ∈ C i) ∧
      ∀ ε, 0 < ε → ∃ γ : (Fin (N + 1) → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn γ univ ∧
        (∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) ∧ (∀ x, x ≠ 0 → 0 < γ x) ∧
        {x | ρi x ≤ ε} = {x | γ (x - p i) ≤ 1} ∧ {x | ρi x < ε} = {x | γ (x - p i) < 1} :=
    fun i => by
      obtain ⟨ρi, h1, h2, h3, h4⟩ := exists_cone_fn (p i) (TX i) (hTXind i) (hpnot i)
      exact ⟨ρi, h1, h2, fun x => by rw [h3, ← hXeq i], h4⟩
  choose ρi hρiPL hρi0 hρiZ hρiε using hcone_i
  -- the zero set of `ρ ∘ f`
  have hZf : ∀ y ∈ K.space, ρ (f y) = 0 ↔ ∃ i, y ∈ C i := by
    intro y hy
    rw [hρZ']
    constructor
    · rintro (h | h)
      · exact absurd ⟨y, hy, h⟩ hqS
      · obtain ⟨i, c, hc, hfc⟩ := mem_iUnion.1 (hqcone ⟨h, y, hy, rfl⟩)
        exact hpre i c hc y hy hfc.symm
    · rintro ⟨i, hyi⟩
      exact Or.inr (subset_coneOver _ _ (mem_iUnion.2 ⟨i, y, hyi, rfl⟩))
  have hZface : ∀ i, ∀ x ∈ face (σ i), ρ (f x) = 0 ↔ x ∈ C i := by
    intro i x hx
    rw [hZf x (hfaceK i hx)]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, h⟩⟩
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (face_inter_openFace_eq_empty (hdisj (Ne.symm hji)) (hσne j) hx (hCo j hj)).elim
  /- ## Choosing `ε` -/
  have hρc : Continuous ρ := continuousOn_univ.1 hρPL.continuousOn
  have hρf : ContinuousOn (fun y => ρ (f y)) K.space := hρc.comp_continuousOn hfc
  set Upos : Set (Fin (N + 1) → ℝ) := ⋃ i, {x | ∀ u ∈ σ i, 0 < x u}
  have hUpos : IsOpen Upos := isOpen_iUnion fun i => isOpen_posOn (σ i)
  have hev1 := RegNbhd.eventually_sublevel_subset_open (PLApprox.isCompact_space K) hρf hUpos fun y hy hle => by
    obtain ⟨i, hi⟩ := (hZf y hy).1 (le_antisymm hle (hρ0 _))
    exact mem_iUnion.2 ⟨i, fun u hu => pos_of_mem_openFace (hCo i hi) hu⟩
  have hev2 : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ Ψ : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ),
      TauCeti.IsPiecewiseAffineOn Φ (face (σ i)) ∧ TauCeti.IsPiecewiseAffineOn Ψ (face (σ i)) ∧
      MapsTo Φ (face (σ i)) (face (σ i)) ∧ MapsTo Ψ (face (σ i)) (face (σ i)) ∧
      LeftInvOn Ψ Φ (face (σ i)) ∧ LeftInvOn Φ Ψ (face (σ i)) ∧
      (∀ x ∈ face (σ i), (ρ (f x) ≤ ε ↔ ρi i (Φ x) ≤ ε) ∧ (ρ (f x) < ε ↔ ρi i (Φ x) < ε)) ∧
      ∀ ℓ : (Fin (N + 1) → ℝ) →ᵃ[ℝ] ℝ, (∀ x ∈ face (σ i), 0 ≤ ℓ x) →
        (∀ x ∈ face (σ i), ℓ x = 0 → ρ (f x) ≠ 0) →
        ∀ x ∈ face (σ i), ℓ x = 0 → Φ x = x ∧ Ψ x = x := fun i => by
    have hcomp : TauCeti.IsPiecewiseAffineOn (fun x => ρ (f x)) (face (σ i)) :=
      hρPL.comp (hf.isPiecewiseAffineOn.mono (hfaceK i)) (mapsTo_univ _ _)
    exact eventually_exists_sublevel_equiv_fix (isCompact_face_poly (σ i))
      (isConvexPolyhedron_face (σ i)) hcomp ((hρiPL i).mono (subset_univ _))
      (fun x _ => hρ0 _) (fun x _ => hρi0 i x) fun x hx => by rw [hZface i x hx, hρiZ]
  have hev3 : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      {x | x ∈ face (σ i) ∧ ρi i x ≤ ε} ⊆ {x | ∀ u ∈ σ i, 0 < x u} := fun i =>
    RegNbhd.eventually_sublevel_subset_open (isCompact_face_poly (σ i))
      (continuousOn_univ.1 (hρiPL i).continuousOn).continuousOn (isOpen_posOn (σ i))
      fun x hx hle => fun u hu =>
        pos_of_mem_openFace (hCo i ((hρiZ i x).1 (le_antisymm hle (hρi0 i x)))) hu
  -- injectivity near the cones
  have hCcomp : ∀ i, IsCompact (C i) := fun i => by
    rw [← hUCeq i]
    exact (UC i).finite_toSet.isCompact_biUnion fun u _ =>
      Set.Finite.isCompact_convexHull (𝕜 := ℝ) u.finite_toSet
  have hlocinj : ∀ i, (∀ x ∈ coinSet f σ, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))) →
      ∀ c ∈ C i, ∃ U ∈ 𝓝 c, InjOn f (U ∩ face (σ i)) := by
    intro i hli c hc
    by_cases hcX : c ∈ X i
    · obtain ⟨x, hx, rfl⟩ := hcX
      exact hli x hx
    · have hcnot : c ∉ closure (selfInt K f (σ i)) := by
        rcases hc with rfl | hc
        · exact hpS i
        · exact fun h => hcX (hpcone i ⟨hc, h⟩)
      refine ⟨(closure (selfInt K f (σ i)))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hcnot, ?_⟩
      rintro x ⟨hxU, hxF⟩ y ⟨-, hyF⟩ hfxy
      by_contra hne
      exact hxU (subset_closure ⟨hxF, y, hfaceK i hyF, Ne.symm hne, hfxy.symm⟩)
  have hVex : ∀ i, ∃ V, IsOpen V ∧ C i ⊆ V ∧
      ((∀ x ∈ coinSet f σ, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))) →
        InjOn f (V ∩ face (σ i))) := fun i => by
    by_cases hli : ∀ x ∈ coinSet f σ, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))
    · obtain ⟨V, hV, hCV, hinj⟩ := exists_isOpen_injOn (isCompact_face_poly (σ i))
        (hCcomp i) ((hCo i).trans (openFace_subset_face _)) (hfc.mono (hfaceK i)) (hCinj i)
        (hlocinj i hli)
      exact ⟨V, hV, hCV, fun _ => hinj⟩
    · exact ⟨univ, isOpen_univ, subset_univ _, fun h => absurd h hli⟩
  choose Vinj hVo hCV hVinj using hVex
  have hev4 : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | x ∈ face (σ i) ∧ ρ (f x) ≤ ε} ⊆ Vinj i :=
    fun i => RegNbhd.eventually_sublevel_subset_open (isCompact_face_poly (σ i))
      (hρf.mono (hfaceK i)) (hVo i) fun x hx hle =>
        hCV i ((hZface i x hx).1 (le_antisymm hle (hρ0 _)))
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨hεpos, hε1⟩, hε2, hε3, hε4⟩ := ((hpos.and hev1).and
    ((Filter.eventually_all.2 hev2).and ((Filter.eventually_all.2 hev3).and
      (Filter.eventually_all.2 hev4)))).exists
  obtain ⟨γ, hγPL, hγhom, hγpos, hγle, hγlt⟩ := hρε ε hεpos
  choose Φ Ψ hΦPL hΨPL hΦm hΨm hΨΦ hΦΨ hiff hfix using hε2
  choose γi hγiPL hγihom hγipos hγile hγilt using fun i => hρiε i ε hεpos
  -- translating between `ρ` and `γ`
  have hle : ∀ y, γ (y - q) ≤ 1 ↔ ρ y ≤ ε := fun y => by
    have := congrArg (y ∈ ·) hγle
    simp only [mem_ofPred_eq] at this
    exact Iff.of_eq this.symm
  have hlt : ∀ y, γ (y - q) < 1 ↔ ρ y < ε := fun y => by
    have := congrArg (y ∈ ·) hγlt
    simp only [mem_ofPred_eq] at this
    exact Iff.of_eq this.symm
  have hile : ∀ i y, γi i (y - p i) ≤ 1 ↔ ρi i y ≤ ε := fun i y => by
    have := congrArg (y ∈ ·) (hγile i)
    simp only [mem_ofPred_eq] at this
    exact Iff.of_eq this.symm
  have hilt : ∀ i y, γi i (y - p i) < 1 ↔ ρi i y < ε := fun i y => by
    have := congrArg (y ∈ ·) (hγilt i)
    simp only [mem_ofPred_eq] at this
    exact Iff.of_eq this.symm
  /- ## The disks -/
  have hNo : ∀ i, {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1} ⊆ openFace (σ i) := by
    rintro i x ⟨hx, hxle⟩
    have hU := hε1 ⟨hfaceK i hx, (hle _).1 hxle⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hU
    by_cases hji : j = i
    · subst hji
      exact mem_openFace_of_mem_face_of_pos hx hj
    · exfalso
      obtain ⟨u, hu⟩ := hσne j
      have h0 := (inAff_of_mem_face hx).1 u (Finset.disjoint_left.1 (hdisj hji) hu)
      have := hj u hu
      linarith
  have hSo : ∀ i, {x | x ∈ face (σ i) ∧ γi i (x - p i) ≤ 1} ⊆ openFace (σ i) := by
    rintro i x ⟨hx, hxle⟩
    exact mem_openFace_of_mem_face_of_pos hx (hε3 i ⟨hx, (hile i x).1 hxle⟩)
  -- the comparison map fixes the boundary of the face
  have hfixbd : ∀ i, ∀ x ∈ face (σ i), x ∉ openFace (σ i) → Φ i x = x ∧ Ψ i x = x := by
    intro i x hx hxo
    obtain ⟨u, hu, hxu⟩ := exists_eq_zero_of_not_mem_openFace hx hxo
    refine hfix i (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) u).toAffineMap
      (fun y hy => hy.1.1 u) (fun y hy hyu h0 => ?_) x hx hxu
    have := pos_of_mem_openFace (hCo i ((hZface i y hy).1 h0)) hu
    simp only [LinearMap.coe_toAffineMap, LinearMap.coe_proj, Function.eval] at hyu
    linarith
  -- `Ψᵢ` carries the star body onto `Nᵢ`
  have hΨimg : ∀ i (P : ℝ → ℝ → Prop), (∀ x ∈ face (σ i), P (ρ (f x)) ε ↔ P (ρi i (Φ i x)) ε) →
      Ψ i '' {x | x ∈ face (σ i) ∧ P (ρi i x) ε} = {x | x ∈ face (σ i) ∧ P (ρ (f x)) ε} := by
    intro i P hP
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyP⟩, rfl⟩
      refine ⟨hΨm i hy, (hP _ (hΨm i hy)).2 ?_⟩
      rwa [hΦΨ i hy]
    · rintro ⟨hx, hxP⟩
      exact ⟨Φ i x, ⟨hΦm i hx, (hP x hx).1 hxP⟩, hΨΦ i hx⟩
  have hdisk : ∀ i, IsFaceDisk (σ i) {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1}
      {x | x ∈ face (σ i) ∧ γ (f x - q) < 1} := by
    intro i
    have hstar := isFaceDisk_star (hσne i) (hpO i) (hγiPL i) (hγihom i) (hγipos i) (hSo i)
    have hS1 : {x | x ∈ face (σ i) ∧ γi i (x - p i) ≤ 1} =
        {x | x ∈ face (σ i) ∧ ρi i x ≤ ε} := by ext x; simp [hile]
    have hS2 : {x | x ∈ face (σ i) ∧ γi i (x - p i) < 1} =
        {x | x ∈ face (σ i) ∧ ρi i x < ε} := by ext x; simp [hilt]
    have hN1 : {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1} = {x | x ∈ face (σ i) ∧ ρ (f x) ≤ ε} := by
      ext x; simp [hle]
    have hN2 : {x | x ∈ face (σ i) ∧ γ (f x - q) < 1} = {x | x ∈ face (σ i) ∧ ρ (f x) < ε} := by
      ext x; simp [hlt]
    rw [hS1, hS2] at hstar
    rw [hN1, hN2]
    refine hstar.image (fun x hx => hx.1) (hΨPL i) (hΦΨ i).injOn
      (hΨimg i (· ≤ ·) fun x hx => (hiff i x hx).1) (hΨimg i (· < ·) fun x hx => (hiff i x hx).2)
      (hN1 ▸ hNo i)
  /- ## The annulus model -/
  have hann : ∀ i, ∃ (Λ : (Fin (N + 1) → ℝ) → Fin (#(σ i) - 1) → ℝ)
      (Λ' : (Fin (#(σ i) - 1) → ℝ) → Fin (N + 1) → ℝ),
      ContinuousOn Λ (face (σ i)) ∧ ContinuousOn Λ' (Metric.closedBall 0 1) ∧
      MapsTo Λ (face (σ i)) (Metric.closedBall 0 1) ∧ MapsTo Λ' (Metric.closedBall 0 1) (face (σ i)) ∧
      (∀ x ∈ face (σ i), Λ' (Λ x) = x) ∧ (∀ u ∈ Metric.closedBall (0 : Fin (#(σ i) - 1) → ℝ) 1,
        Λ (Λ' u) = u) ∧
      ∀ x ∈ face (σ i), (‖Λ x‖ ≤ 1 / 2 ↔ γ (f x - q) ≤ 1) ∧
        (‖Λ x‖ < 1 / 2 ↔ γ (f x - q) < 1) ∧ (‖Λ x‖ = 1 ↔ x ∉ openFace (σ i)) := by
    intro i
    obtain ⟨R, R', hRc, hR'c, hRm, hR'm, hR'R, hRR', hRiff⟩ := exists_annulus_face (hσne i)
      (hpO i) (continuousOn_univ.1 (hγiPL i).continuousOn) (hγihom i) (hγipos i) (hSo i)
    refine ⟨fun x => R (Φ i x), fun u => Ψ i (R' u),
      hRc.comp_continuousOn (hΦPL i).continuousOn,
      (hΨPL i).continuousOn.comp hR'c.continuousOn hR'm, fun x hx => hRm (hΦm i hx),
      fun u hu => hΨm i (hR'm hu), fun x hx => ?_, fun u hu => ?_, fun x hx => ?_⟩
    · simp only [hR'R _ (hΦm i hx), hΨΦ i hx]
    · simp only [hΦΨ i (hR'm hu), hRR' u hu]
    · obtain ⟨h1, h2, h3⟩ := hRiff _ (hΦm i hx)
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, hile, ← (hiff i x hx).1, hle]
      · rw [h2, hilt, ← (hiff i x hx).2, hlt]
      · rw [h3]
        constructor
        · intro hΦx hxo
          apply hΦx
          by_contra hΦo
          have := (hfixbd i _ (hΦm i hx) hΦo).2
          rw [hΨΦ i hx] at this
          exact hΦo (this ▸ hxo)
        · intro hxo
          rw [(hfixbd i x hx hxo).1]
          exact hxo
  /- ## The annulus -/
  obtain ⟨H, hH⟩ := isSDR_radial hσne hpO hγihom (γ := γi)
  have hA_iff : ∀ i, ∀ x ∈ face (σ i), 1 ≤ γ (f x - q) ↔ 1 ≤ γi i (Φ i x - p i) := by
    intro i x hx
    rw [← not_lt, ← not_lt, hlt, hilt, (hiff i x hx).2]
  have hΦA : MapsTo (fun x : Fin r → Fin (N + 1) → ℝ => fun i => Φ i (x i))
      {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (f (x i) - q)}
      {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γi i (x i - p i)} := by
    rintro x ⟨hx, j, hj⟩
    exact ⟨fun i => hΦm i (hx i), j, (hA_iff j (x j) (hx j)).1 hj⟩
  have hΨA : MapsTo (fun x : Fin r → Fin (N + 1) → ℝ => fun i => Ψ i (x i))
      {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γi i (x i - p i)}
      {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (f (x i) - q)} := by
    rintro x ⟨hx, j, hj⟩
    refine ⟨fun i => hΨm i (hx i), j, (hA_iff j _ (hΨm j (hx j))).2 ?_⟩
    rwa [hΦΨ j (hx j)]
  have hΦB : MapsTo (fun x : Fin r → Fin (N + 1) → ℝ => fun i => Φ i (x i)) (prodFaceBd σ)
      (prodFaceBd σ) := by
    rintro x ⟨hx, j, hj⟩
    refine ⟨fun i => hΦm i (hx i), j, ?_⟩
    show Φ j (x j) ∉ openFace (σ j)
    rw [(hfixbd j (x j) (hx j) hj).1]
    exact hj
  have hΨB : MapsTo (fun x : Fin r → Fin (N + 1) → ℝ => fun i => Ψ i (x i)) (prodFaceBd σ)
      (prodFaceBd σ) := by
    rintro x ⟨hx, j, hj⟩
    refine ⟨fun i => hΨm i (hx i), j, ?_⟩
    show Ψ j (x j) ∉ openFace (σ j)
    rw [(hfixbd j (x j) (hx j) hj).2]
    exact hj
  have hcontΦ : ContinuousOn (fun x : Fin r → Fin (N + 1) → ℝ => fun i => Φ i (x i))
      {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (f (x i) - q)} :=
    continuousOn_pi.2 fun i => (hΦPL i).continuousOn.comp (continuous_apply i).continuousOn
      fun x hx => hx.1 i
  have hcontΨ : ContinuousOn (fun x : Fin r → Fin (N + 1) → ℝ => fun i => Ψ i (x i))
      {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γi i (x i - p i)} :=
    continuousOn_pi.2 fun i => (hΨPL i).continuousOn.comp (continuous_apply i).continuousOn
      fun x hx => hx.1 i
  have hBA : prodFaceBd σ ⊆ {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (f (x i) - q)} := by
    rintro x ⟨hx, j, hj⟩
    refine ⟨hx, j, ?_⟩
    by_contra h
    push Not at h
    exact hj (hNo j ⟨hx j, h.le⟩)
  refine ⟨q, γ, hγPL, hγhom, hγpos, fun x hx i => ?_, fun y hy hyle => ?_, hdisk, hann,
    fun i hli x hx y hy hxy => hVinj i hli ⟨hε4 i ⟨hx.1, (hle _).1 hx.2⟩, hx.1⟩
      ⟨hε4 i ⟨hy.1, (hle _).1 hy.2⟩, hy.1⟩ hxy, _, hH.transport hcontΦ hcontΨ hΦA hΦB hΨA hΨB (fun x hx => funext fun i => hΨΦ i (hx.1 i))
      hBA⟩
  · -- the `r`-fold points are inside
    rw [hlt, (hZf _ (hfaceK i (hx.1 i))).2 ⟨i, hXC i ⟨x, hx, rfl⟩⟩]
    exact hεpos
  · -- the open stars
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hε1 ⟨hy, (hle _).1 hyle⟩)
    exact ⟨i, ⟨hy.1, hy.2.1⟩, fun u hu => by simpa [supp] using (hi u hu).ne'⟩

/-- **BallLemma♭ + Annulus♭** ([Sk17, Lemma 4.2] and the annulus step, use-site form):
(b2)–(b5) of the module docstring. -/
theorem exists_ballLemma (hr : 2 ≤ r) {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsPLOn K f) (hgp : IsStrongGP K f) {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1)
    (hrange : (r + 1) * k + 3 ≤ r * d) (hkd : k + 2 ≤ d) (σ : Fin r → Finset (Fin (N + 1)))
    (hσ : ∀ i, σ i ∈ K.faces) (hdisj : Pairwise fun i j => Disjoint (σ i) (σ j))
    (hbd : ∀ x ∈ coinSet f σ, ∀ i, x i ∈ openFace (σ i)) :
    ∃ (q : Fin d → ℝ) (γ : (Fin d → ℝ) → ℝ),
      TauCeti.IsPiecewiseAffineOn γ univ ∧ (∀ (t : ℝ) y, 0 ≤ t → γ (t • y) = t * γ y) ∧
      (∀ y, y ≠ 0 → 0 < γ y) ∧
      (∀ x ∈ coinSet f σ, ∀ i, γ (f (x i) - q) < 1) ∧
      (∀ y ∈ K.space, γ (f y - q) ≤ 1 → ∃ i, y ∈ upCone (σ i)) ∧
      (∀ i, IsFaceDisk (σ i) {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1}
        {x | x ∈ face (σ i) ∧ γ (f x - q) < 1}) ∧
      ∃ H, IsSDR {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (f (x i) - q)} (prodFaceBd σ) H := by
  obtain ⟨q, γ, h1, h2, h3, h4, h5, h6, -, -, h7⟩ :=
    exists_ballLemma_core hr hf hgp hk hrange hkd σ hσ hdisj hbd
  exact ⟨q, γ, h1, h2, h3, h4, h5, h6, h7⟩

/-- **BallLemma♭ with injectivity on the disks**: if `f` is injective near each `r`-fold
point on its closed face (`hli`), it is injective on every disk `Nᵢ`. For the PL interpolations
of PLApprox, `hli` follows from general position (`exists_ballLemma_interp`). -/
theorem exists_ballLemma_injOn (hr : 2 ≤ r) {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsPLOn K f) (hgp : IsStrongGP K f) {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1)
    (hrange : (r + 1) * k + 3 ≤ r * d) (hkd : k + 2 ≤ d) (σ : Fin r → Finset (Fin (N + 1)))
    (hσ : ∀ i, σ i ∈ K.faces) (hdisj : Pairwise fun i j => Disjoint (σ i) (σ j))
    (hbd : ∀ x ∈ coinSet f σ, ∀ i, x i ∈ openFace (σ i))
    (hli : ∀ x ∈ coinSet f σ, ∀ i, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))) :
    ∃ (q : Fin d → ℝ) (γ : (Fin d → ℝ) → ℝ),
      TauCeti.IsPiecewiseAffineOn γ univ ∧ (∀ (t : ℝ) y, 0 ≤ t → γ (t • y) = t * γ y) ∧
      (∀ y, y ≠ 0 → 0 < γ y) ∧
      (∀ x ∈ coinSet f σ, ∀ i, γ (f (x i) - q) < 1) ∧
      (∀ y ∈ K.space, γ (f y - q) ≤ 1 → ∃ i, y ∈ upCone (σ i)) ∧
      (∀ i, IsFaceDisk (σ i) {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1}
        {x | x ∈ face (σ i) ∧ γ (f x - q) < 1}) ∧
      (∀ i, InjOn f {x | x ∈ face (σ i) ∧ γ (f x - q) ≤ 1}) ∧
      ∃ H, IsSDR {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (f (x i) - q)} (prodFaceBd σ) H := by
  obtain ⟨q, γ, h1, h2, h3, h4, h5, h6, -, h7, h8⟩ :=
    exists_ballLemma_core hr hf hgp hk hrange hkd σ hσ hdisj hbd
  exact ⟨q, γ, h1, h2, h3, h4, h5, h6, fun i => h7 i fun x hx => hli x hx i, h8⟩

end TopComb.MW

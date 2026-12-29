module

public import TopComb.TolerantTverberg.Centers
public import TopComb.PL.Intersection
public import TopComb.PLTop.Star
public import TopComb.Prescribable.Complex

/-!
# Maps into a half-space and balanced tuples (Appendix B of arXiv:2612.30206)

Let `d = r k` and `s = (r - 1) k`. The paper writes `H = ℝ^{d-1} × {0}`, `H₊ = ℝ^{d-1} × (0, ∞)` and
`L` for the `(s - 1)`-skeleton of the simplex. Here the dimension is written `d = e + 1`, so that
the height of a point is its last coordinate and `H` is a copy of `ℝ^e`.

* `skelCard N m`: the complex of all nonempty sets of at most `m` vertices; `L` is `skelCard N s`
  and the `s`-skeleton `K` is `skelCard N (s + 1)`.
* `IsHalfSpaceMap r s K f`: `f` is a continuous map from `|K|` to the closed half-space with
  `f⁻¹(H) = |L|` and without global `r`-fold points on `L`.
* `IsTuple m A`: `A₁, …, A_r` are pairwise disjoint sets of `m` vertices. The balanced tuples of the
  paper are those with `m = s + 1`, the `r`-tuples of pairwise disjoint facets those with `m = s`.
* `IsHalfSpaceMap.isTuple_of_nonempty_interPts`: Lemma B.2.
* `IsHalfSpaceMap.exists_extension`: a map on the `s`-skeleton extends to the simplex.
* `IsHalfSpaceMap.not_isUniversalCenter`: if every candidate center of type (B.3) has an outside
  vertex whose balanced extension has no common image point, then no candidate center is universal.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s m : ℕ}

/-! ### Definitions -/

/-- The complex of all nonempty sets of at most `m` vertices of `Δ_N`, the `(m - 1)`-skeleton. -/
def skelCard (N m : ℕ) : Cx N where
  faces := {σ | σ.Nonempty ∧ #σ ≤ m}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hτ hne := ⟨hne, (card_le_card hτ).trans h.2⟩

/-- `A₁, …, A_r` are pairwise disjoint sets with `m` elements each. For `m = s + 1` these are the
**balanced** tuples of the paper. -/
def IsTuple (m : ℕ) (A : Fin r → Finset (Fin (N + 1))) : Prop :=
  (∀ i, #(A i) = m) ∧ Pairwise fun i j => Disjoint (A i) (A j)

/-- `f : |K| → ℝ^{e+1}` maps `|K|` continuously into the closed upper half-space, the preimage of
the hyperplane `H` consists of the points of `|K|` in faces with at most `s` vertices
(`f⁻¹(H) = L`), and `f` has no global `r`-fold points on `L`. The height is the last coordinate. -/
structure IsHalfSpaceMap (r s : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ) :
    Prop where
  continuousOn : ContinuousOn f K.space
  height_eq_zero : ∀ p ∈ K.space, #(supp p) ≤ s → f p (Fin.last e) = 0
  height_pos : ∀ p ∈ K.space, s < #(supp p) → 0 < f p (Fin.last e)
  interPts_eq_empty : ∀ τ : Fin r → Finset (Fin (N + 1)), (∀ i, #(τ i) ≤ s) →
    (Pairwise fun i j => Disjoint (τ i) (τ j)) → interPts f τ = ∅

/-! ### Skeleta and faces -/

theorem mem_faces_skelCard {σ : Finset (Fin (N + 1))} :
    σ ∈ (skelCard N m).faces ↔ σ.Nonempty ∧ #σ ≤ m := Iff.rfl

theorem mem_space_skelCard {p : Fin (N + 1) → ℝ} :
    p ∈ (skelCard N m).space ↔ p ∈ Simplex N ∧ #(supp p) ≤ m :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2, supp_nonempty_of_mem_Simplex h.1, h.2⟩⟩

/-- The two notions `TopComb.TolerantTverberg.face` and `TopComb.face` agree. -/
theorem face_coe (σ : Finset (Fin (N + 1))) :
    TopComb.TolerantTverberg.face (σ : Set (Fin (N + 1))) = TopComb.face σ := by
  ext x
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · by_contra hvσ
    exact mem_supp.1 hv (h v (by simpa using hvσ))
  · exact notMem_supp.1 fun h' => hv (by simpa using h h')

/-- A common image point of faces is an `r`-fold coincidence. -/
theorem nonempty_iInter_image_iff (hr : 0 < r) {d : ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (N + 1))} :
    (⋂ i, f '' TopComb.TolerantTverberg.face (σ i : Set (Fin (N + 1)))).Nonempty ↔
      (interPts f σ).Nonempty := by
  simp only [face_coe]
  constructor
  · rintro ⟨y, hy⟩
    choose x hx hxy using Set.mem_iInter.1 hy
    exact ⟨x, hx, fun i j => (hxy i).trans (hxy j).symm⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨f (x ⟨0, hr⟩), Set.mem_iInter.2 fun i => ⟨x i, hx i, hxy i _⟩⟩

theorem IsTuple.card_eq {A : Fin r → Finset (Fin (N + 1))} (h : IsTuple m A) (i : Fin r) :
    #(A i) = m := h.1 i

theorem IsTuple.disjoint {A : Fin r → Finset (Fin (N + 1))} (h : IsTuple m A) {i j : Fin r}
    (hij : i ≠ j) : Disjoint (A i) (A j) := h.2 hij

/-! ### Lemma B.2 -/

/-- If pairwise disjoint faces of `K` have a common image point under a half-space map, each of them
has more than `s` vertices. -/
theorem IsHalfSpaceMap.lt_card {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}
    (hf : IsHalfSpaceMap r s K f) {σ : Fin r → Finset (Fin (N + 1))} (hσK : ∀ i, σ i ∈ K.faces)
    (hσ : Pairwise fun i j => Disjoint (σ i) (σ j)) (hne : (interPts f σ).Nonempty) (i : Fin r) :
    s < #(σ i) := by
  by_contra! hi
  obtain ⟨x, hx, hxf⟩ := hne
  have hxK : ∀ j, x j ∈ K.space := fun j => face_subset_space (hσK j) (hx j)
  have h0 : f (x i) (Fin.last e) = 0 :=
    hf.height_eq_zero _ (hxK i) ((card_le_card (hx i).2).trans hi)
  have hsupp : ∀ j, #(supp (x j)) ≤ s := fun j => by
    by_contra! hj
    have := hf.height_pos _ (hxK j) hj
    rw [hxf j i, h0] at this
    exact lt_irrefl _ this
  have hmem : x ∈ interPts f fun j => supp (x j) := ⟨fun j => mem_face_supp (hx j).1, hxf⟩
  rw [hf.interPts_eq_empty _ hsupp fun j l hjl => (hσ hjl).mono (hx j).2 (hx l).2] at hmem
  exact hmem

/-- **Lemma B.2 of arXiv:2612.30206.** Let `f` be a half-space map. If pairwise disjoint faces
`σ₁, …, σ_r` with `r (s + 1)` vertices in total have a common image point, they form a balanced
tuple. By `total_card` the number `r (s + 1)` is `(r - 1) (d + 1) + 1`. -/
theorem IsHalfSpaceMap.isTuple_of_nonempty_interPts {K : Cx N}
    {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} (hf : IsHalfSpaceMap r s K f)
    {σ : Fin r → Finset (Fin (N + 1))} (hσK : ∀ i, σ i ∈ K.faces)
    (hσ : Pairwise fun i j => Disjoint (σ i) (σ j)) (hcard : ∑ i, #(σ i) = r * (s + 1))
    (hne : (interPts f σ).Nonempty) : IsTuple (s + 1) σ := by
  have h := hf.lt_card hσK hσ hne
  refine ⟨fun i => ?_, hσ⟩
  have := (sum_eq_sum_iff_of_le (s := univ) (f := fun _ : Fin r => s + 1) (g := fun i => #(σ i))
    fun i _ => h i).1 (by rw [hcard]; simp)
  exact (this i (mem_univ i)).symm

/-- With `d = e + 1 = r k` and `s = (r - 1) k`: `(r - 1) (d + 1) + 1 = r (s + 1)`. -/
theorem total_card {k : ℕ} (hr : 1 ≤ r) (he : r * k = e + 1) :
    (r - 1) * (e + 1 + 1) + 1 = r * ((r - 1) * k + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [← he, Nat.add_sub_cancel]
  ring

/-! ### Extension to the simplex -/

/-- A half-space map on the `(m - 1)`-skeleton, `s ≤ m`, extends to a half-space map on the simplex.
The paper cones over the boundary of each face; here the extension theorem of Tietze is used, and
the distance from the skeleton is added to the height. -/
theorem IsHalfSpaceMap.exists_extension (hs : s ≤ m) (hm : 1 ≤ m)
    {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} (hf : IsHalfSpaceMap r s (skelCard N m) f) :
    ∃ F : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ, IsHalfSpaceMap r s (Cx.full N) F ∧
      Set.EqOn F f (skelCard N m).space := by
  set K := skelCard N m
  have hK : IsClosed K.space := K.isClosed_space
  have hKne : K.space.Nonempty := ⟨vertex 0, mem_space_skelCard.2
    ⟨vertex_mem_Simplex 0, by rw [supp_vertex]; simpa using hm⟩⟩
  obtain ⟨G, hG, hGf⟩ := exists_continuous_extension hK hf.continuousOn
  let F : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ := fun p j =>
    if j = Fin.last e then max (G p j) 0 + Metric.infDist p K.space else G p j
  have hF : Continuous F := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = Fin.last e
    · simp only [F, hj, ite_true]
      exact (((continuous_apply _).comp hG).max continuous_const).add
        (Metric.continuous_infDist_pt _)
    · simp only [F, hj, ite_false]
      exact (continuous_apply _).comp hG
  have hFf : Set.EqOn F f K.space := fun p hp => by
    funext j
    by_cases hj : j = Fin.last e
    · have h0 : 0 ≤ f p (Fin.last e) := by
        rcases le_or_gt #(supp p) s with h | h
        · exact (hf.height_eq_zero p hp h).ge
        · exact (hf.height_pos p hp h).le
      simp only [F, hj, ite_true, hGf hp, Metric.infDist_zero_of_mem hp, add_zero, max_eq_left h0]
    · simp only [F, hj, ite_false, hGf hp]
  have hmem : ∀ p ∈ (Cx.full N).space, #(supp p) ≤ m → p ∈ K.space := fun p hp h =>
    mem_space_skelCard.2 ⟨by rwa [Cx.full_space] at hp, h⟩
  refine ⟨F, ⟨hF.continuousOn, fun p hp h => ?_, fun p hp h => ?_, fun τ hτ hd => ?_⟩, hFf⟩
  · have hpK := hmem p hp (h.trans hs)
    rw [hFf hpK]
    exact hf.height_eq_zero p hpK h
  · by_cases hpK : p ∈ K.space
    · rw [hFf hpK]
      exact hf.height_pos p hpK h
    · have := (hK.notMem_iff_infDist_pos hKne).1 hpK
      simp only [F, ite_true]
      exact add_pos_of_nonneg_of_pos (le_max_right _ _) this
  · rw [← hf.interPts_eq_empty τ hτ hd]
    have hτK : ∀ i, ∀ p ∈ TopComb.face (τ i), F p = f p := fun i p hp =>
      hFf (mem_space_skelCard.2 ⟨hp.1, (card_le_card hp.2).trans ((hτ i).trans hs)⟩)
    ext x
    refine and_congr_right fun hx => forall₂_congr fun i j => ?_
    rw [hτK i _ (hx i), hτK j _ (hx j)]

/-! ### Candidate centers -/

/-- Let `f` be a half-space map on the simplex with at least `r (s + 1)` vertices. Suppose that
every family `(C₁, …, C_r)` of pairwise disjoint sets with `|C_{i₀}| = s` and `|C_i| = s + 1` for
`i ≠ i₀`, type (B.3), has an outside vertex `v` such that the images of the faces of the balanced
tuple with `v` added to `C_{i₀}` have no common point. Then `f` has no universal center with
`r (s + 1) - 1` vertices. -/
theorem IsHalfSpaceMap.not_isUniversalCenter (hr : 0 < r) (hN : r * (s + 1) ≤ N + 1)
    {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} (hf : IsHalfSpaceMap r s (Cx.full N) f)
    (h : ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r),
      (Pairwise fun i j => Disjoint (C i) (C j)) → #(C i₀) = s → (∀ i ≠ i₀, #(C i) = s + 1) →
      ∃ v, (∀ i, v ∉ C i) ∧ interPts f (Function.update C i₀ (insert v (C i₀))) = ∅)
    {C : Fin r → Finset (Fin (N + 1))} (hC : ∑ i, #(C i) + 1 = r * (s + 1)) :
    ¬ IsUniversalCenter f C := by
  rintro ⟨hd, hcen⟩
  -- adding an outside vertex to a part keeps the parts disjoint
  have key : ∀ v, (∀ i, v ∉ C i) → ∃ j, IsTuple (s + 1) (Function.update C j (insert v (C j))) ∧
      (interPts f (Function.update C j (insert v (C j)))).Nonempty := by
    intro v hv
    obtain ⟨j, hj⟩ := hcen v hv
    have hset : ∀ i, (if i = j then insert v (C i : Set (Fin (N + 1))) else C i) =
        ((Function.update C j (insert v (C j)) i : Finset (Fin (N + 1))) :
          Set (Fin (N + 1))) := fun i => by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp only [hset] at hj
    have hne := (nonempty_iInter_image_iff hr).1 hj
    refine ⟨j, hf.isTuple_of_nonempty_interPts (fun i => ?_) (fun i l hil => ?_) ?_ hne, hne⟩
    · obtain ⟨x, hx, -⟩ := hne
      exact (supp_nonempty_of_mem_Simplex (hx i).1).mono (hx i).2
    · change Disjoint _ _
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self, Function.update_of_ne hil.symm, disjoint_insert_left]
        exact ⟨hv l, hd hil⟩
      · by_cases hl : l = j
        · subst hl
          rw [Function.update_self, Function.update_of_ne hil, disjoint_insert_right]
          exact ⟨hv i, hd hil⟩
        · rw [Function.update_of_ne hi, Function.update_of_ne hl]
          exact hd hil
    · rw [← hC, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j),
        Function.update_self, card_insert_of_notMem (hv j),
        sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
      ring
  -- there is an outside vertex, so the center is of type (21)
  obtain ⟨v, hv⟩ : ∃ v, ∀ i, v ∉ C i := by
    by_contra! hcon
    have h1 : #(univ.biUnion C) = ∑ i, #(C i) := card_biUnion fun i _ j _ hij => hd hij
    rw [eq_univ_iff_forall.2 fun v => mem_biUnion.2 (by simpa using hcon v), card_univ,
      Fintype.card_fin] at h1
    omega
  obtain ⟨j, hj, -⟩ := key v hv
  have hCj : #(C j) = s := by
    have := hj.1 j
    rw [Function.update_self, card_insert_of_notMem (hv j)] at this
    omega
  have hCi : ∀ i ≠ j, #(C i) = s + 1 := fun i hi => by
    have := hj.1 i
    rwa [Function.update_of_ne hi] at this
  -- the vertex `w` can only be added to the short part
  obtain ⟨w, hw, hempty⟩ := h C j hd hCj hCi
  obtain ⟨l, hl, hne⟩ := key w hw
  obtain rfl : l = j := by
    by_contra hlj
    have := hl.1 j
    rw [Function.update_of_ne (Ne.symm hlj)] at this
    omega
  rw [hempty] at hne
  exact Set.not_nonempty_empty hne

end TopComb.TolerantTverberg.Dimension

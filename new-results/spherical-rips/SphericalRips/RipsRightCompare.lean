import SphericalRips.RipsRightLift
import SphericalRips.RipsRightMix

/-!
# The comparison lemma for non-merging law spaces

Manuscript, Lemma `lem:compare`: *let `t < r` and let `K ⊂ B_m(t)` be compact of CW type such
that every inclusion `K ↪ B_N(b)`, `N ≥ m`, `t ≤ b < r`, is a homotopy equivalence. Then a map
`J : K → Z_r` obtained from Lemma `lem:approx` is a homotopy equivalence.*

This module proves the lemma with the non-merging law spaces `B'_N(b)` (which carry the
homotopy equivalences produced by the descent, the attachment and the passage right of a
critical bound) in place of the merged spaces `B_N(b)`; it is the bridge between those
statements and the zero slice `Z_r` of Theorem `thm:join`. Here `K = B'_m(t)` and the hypothesis
asks for homotopy equivalences `K ≃ B'_N(b)` preserving the (non-merged) law of every point, for
instance the level and label inclusions.

The proof follows the manuscript. `J` approximates the merged laws (module `RipsRightMerge`) by
`lem:approx`. A compact subset of `Z_r` lies in a finite part `A`, which lifts to `B'_N(b)`
(module `RipsRightLift`); this gives `g : A → K`. The composite `g ∘ J` is homotopic to the
identity by the straight segments of non-merging laws (module `RipsRightMix`), and `J ∘ g` to the
inclusion by `lem:approx` and straight segments in `Z_r`. Whitehead's theorem applies because
`Z_r` and `K` have CW type.

* `bLaw_compare`: the lemma;
* `exists_mk_supp`: representatives whose labels are all support points.
-/

noncomputable section

open Set Finset Topology Real TopComb TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.Law

open JoinDec

variable {n : ℕ}

/-! ## Representatives on the support -/

/-- The index of a label of positive weight, or a fixed one. -/
def supIdx {N : ℕ} (p : Fin N → ℝ) (j₀ : Fin N) (i : Fin N) : Fin N :=
  if p i ≠ 0 then i else j₀

theorem supIdx_weight {N : ℕ} {p : Fin N → ℝ} {j₀ : Fin N} (hj₀ : p j₀ ≠ 0) (i : Fin N) :
    p (supIdx p j₀ i) ≠ 0 := by
  unfold supIdx; split_ifs with h
  · exact h
  · exact hj₀

theorem exists_mk_supp {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (q : BLaw (n + 1) N β fun _ => True) :
    ∃ z : BalLab (n + 1) N β (fun _ => True), BLaw.mk z = q ∧
      ∀ i, ∃ j, z.1.2 j ≠ 0 ∧ z.1.1 i = z.1.1 j := by
  classical
  induction q using BLaw.ind with
  | h z =>
  obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ (Finset.univ : Finset (Fin N)), z.1.2 j ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := z.1.2) ?_
    rw [z.2.2.2.2.2.1]; exact one_ne_zero
  set ix := supIdx z.1.2 j₀
  have hterm : ∀ (M : Type) [AddCommMonoid M] (F : Eu (n + 1) → ℝ → M),
      (∀ x, F x 0 = 0) → ∀ i, F (z.1.1 (ix i)) (z.1.2 i) = F (z.1.1 i) (z.1.2 i) := by
    intro M _ F hF i
    simp only [ix, supIdx]
    split_ifs with h
    · rfl
    · push Not at h; rw [h, hF, hF]
  have hmem : ((fun i => z.1.1 (ix i)), z.1.2) ∈ balLab (n + 1) N β fun _ => True := by
    refine ⟨⟨fun i => z.2.1.1 _, fun i j _ => ?_⟩, trivial, z.2.2.2.1, z.2.2.2.2.1,
      z.2.2.2.2.2.1, ?_⟩
    · show -β ≤ ⟪z.1.1 (ix i), z.1.1 (ix j)⟫
      by_cases h : ix i = ix j
      · rw [h, real_inner_self_eq_norm_sq, z.2.1.1, one_pow]; linarith
      · exact z.2.1.2 _ _ h
    · have := z.2.2.2.2.2.2
      rw [← this]
      exact Finset.sum_congr rfl fun i _ =>
        hterm (Eu (n + 1)) (fun x t => t • x) (fun _ => zero_smul _ _) i
  refine ⟨⟨_, hmem⟩, BLaw.mk_eq_mk_iff.mpr (lawKey_eq_of_lawFun_eq fun f => ?_), fun i => ?_⟩
  · exact Finset.sum_congr rfl fun i _ =>
      hterm ℝ (fun x t => t * f (x, t)) (fun _ => zero_mul _) i
  · refine ⟨ix i, supIdx_weight hj₀ i, ?_⟩
    change z.1.1 (ix i) = z.1.1 (ix (ix i))
    have : ix (ix i) = ix i := by
      have hw := supIdx_weight hj₀ i
      change supIdx z.1.2 j₀ (ix i) = ix i
      unfold supIdx
      split_ifs with h
      · rfl
      · exact absurd hw h
    rw [this]

/-! ## Keys across label counts -/

theorem lawKey_eq_of_lawFun_eq_card {m N N' : ℕ} {z : (Fin N → Eu m) × (Fin N → ℝ)}
    {z' : (Fin N' → Eu m) × (Fin N' → ℝ)}
    (h : ∀ f : C(Eu m × ℝ, ℝ),
      ∑ i, z.2 i * f (z.1 i, z.2 i) = ∑ i, z'.2 i * f (z'.1 i, z'.2 i)) :
    lawKey z = lawKey z' := by
  refine multiset_eq_of_sum_eq (fun a ha => ?_) (fun a ha => ?_) fun f => ?_
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · rw [← sum_eq_lawKey, ← sum_eq_lawKey]; exact h f

theorem mergeB_eq_of_key_eq {N N' : ℕ} {α α' : ℝ} {q : BLaw (n + 1) N α fun _ => True}
    {q' : BLaw (n + 1) N' α' fun _ => True} (h : q.key = q'.key) : mergeB q = mergeB q' := by
  induction q using BLaw.ind with
  | h z =>
  induction q' using BLaw.ind with
  | h z' => exact mergeLab_eq_of_lawKey_eq h

variable {D : Set (GeoSphere n)} {r : ℝ} {h0 : 0 < r}

theorem key_liftA (V : Finset D) {b : ℝ} (hb : b ≤ π)
    (hV : ∀ x ∈ V, ∀ y ∈ V, dist (x : GeoSphere n) y < r → dist (x : GeoSphere n) y ≤ b)
    {L L' : ℕ} (hL : V.card ≤ L) (hL' : V.card ≤ L') (z : finPart (h0 := h0) V) :
    (liftA V hb hV L hL z).key = (liftA V hb hV L' hL' z).key :=
  lawKey_eq_of_lawFun_eq_card fun f => by
    change ∑ i, (faceLab hb _ _ _ L _ z.1 subset_rfl).1.2 i * _ =
      ∑ i, (faceLab hb _ _ _ L' _ z.1 subset_rfl).1.2 i * _
    rw [faceLab_sum, faceLab_sum]

theorem inner_ge_of_dist_le {x y : GeoSphere n} {b : ℝ} (hb : b ≤ π) (h : dist x y ≤ b) :
    -(-cos b) ≤ ⟪Eg x, Eg y⟫ := by
  rw [neg_neg]
  rw [dist_eq_arccos_Eg] at h
  have hab := abs_real_inner_le_norm (Eg x) (Eg y)
  rw [norm_Eg, norm_Eg, mul_one] at hab
  calc cos b ≤ cos (arccos ⟪Eg x, Eg y⟫) :=
        cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hb h
    _ = _ := cos_arccos (abs_le.mp hab).1 (abs_le.mp hab).2

/-! ## Straight segments from lifted approximations -/

/-- **The lift of an approximation is homotopic to the law.** If `J : K → Z_r` takes values in
the finite part over `V` and moves every support point of the merged law of `k` by at most `a`,
with `t + a ≤ b'`, then the lift of `J` to `B'_{|V|+m}(b')` is homotopic to every map
`F : K → B'_{|V|+m}(b')` preserving laws, by straight segments of non-merging laws. -/
theorem lift_comp_homotopic {t b' a : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) {m : ℕ}
    (hαt : BandParam (n + 1) (-cos t)) (hαb' : BandParam (n + 1) (-cos b')) (hb'π : b' ≤ π)
    {V : Finset D}
    (hVb' : ∀ x ∈ V, ∀ y ∈ V, dist (x : GeoSphere n) y < r → dist (x : GeoSphere n) y ≤ b')
    (J : C(BLaw (n + 1) m (-cos t) (fun _ => True), zSlice D r h0))
    (hfA : ∀ k, J k ∈ finPart (h0 := h0) V)
    (hnear : ∀ k, ∀ d ∈ (J k).1.1.support, ∃ x ∈ (mergeB k).weights.support,
      dist (d : GeoSphere n) x ≤ a) (hta : t + a ≤ b') (htb' : t ≤ b')
    (F : C(BLaw (n + 1) m (-cos t) (fun _ => True),
      BLaw (n + 1) (V.card + m) (-cos b') fun _ => True)) (hF : ∀ k, (F k).key = k.key) :
    ((liftA V hb'π hVb' (V.card + m) (by omega)).comp (JoinDec.codR J _ hfA)).Homotopic F := by
  classical
  have hht : -cos t ≤ -cos b' := neg_le_neg (cos_le_cos_of_nonneg_of_le_pi ht0 hb'π htb')
  let Λ₁ : C(finPart (h0 := h0) V, BLaw (n + 1) V.card (-cos b') fun _ => True) :=
    liftA V hb'π hVb' V.card le_rfl
  have hmem : ∀ (u : I) (k : BLaw (n + 1) m (-cos t) fun _ => True),
      (u, Λ₁ ⟨J k, hfA k⟩, k) ∈ mixDom (n + 1) V.card m (-cos b') (-cos t) (-cos b') := by
    intro u k
    obtain ⟨z, hz, hsupp⟩ := exists_mk_supp hαt.1 k
    set zf := faceLab hb'π (J k).1.1.support (support_mem _ (J k).1).1
      (support_face_le V hVb' (J k) (hfA k)) V.card (card_le_card (hfA k)) (J k) subset_rfl
    have e1 : (u, Λ₁ ⟨J k, hfA k⟩, k) = (u, BLaw.mk zf, BLaw.mk z) := by
      rw [hz]; rfl
    rw [e1]
    refine mem_mixDom fun i j => ?_
    obtain ⟨j', hj', hjj'⟩ := hsupp j
    have hsj : geoUnit (z.1.1 j') (z.2.1.1 j') ∈ (mergeB k).weights.support := by
      rw [← hz]
      exact mem_support_mergeLab.mpr ⟨j', hj', rfl⟩
    set d := facePt (J k).1.1.support (support_mem _ (J k).1).1 V.card i
    have hd : d ∈ (J k).1.1.support := by
      simp only [d, facePt]; split_ifs <;> exact Subtype.mem _
    obtain ⟨x, hx, hdx⟩ := hnear k d hd
    have hxy := (mergeB_mem_lawSpace ht0 htπ k).2.2 x hx _ hsj
    have hdist : dist (d : GeoSphere n) (geoUnit (z.1.1 j') (z.2.1.1 j')) ≤ b' := by
      have := dist_triangle (d : GeoSphere n) x (geoUnit (z.1.1 j') (z.2.1.1 j'))
      linarith
    have := inner_ge_of_dist_le hb'π hdist
    change -(-cos b') ≤ ⟪Eg (d : GeoSphere n), z.1.1 j⟫
    rw [hjj']
    exact this
  let mixIn : C(I × (BLaw (n + 1) m (-cos t) fun _ => True),
      mixDom (n + 1) V.card m (-cos b') (-cos t) (-cos b')) :=
    ⟨fun q => ⟨(q.1, Λ₁ ⟨J q.2, hfA q.2⟩, q.2), hmem q.1 q.2⟩, by
      refine Continuous.subtype_mk (continuous_fst.prodMk
        ((Λ₁.continuous.comp ((J.continuous.comp continuous_snd).subtype_mk _)).prodMk
          continuous_snd)) _⟩
  have hend0 : ∀ k, (mixB hαb' hαt le_rfl hht).comp mixIn (0, k) =
      liftA V hb'π hVb' (V.card + m) (by omega) ⟨J k, hfA k⟩ := fun k => by
    refine BLaw.eq_of_key_eq ?_
    rw [ContinuousMap.comp_apply, key_mixB_zero hαb' hαt le_rfl hht _ rfl]
    exact key_liftA V hb'π hVb' le_rfl (by omega) ⟨J k, hfA k⟩
  have hend1 : ∀ k, (mixB hαb' hαt le_rfl hht).comp mixIn (1, k) = F k := fun k => by
    refine BLaw.eq_of_key_eq ?_
    rw [ContinuousMap.comp_apply, key_mixB_one hαb' hαt le_rfl hht _ rfl, hF]
    rfl
  exact ⟨⟨(mixB hαb' hαt le_rfl hht).comp mixIn, hend0, hend1⟩⟩

theorem homotopic_comp_rightInv {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] (A' : C(Y, Z)) (e : X ≃ₕ Y) (Λ : C(W, Y)) :
    ((A'.comp e.toFun).comp (e.invFun.comp Λ)).Homotopic (A'.comp Λ) := by
  have h := (ContinuousMap.Homotopic.refl A').comp
    ((e.right_inv).comp (ContinuousMap.Homotopic.refl Λ))
  simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using h

/-- **The approximation of the lift is homotopic to the inclusion** (second half of the proof of
`lem:compare`). -/
theorem approx_lift_homotopic (hD : IsGenPos D) {t b' ε₀ : ℝ} (ht0 : 0 ≤ t) (htr : t < r)
    (hrπ : r ≤ π) {m : ℕ} (hαb' : BandParam (n + 1) (-cos b')) (hb'r : b' < r) (hb'π : b' ≤ π)
    {V WJ : Finset D}
    (hVb' : ∀ x ∈ V, ∀ y ∈ V, dist (x : GeoSphere n) y < r → dist (x : GeoSphere n) y ≤ b')
    (hε₀pos : 0 < ε₀) (hε₀e : 8 * ε₀ = r - t) (htb' : t + 4 * ε₀ ≤ b')
    (J : C(BLaw (n + 1) m (-cos t) (fun _ => True), zSlice D r h0))
    (hJ : ∀ k, (J k).1.1.support ⊆ WJ ∧ ∀ d ∈ (J k).1.1.support,
      ∃ x ∈ (mergeB k).weights.support, dist (d : GeoSphere n) x < 2 * ε₀)
    (e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ
      (BLaw (n + 1) (V.card + m) (-cos b') fun _ => True))
    (he : ∀ k, (e.toFun k).key = k.key) :
    (J.comp (e.invFun.comp (liftA V hb'π hVb' (V.card + m) (by omega)))).Homotopic
      ⟨Subtype.val, continuous_subtype_val⟩ := by
  classical
  let Λ : C(finPart (h0 := h0) V, BLaw (n + 1) (V.card + m) (-cos b') fun _ => True) :=
    liftA V hb'π hVb' (V.card + m) (by omega)
  let incl : C(finPart (h0 := h0) V, zSlice D r h0) := ⟨Subtype.val, continuous_subtype_val⟩
  set ε₁ := (r - b') / 8 with hε₁
  have hε₁pos : 0 < ε₁ := by rw [hε₁]; linarith
  have hε₁ε₀ : 2 * ε₁ ≤ ε₀ := by rw [hε₁]; linarith
  have : CompactSpace (BLaw (n + 1) (V.card + m) (-cos b') fun _ => True) :=
    compactSpace_bLaw hαb' (cClosed_true _ hαb')
  set Kc₂ := Set.range (mergeB : (BLaw (n + 1) (V.card + m) (-cos b') fun _ => True) → _)
  have : CompactSpace Kc₂ := isCompact_iff_compactSpace.mp (isCompact_range mergeB.continuous)
  have hKc₂ : ∀ y : Kc₂, y.1 ∈ lawSpace n (V.card + m) b' := by
    rintro ⟨_, q, rfl⟩; exact mergeB_mem_lawSpace (by linarith) hb'π q
  obtain ⟨A'', WA, hA''⟩ := lem_approx h0 hD.dense (s := b' + ε₁) hε₁pos
    (by rw [hε₁]; linarith) (Kc := Kc₂) ⟨Subtype.val, continuous_subtype_val⟩
    (fun y => (hKc₂ y).2.1) (fun y x hx y' hy' => ((hKc₂ y).2.2 x hx y' hy').trans_lt
      (by linarith))
  let toKc₂ : C(BLaw (n + 1) (V.card + m) (-cos b') (fun _ => True), Kc₂) :=
    ⟨fun q => ⟨mergeB q, q, rfl⟩, mergeB.continuous.subtype_mk _⟩
  set A' := A''.comp toKc₂
  have hA' : ∀ q, (A' q).1.1.support ⊆ WA ∧ ∀ d ∈ (A' q).1.1.support,
      ∃ x ∈ (mergeB q).weights.support, dist (d : GeoSphere n) x < 2 * ε₁ :=
    fun q => hA'' (toKc₂ q)
  have hlaw : ∀ k, mergeB (e.toFun k) = mergeB k := fun k => mergeB_eq_of_key_eq (he k)
  have hi : J.Homotopic (A'.comp e.toFun) := by
    refine zslice_homotopic J (A'.comp e.toFun) (WJ ∪ WA)
      (fun k => (hJ k).1.trans Finset.subset_union_left)
      (fun k => (hA' _).1.trans Finset.subset_union_right) fun k => ?_
    refine face_of_near h0 (S := ((mergeB k).weights.support : Set (GeoSphere n)))
      (a := 2 * ε₀) (c := t) ?_ (fun d hd => ?_)
      (fun x hx y hy => (mergeB_mem_lawSpace ht0 (htr.le.trans hrπ) k).2.2 x hx y hy)
      (by linarith)
    · exact ((vrD D r h0).isRelLowerSet_faces (support_mem _ (J k).1)).1
    · rcases Finset.mem_union.1 hd with hd | hd
      · exact (hJ k).2 d hd
      · obtain ⟨x, hx, hdx⟩ := (hA' (e.toFun k)).2 d hd
        rw [hlaw] at hx
        exact ⟨x, hx, by linarith⟩
  have hii : ((A'.comp e.toFun).comp (e.invFun.comp Λ)).Homotopic (A'.comp Λ) := by
    exact homotopic_comp_rightInv A' e Λ
  have hiii : (A'.comp Λ).Homotopic incl := by
    refine zslice_homotopic (A'.comp Λ) incl (WA ∪ V)
      (fun z => (hA' _).1.trans Finset.subset_union_left)
      (fun z => z.2.trans Finset.subset_union_right) fun z => ?_
    have hΛ : mergeB (Λ z) = lawOf z.1.1 := mergeB_liftA V hb'π hVb' _ _ z
    refine face_of_near h0 (S := ((lawOf z.1.1).weights.support : Set (GeoSphere n)))
      (a := 2 * ε₁) (c := b') ?_ (fun d hd => ?_) (fun x hx y hy => ?_)
      (by rw [hε₁]; linarith)
    · exact ((vrD D r h0).isRelLowerSet_faces (support_mem _ (A' (Λ z)).1)).1
    · rcases Finset.mem_union.1 hd with hd | hd
      · obtain ⟨x, hx, hdx⟩ := (hA' (Λ z)).2 d hd
        rw [hΛ] at hx
        exact ⟨x, hx, hdx⟩
      · exact ⟨d, mem_support_lawOf.2 ⟨d, hd, rfl⟩, by simpa using hε₁pos⟩
    · have h1 := (mergeB_mem_lawSpace (by linarith) hb'π (Λ z)).2.2
      rw [hΛ] at h1
      exact h1 x hx y hy
  exact (hi.comp (ContinuousMap.Homotopic.refl (e.invFun.comp Λ))).trans (hii.trans hiii)


/-! ## The lemma -/

/-- **Lemma `lem:compare` for non-merging law spaces, weak form** (no CW hypothesis). Let
`0 ≤ t < r ≤ π`, with every closed bound in `[t, r)` in the band, and suppose that for every
`N ≥ m` and `b ∈ [t, r)` there is a homotopy equivalence `B'_m(t) ≃ B'_N(b)` preserving the law of
every point. Then there is a map `J : B'_m(t) → Z_r` moving the support of each merged law by
less than `(r - t)/4` (from Lemma `lem:approx`), and it is a weak homotopy equivalence. -/
theorem bLaw_compare_weq (hD : IsGenPos D) {t : ℝ} (ht0 : 0 ≤ t) (htr : t < r) (hrπ : r ≤ π)
    {m : ℕ} (hband : ∀ b, t ≤ b → b < r → BandParam (n + 1) (-cos b))
    (hK : ∀ N, m ≤ N → ∀ b, t ≤ b → b < r →
      ∃ e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ (BLaw (n + 1) N (-cos b) fun _ => True),
        ∀ k, (e.toFun k).key = k.key) :
    ∃ J : C(BLaw (n + 1) m (-cos t) (fun _ => True), zSlice D r h0),
      (∀ k, ∀ d ∈ (J k).1.1.support, ∃ x ∈ (mergeB k).weights.support,
        dist (d : GeoSphere n) x < (r - t) / 4) ∧ J.IsWeakHomotopyEquivalence := by
  classical
  have hαt := hband t le_rfl htr
  have : CompactSpace (BLaw (n + 1) m (-cos t) fun _ => True) :=
    compactSpace_bLaw hαt (cClosed_true _ hαt)
  set Kc := Set.range (mergeB : (BLaw (n + 1) m (-cos t) fun _ => True) → _)
  have : CompactSpace Kc := isCompact_iff_compactSpace.mp (isCompact_range mergeB.continuous)
  have hKcL : ∀ y : Kc, y.1 ∈ lawSpace n m t := by
    rintro ⟨_, k, rfl⟩; exact mergeB_mem_lawSpace ht0 (htr.le.trans hrπ) k
  set ε₀ := (r - t) / 8 with hε₀
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; linarith
  obtain ⟨g₀, WJ, hg₀⟩ := lem_approx h0 hD.dense (s := t + ε₀) hε₀pos (by rw [hε₀]; linarith)
    (Kc := Kc) ⟨Subtype.val, continuous_subtype_val⟩ (fun y => (hKcL y).2.1)
    (fun y x hx x' hx' => ((hKcL y).2.2 x hx x' hx').trans_lt (by linarith))
  let toKc : C(BLaw (n + 1) m (-cos t) (fun _ => True), Kc) :=
    ⟨fun k => ⟨mergeB k, k, rfl⟩, mergeB.continuous.subtype_mk _⟩
  set J := g₀.comp toKc with hJdef
  have hJ : ∀ k, (J k).1.1.support ⊆ WJ ∧ ∀ d ∈ (J k).1.1.support,
      ∃ x ∈ (mergeB k).weights.support, dist (d : GeoSphere n) x < 2 * ε₀ :=
    fun k => hg₀ (toKc k)
  refine ⟨J, fun k d hd => ?_, ?_⟩
  · obtain ⟨x, hx, hdx⟩ := (hJ k).2 d hd
    exact ⟨x, hx, by rw [hε₀] at hdx; linarith⟩
  refine isWeakHomotopyEquivalence_of_approx J fun s hs => ?_
  obtain ⟨V₀, hV₀⟩ := exists_finset_support_subset_of_isCompact
    (hs.image (continuous_subtype_val : Continuous fun z : zSlice D r h0 => z.1))
  set V := V₀ ∪ WJ
  set A : Set (zSlice D r h0) := finPart (h0 := h0) V
  have hfA : ∀ k, J k ∈ A := fun k => (hJ k).1.trans Finset.subset_union_right
  have hsA : s ⊆ A := fun z hz => (hV₀ z.1 ⟨z, hz, rfl⟩).trans Finset.subset_union_left
  obtain ⟨b₀, hb₀r, hb₀⟩ := exists_face_bound (r := r) V
  set b' := max b₀ (t + 4 * ε₀)
  have hb'r : b' < r := max_lt hb₀r (by rw [hε₀]; linarith)
  have htb' : t + 4 * ε₀ ≤ b' := le_max_right _ _
  have hb'π : b' ≤ π := hb'r.le.trans hrπ
  have hαb' := hband b' (by linarith) hb'r
  have hVb' : ∀ x ∈ V, ∀ y ∈ V, dist (x : GeoSphere n) y < r → dist (x : GeoSphere n) y ≤ b' :=
    fun x hx y hy hxy => (hb₀ x hx y hy hxy).trans (le_max_left _ _)
  obtain ⟨e, he⟩ := hK (V.card + m) (by omega) b' (by linarith) hb'r
  let Λ : C(A, BLaw (n + 1) (V.card + m) (-cos b') fun _ => True) :=
    liftA V hb'π hVb' (V.card + m) (by omega)
  let Λ₁ : C(A, BLaw (n + 1) V.card (-cos b') fun _ => True) := liftA V hb'π hVb' V.card le_rfl
  let g : C(A, BLaw (n + 1) m (-cos t) fun _ => True) := e.invFun.comp Λ
  let incl : C(A, zSlice D r h0) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨A, hfA, hsA, g, ?_, ?_⟩
  · -- `g ∘ J ≃ id`, by straight segments of non-merging laws
    have hmix := lift_comp_homotopic ht0 (htr.le.trans hrπ) hαt hαb' hb'π hVb' J hfA
      (fun k d hd => by
        obtain ⟨x, hx, hdx⟩ := (hJ k).2 d hd
        exact ⟨x, hx, hdx.le⟩) (by linarith) (by linarith) e.toFun he
    exact ((ContinuousMap.Homotopic.refl e.invFun).comp hmix).trans e.left_inv
  · -- `J ∘ g ≃ (A ↪ Z_r)`
    exact approx_lift_homotopic hD ht0 htr hrπ hαb' hb'r hb'π hVb' hε₀pos
      (by rw [hε₀]; ring) htb' J hJ e he

/-- **Lemma `lem:compare` for non-merging law spaces.** Under the hypotheses of
`bLaw_compare_weq`, if moreover `B'_m(t)` has CW type, the map `J : B'_m(t) → Z_r` is a homotopy
equivalence. -/
theorem bLaw_compare (hD : IsGenPos D) {t : ℝ} (ht0 : 0 ≤ t) (htr : t < r) (hrπ : r ≤ π)
    {m : ℕ} (hband : ∀ b, t ≤ b → b < r → BandParam (n + 1) (-cos b))
    [TauCeti.CWType (BLaw (n + 1) m (-cos t) fun _ => True)]
    (hK : ∀ N, m ≤ N → ∀ b, t ≤ b → b < r →
      ∃ e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ (BLaw (n + 1) N (-cos b) fun _ => True),
        ∀ k, (e.toFun k).key = k.key) :
    ∃ J : C(BLaw (n + 1) m (-cos t) (fun _ => True), zSlice D r h0),
      (∀ k, ∀ d ∈ (J k).1.1.support, ∃ x ∈ (mergeB k).weights.support,
        dist (d : GeoSphere n) x < (r - t) / 4) ∧
      ∃ e : (BLaw (n + 1) m (-cos t) fun _ => True) ≃ₕ zSlice D r h0, e.toFun = J := by
  obtain ⟨J, hJ, hw⟩ := bLaw_compare_weq (h0 := h0) hD ht0 htr hrπ hband hK
  have := cwType_zSlice hD h0
  exact ⟨J, hJ, hw.homotopyEquiv, rfl⟩

end SphericalRips.Law

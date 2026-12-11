module

public import TopComb.MW.Global.Ball.Lemma
public import TopComb.PLApprox.StrongM

@[expose] public section

/-!
# Injectivity on the disks for generic interpolations (Ball package, (b6))

`TopComb.MW.exists_ballLemma_injOn` needs `f` injective near each `r`-fold point on its closed face.
Here this is derived for the generic PL interpolations `interp m Y` of PLApprox
(`exists_ballLemma_interp`), from the triangulation-level general position of `dimLE_pieceM`.

* `exists_nhds_injOn_of_affine` (abstract): let `x` be a point of a face `σ'`, `G ⊆ σ'` affinely
  independent, and suppose every `a ∈ σ'` near `x` lies in a convex set containing `G` on which
  `f` is affine. If `f(a) = f(b)` for `a ≠ b` near `x` in `σ'`, the pairs
  `((1 - u) a + u p, (1 - u) b + u p)`, `p ∈ conv G`, `0 ≤ u ≤ 1/2`, are double points of `f` on
  `σ'`; they contain a simplex with `#G + 1` vertices, so strong general position forces
  `#G ≤ 2 dim σ' - d`. Hence `f` is injective near `x` on `σ'` once `#G > 2 dim σ' - d`.
* For `interp m Y`, take `G` = the carrier of `x` (its Kuhn-simplex vertices of positive weight);
  the Kuhn simplex of a nearby point contains both. For an `r`-fold point `x` the carriers satisfy
  `∑ⱼ #Aⱼ ≥ (r - 1)(d + 1) + 1` (`card_carrierL_coin`, from `finrank_solSp_le`), which with
  `#Aⱼ ≤ k + 1` and `rd ≥ (r + 1)k + 3` gives `#Aᵢ > 2k - d`.
-/

noncomputable section

open Set Finset Filter Topology Module TopComb TopComb.RegNbhd

namespace TopComb.MW

variable {N d r : ℕ}

/-- **Local injectivity from local affine structure and strong general position.** -/
theorem exists_nhds_injOn_of_affine {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hgp : IsStrongGP K f) {σ' : Finset (Fin (N + 1))} (hσ' : σ' ∈ K.faces)
    {G : Finset (Fin (N + 1) → ℝ)} (hGi : AffineIndependent ℝ ((↑) : G → Fin (N + 1) → ℝ))
    (hGf : (G : Set (Fin (N + 1) → ℝ)) ⊆ face σ') {x : Fin (N + 1) → ℝ}
    (hloc : ∀ᶠ a in 𝓝 x, a ∈ face σ' → ∃ τ : Set (Fin (N + 1) → ℝ), Convex ℝ τ ∧ a ∈ τ ∧
      (G : Set (Fin (N + 1) → ℝ)) ⊆ τ ∧ ∃ g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), EqOn f g τ)
    (hcard : 2 * ((#σ' : ℤ) - 1) - d < #G) :
    ∃ U ∈ 𝓝 x, InjOn f (U ∩ face σ') := by
  classical
  refine ⟨_, hloc, ?_⟩
  rintro a ⟨ha, haf⟩ b ⟨hb, hbf⟩ hab
  by_contra hne
  obtain ⟨τ, hτc, haτ, hGτ, g, hg⟩ := ha haf
  obtain ⟨τ', hτc', hbτ', hGτ', g', hg'⟩ := hb hbf
  -- the double points `((1 - u) a + u p, (1 - u) b + u p)`
  have hdouble : ∀ p ∈ convexHull ℝ (G : Set (Fin (N + 1) → ℝ)), ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      ![AffineMap.lineMap a p u, AffineMap.lineMap b p u] ∈ coinSet f ![σ', σ'] := by
    intro p hp u hu
    have hpf : p ∈ face σ' := convexHull_min hGf (PLApprox.convex_face σ') hp
    have hpτ : p ∈ τ := convexHull_min hGτ hτc hp
    have hpτ' : p ∈ τ' := convexHull_min hGτ' hτc' hp
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
    have hseg : ∀ {S : Set (Fin (N + 1) → ℝ)}, Convex ℝ S → ∀ {y : Fin (N + 1) → ℝ}, y ∈ S → p ∈ S →
        AffineMap.lineMap y p u ∈ S := fun hS _ hy hpS =>
      hS.segment_subset hy hpS (by rw [segment_eq_image_lineMap]; exact ⟨u, hu1, rfl⟩)
    refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
    · fin_cases j
      · exact hseg (PLApprox.convex_face σ') haf hpf
      · exact hseg (PLApprox.convex_face σ') hbf hpf
    · have hne' : AffineMap.lineMap a p u ≠ AffineMap.lineMap b p u := by
        intro h
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, add_left_inj] at h
        have h1u : (1 - u) ≠ 0 := by linarith [hu.2]
        exact hne (smul_right_injective _ h1u h)
      fin_cases i <;> fin_cases j <;> simp_all
    · have e : ∀ {S : Set (Fin (N + 1) → ℝ)} {h : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)},
          Convex ℝ S → EqOn f h S → ∀ {y : Fin (N + 1) → ℝ}, y ∈ S → p ∈ S →
          f (AffineMap.lineMap y p u) = AffineMap.lineMap (f y) (f p) u := by
        intro S h hS hh y hy hpS
        rw [hh (hseg hS hy hpS), hh hy, hh hpS, AffineMap.apply_lineMap]
      have hfa := e hτc hg haτ hpτ
      have hfb := e hτc' hg' hbτ' hpτ'
      fin_cases i <;> fin_cases j <;> simp [hfa, hfb, hab]
  -- a simplex with `#G + 1` vertices inside the double points
  let δ : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin 2 → Fin (N + 1) → ℝ) := LinearMap.pi fun _ => LinearMap.id
  have hδ : Function.Injective δ := fun y y' h => congrFun h 0
  let p₀ : Fin 2 → Fin (N + 1) → ℝ := ![a, b]
  let H : (Fin 2 → Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin 2 → Fin (N + 1) → ℝ) :=
    AffineMap.homothety p₀ (1 / 2 : ℝ)
  have hH : Function.Injective H := by
    intro y y' h
    simp only [H, AffineMap.homothety_apply, vadd_eq_add, add_left_inj] at h
    have := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h
    simpa using this
  have hspan : p₀ ∉ affineSpan ℝ ((G.image δ : Finset _) : Set (Fin 2 → Fin (N + 1) → ℝ)) := by
    intro hmem
    have hle : affineSpan ℝ ((G.image δ : Finset _) : Set (Fin 2 → Fin (N + 1) → ℝ)) ≤
        (LinearMap.range δ).toAffineSubspace := by
      refine affineSpan_le.2 fun y hy => ?_
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
      exact LinearMap.mem_range_self δ z
    obtain ⟨z, hz⟩ := (hle hmem : p₀ ∈ LinearMap.range δ)
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp [δ, p₀] at h0 h1
    exact hne (h0.symm.trans h1)
  have hind₀ : AffineIndependent ℝ ((↑) : ↥(insert p₀ (G.image δ)) → Fin 2 → Fin (N + 1) → ℝ) :=
    affineIndependent_insert (affineIndependent_image_of_injOn hGi δ.toAffineMap
      hδ.injOn) hspan
  set s := (insert p₀ (G.image δ)).image H
  have hind : AffineIndependent ℝ ((↑) : s → Fin 2 → Fin (N + 1) → ℝ) :=
    affineIndependent_image_of_injOn hind₀ H hH.injOn
  have hp₀ : p₀ ∉ G.image δ := fun h => hspan (subset_affineSpan ℝ _ h)
  have hcs : #s = #G + 1 := by
    rw [Finset.card_image_of_injective _ hH, Finset.card_insert_of_notMem hp₀,
      Finset.card_image_of_injective _ hδ]
  have hsub : convexHull ℝ (s : Set (Fin 2 → Fin (N + 1) → ℝ)) ⊆ coinSet f ![σ', σ'] := by
    rw [Finset.coe_image, ← AffineMap.image_convexHull, Finset.coe_insert, Finset.coe_image,
      convexHull_insert_eq]
    rintro _ ⟨w, hw, rfl⟩
    have hδc : convexHull ℝ (δ '' (G : Set (Fin (N + 1) → ℝ))) =
        δ '' convexHull ℝ (G : Set (Fin (N + 1) → ℝ)) :=
      (LinearMap.image_convexHull δ _).symm
    rcases hw with rfl | ⟨q, hq, t, ht, rfl⟩
    · have hH0 : H p₀ = p₀ := by simp [H]
      rw [hH0]
      refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
      · fin_cases j <;> simpa [p₀]
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (by simpa [p₀] using hij) hne
        · exact absurd (by simpa [p₀] using hij.symm) hne
        · rfl
      · fin_cases i <;> fin_cases j <;> simp [p₀, hab]
    · rw [hδc] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have := hdouble p hp (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      convert this using 1
      have hH' : H (AffineMap.lineMap p₀ (δ p) t) = p₀ + (t / 2) • (δ p - p₀) := by
        change (1 / 2 : ℝ) • (AffineMap.lineMap p₀ (δ p) t - p₀) + p₀ = _
        rw [AffineMap.lineMap_apply_module]; module
      rw [hH']
      funext j
      fin_cases j
      · change a + (t / 2) • (p - a) = AffineMap.lineMap a p (t / 2)
        rw [AffineMap.lineMap_apply_module]; module
      · change b + (t / 2) • (p - b) = AffineMap.lineMap b p (t / 2)
        rw [AffineMap.lineMap_apply_module]; module
  have hdim := hgp 2 ![σ', σ'] le_rfl fun j => by fin_cases j <;> simpa
  have := DimLE.card_le hdim hind (by rw [← Finset.card_pos, hcs]; omega) hsub
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_ofNat] at this
  rw [hcs] at this
  push_cast at this
  linarith

namespace PLApproxExt

open PLApprox

variable {m : ℕ}

/-- **Carriers of a multiple point are large**: for a coincident `k`-tuple (`k ≥ 1`) of a
generic transverse interpolation, the carriers satisfy `∑ⱼ #Aⱼ ≥ (k - 1)(d + 1) + 1`. This is the
carrier-level form of `PLApprox.dimLE_pieceM` (nonemptiness of the piece). -/
theorem card_carrierL_coin (hm : 0 < m) {r' : ℕ} (hr' : 2 ≤ r') {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r' m) (hT : TransverseAt (Lat N m) Y) {k : ℕ} (hk : 0 < k)
    {ρ : Fin k → Finset (Fin (N + 1))} {z : Fin k → Fin (N + 1) → ℝ}
    (hz : z ∈ coinSet (interp m Y) ρ) :
    ((k : ℤ) - 1) * (d + 1) + 1 ≤ ∑ j, (#(carrierL m (z j)) : ℤ) := by
  classical
  obtain ⟨hface, hinj, hcoin⟩ := hz
  have hS : ∀ j, z j ∈ Simplex N := fun j => (hface j).1
  set A : Fin k → Finset (Fin N → ℤ) := fun j => carrierL m (z j)
  have hW := finrank_solSp_le (A := A) hm hr' hY hT (fun j => carrierL_subset_Lat _) hS
    (fun _ => rfl) hinj hcoin ⟨0, hk⟩
  have h0 : crdM m A z ∈ solSp A Y := crdM_mem_solSp hm Y hS (fun _ => rfl) hcoin
  have hpos : 0 < finrank ℝ (solSp A Y) := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [Submodule.finrank_eq_zero] at h
    rw [h, Submodule.mem_bot] at h0
    have := wt_crdM (A := A) hm hS (fun _ => rfl) ⟨0, hk⟩
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have : (1 : ℤ) ≤ finrank ℝ (solSp A Y) := by exact_mod_cast hpos
  linarith

/-- **Local injectivity of generic interpolations at multiple points.** For `interp m Y`
with `Y` generic and transverse, all faces of dimension `≤ k` and `rd ≥ (r + 1) k`, the map is
injective near every `r`-fold point on its closed face. -/
theorem exists_nhds_injOn_interp (hm : 0 < m) {r' : ℕ} (hr' : 2 ≤ r')
    {Y : (Fin N → ℤ) → Fin d → ℝ} (hY : Y ∈ Gen N d r' m) (hT : TransverseAt (Lat N m) Y)
    (hr : 1 ≤ r) {K : Cx N} {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1)
    (hrange : (r + 1) * k ≤ r * d) {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : ∀ i, σ i ∈ K.faces) :
    ∀ x ∈ coinSet (interp m Y) σ, ∀ i, ∃ U ∈ 𝓝 (x i), InjOn (interp m Y) (U ∩ face (σ i)) := by
  classical
  intro x hx i
  have hxf : ∀ j, x j ∈ face (σ j) := hx.1
  refine exists_nhds_injOn_of_affine (isStrongGP_interp hm hr' K hY hT) (hσ i)
    (G := carrier m (x i)) (affineIndependent_carrier hm _) ?_ ?_ ?_
  · intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    exact pt_mem_face_of_carrierL hm (hxf i) hb
  · -- nearby points: their Kuhn simplex contains them and the carrier of `x i`
    have hO : IsOpen {a : Fin (N + 1) → ℝ | ∀ b ∈ carrierL m (x i), 0 < ψ m b a} := by
      simp only [ofPred_forall]
      exact isOpen_biInter_finset fun b _ => isOpen_lt continuous_const (continuous_ψ m b)
    refine Filter.mem_of_superset (hO.mem_nhds fun b hb => (Finset.mem_filter.1 hb).2) ?_
    intro a ha haf
    have hKS : ((carrier m a : Finset _) : Set (Fin (N + 1) → ℝ)) ⊆ KS m (kfl m a) (kperm m a) :=
      carrier_subset_KS hm a
    obtain ⟨g, hg⟩ := exists_affine_interp_KS m Y (kfl m a) (kperm m a)
    refine ⟨_, convex_KS m _ _, convexHull_min hKS (convex_KS m _ _)
      (mem_convexHull_carrier hm haf.1), fun p hp => hKS ?_, g, fun y hy => hg y hy⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, ha b hb⟩, rfl⟩
  · -- the count
    have hcI : #(carrier m (x i)) = #(carrierL m (x i)) :=
      Finset.card_image_of_injective _ (pt_injective hm)
    have hsum := card_carrierL_coin hm hr' hY hT (by omega : 0 < r) hx
    have hle : ∀ j, (#(carrierL m (x j)) : ℤ) ≤ k + 1 := fun j => by
      have := (card_carrierL_le hm (hxf j)).trans (hk _ (hσ j)); exact_mod_cast this
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (#(carrierL m (x j)) : ℤ))
      (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, (#(carrierL m (x j)) : ℤ) ≤ ((r : ℤ) - 1) * (k + 1) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hle j).trans_eq ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast [show 1 ≤ r from hr]; ring
    have hσi : (#(σ i) : ℤ) ≤ k + 1 := by exact_mod_cast hk _ (hσ i)
    have hrange' : ((r : ℤ) + 1) * k ≤ r * d := by exact_mod_cast hrange
    rw [hcI]
    nlinarith

end PLApproxExt

open PLApprox in
/-- **BallLemma♭ with (b6) for generic interpolations**: `exists_ballLemma_injOn` for
`f = interp m Y` with `Y` generic (`Gen N d r' m`) and transverse (`TransverseAt`), as produced
by `PLApprox.exists_transverse_interp`. The local injectivity hypothesis is discharged by
`PLApproxExt.exists_nhds_injOn_interp`; `IsPLOn` and strong general position come from
`isPLOn_interp` and `isStrongGP_interp`. -/
theorem exists_ballLemma_interp {m : ℕ} (hm : 0 < m) {r' : ℕ} (hr' : 2 ≤ r')
    {Y : (Fin N → ℤ) → Fin d → ℝ} (hY : Y ∈ Gen N d r' m) (hT : TransverseAt (Lat N m) Y)
    (hr : 2 ≤ r) {K : Cx N} {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1)
    (hrange : (r + 1) * k + 3 ≤ r * d) (hkd : k + 2 ≤ d) (σ : Fin r → Finset (Fin (N + 1)))
    (hσ : ∀ i, σ i ∈ K.faces) (hdisj : Pairwise fun i j => Disjoint (σ i) (σ j))
    (hbd : ∀ x ∈ coinSet (interp m Y) σ, ∀ i, x i ∈ openFace (σ i)) :
    ∃ (q : Fin d → ℝ) (γ : (Fin d → ℝ) → ℝ),
      TauCeti.IsPiecewiseAffineOn γ univ ∧ (∀ (t : ℝ) y, 0 ≤ t → γ (t • y) = t * γ y) ∧
      (∀ y, y ≠ 0 → 0 < γ y) ∧
      (∀ x ∈ coinSet (interp m Y) σ, ∀ i, γ (interp m Y (x i) - q) < 1) ∧
      (∀ y ∈ K.space, γ (interp m Y y - q) ≤ 1 → ∃ i, y ∈ upCone (σ i)) ∧
      (∀ i, IsFaceDisk (σ i) {x | x ∈ face (σ i) ∧ γ (interp m Y x - q) ≤ 1}
        {x | x ∈ face (σ i) ∧ γ (interp m Y x - q) < 1}) ∧
      (∀ i, InjOn (interp m Y) {x | x ∈ face (σ i) ∧ γ (interp m Y x - q) ≤ 1}) ∧
      ∃ H, IsSDR {x | x ∈ prodFace σ ∧ ∃ i, 1 ≤ γ (interp m Y (x i) - q)} (prodFaceBd σ) H :=
  exists_ballLemma_injOn hr (isPLOn_interp hm K Y) (isStrongGP_interp hm hr' K hY hT) hk hrange
    hkd σ hσ hdisj hbd (PLApproxExt.exists_nhds_injOn_interp hm hr' hY hT (by omega) hk
      (by omega) hσ)

end TopComb.MW

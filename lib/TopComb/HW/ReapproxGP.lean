module

public import TopComb.PLApprox.GP
public import TopComb.PL.StrongGP

@[expose] public section

/-!
# Local signs from finiteness of the coincidences

`TopComb.HW.localSign_ne_zero_of_finite`: if `f` is affine near every point `xᵢ` of an `r`-fold
coincidence on a cell of dimension `(r - 1) d` (with `xᵢ` in the open faces) and the coincidences
of the cell are finite, then the local sign at `x` is nonzero: a singular intersection matrix gives
a segment of coincidences through `x`. The first half of the proof is that of
`TopComb.PLApprox.localSign_ne_zero` (the kernel vector of the matrix).

`TopComb.HW.DimLE.finite`: a set of dimension `≤ 0` in a finite-dimensional space is finite.
-/

noncomputable section

open Set Finset Matrix Filter Topology

namespace TopComb.HW

open TopComb.PLApprox

variable {N d r : ℕ}

/-- A set of dimension `≤ 0` in a finite-dimensional space is finite. -/
theorem DimLE.finite {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {k : ℤ} (h : DimLE S k) (hk : k ≤ 0) : S.Finite := by
  obtain ⟨n, P, hS, hP⟩ := h
  refine (Set.finite_iUnion fun i => ?_).subset hS
  have h0 : Module.finrank ℝ (P i).direction = 0 := by have := hP i; omega
  have hd : (P i).direction = ⊥ := Submodule.finrank_eq_zero.1 h0
  exact (AffineSubspace.direction_eq_bot_iff.1 hd).finite

/-- **Nonzero local signs from finiteness.** -/
theorem localSign_ne_zero_of_finite {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hr : 1 ≤ r)
    {σ : Fin r → Finset (Fin (N + 1))} (hne : ∀ i, (σ i).Nonempty)
    (hdim : prodDim σ = (r - 1) * d) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ interPts f σ) (hopen : ∀ i, x i ∈ openFace (σ i))
    (A : Fin r → (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hA1 : ∀ i, ∃ ε > 0, ∀ z ∈ face (σ i), dist z (x i) < ε → f z = A i z)
    (hfin : (interPts f σ).Finite) : localSign f σ x ≠ 0 := by
  classical
  have hsumσ : ∑ i, #(σ i) = prodDim σ + r := by
    calc ∑ i, #(σ i) = ∑ i, ((#(σ i) - 1) + 1) :=
          sum_congr rfl fun i _ => (Nat.sub_add_cancel (card_pos.2 (hne i))).symm
      _ = prodDim σ + r := by rw [sum_add_distrib, prodDim]; simp [dims]
  have hcol : #(colSet d σ) = r * d := by
    rw [card_colSet, hdim]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [localSign, dite_eq_left_of_eq_true (eq_true hcol)]
  have hdet : (interMatrix (f) σ x hcol).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let ι : Fin r × Fin d → ColIdx r :=
      fun b => (colSet d σ).orderEmbOfFin hcol (finProdFinEquiv b)
    have hιinj : Function.Injective ι := fun b b' h =>
      finProdFinEquiv.injective (((colSet d σ).orderEmbOfFin hcol).injective h)
    have hιmem : ∀ b, ι b ∈ colSet d σ := fun b => orderEmbOfFin_mem _ _ _
    let W : ColIdx r → ℝ := fun c => ∑ b, if ι b = c then w b else 0
    have hWι : ∀ b, W (ι b) = w b := fun b => by
      simp only [W]
      rw [Fintype.sum_eq_single b fun b' hb' => by
        rw [ite_eq_right_iff]
        exact fun h => absurd (hιinj h) hb']
      simp
    have hW : ∀ a, ∑ c ∈ colSet d σ, W c * colVec (f) σ x c a = 0 := by
      intro a
      have := congrFun hMw a
      simp only [Matrix.mulVec, dotProduct, interMatrix, Matrix.of_apply, Pi.zero_apply] at this
      simp only [W, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine (sum_congr rfl fun b _ => ?_).trans this
      rw [sum_ite_eq]
      simp only [hιmem b, ↓reduceIte]
      exact mul_comm _ _
    have hcoord : ∀ j k, ∑ v ∈ (σ j).erase (minV (σ j)),
        W (toLex ((j : WithTop (Fin r)), (v : ℕ))) *
          lineDeriv ℝ (f) (x j) (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ)) k +
        W (toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) = 0 := by
      intro j k
      have := hW (j, k)
      rw [sum_colSet] at this
      simp only [colVec_blk, colVec_top] at this
      rw [Fintype.sum_eq_single j (fun j' hj' => sum_eq_zero fun v _ => by simp [hj']),
        Fintype.sum_eq_single k (fun k' hk' => by simp [Fin.val_inj, Ne.symm hk'])] at this
      simpa using this
    have hlin : ∀ j, ∀ v ∈ σ j, lineDeriv ℝ (f) (x j)
        (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ)) =
        (A j).linear (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ)) := by
      intro j v hv
      obtain ⟨ε, hε, hA⟩ := hA1 j
      exact lineDeriv_eq_of_isAffineNear (hopen j) hε hA (minV_mem' (hne j)) hv
    let t : Fin r → Fin (N + 1) → ℝ := fun j => ∑ v ∈ (σ j).erase (minV (σ j)),
      W (toLex ((j : WithTop (Fin r)), (v : ℕ))) • (vertVec (v : ℕ) - vertVec (minV (σ j) : ℕ))
    let ω : Fin d → ℝ := fun k => W (toLex ((⊤ : WithTop (Fin r)), (k : ℕ)))
    have htω : ∀ j, (A j).linear (t j) = -ω := by
      intro j
      funext k
      have := hcoord j k
      simp only [t, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply, ω]
      rw [← eq_neg_iff_add_eq_zero.2 this]
      refine sum_congr rfl fun v hv => ?_
      rw [hlin j v (mem_of_mem_erase hv)]
    have ht0 : ∀ j, ∀ u ∉ σ j, t j u = 0 := by
      intro j u hu
      simp only [t, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      refine sum_eq_zero fun v hv => ?_
      have h1 : (u : ℕ) ≠ (v : ℕ) := fun h => hu (by rw [Fin.ext h]; exact mem_of_mem_erase hv)
      have h2 : (u : ℕ) ≠ (minV (σ j) : ℕ) := fun h =>
        hu (by rw [Fin.ext h]; exact minV_mem' (hne j))
      simp [vertVec, h1, h2]
    have htsum : ∀ j, ∑ u, t j u = 0 := by
      intro j
      simp only [t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [sum_comm]
      refine sum_eq_zero fun v _ => ?_
      rw [← mul_sum, sum_sub_distrib, sum_vertVec, sum_vertVec, sub_self, mul_zero]
    let i₀ : Fin r := ⟨0, hr⟩
    by_cases hall : ∀ j, t j = 0
    · have ht := hall
      have hω : ω = 0 := by
        have := htω i₀
        rw [ht i₀, map_zero] at this
        exact neg_eq_zero.1 this.symm
      have hWc : ∀ c ∈ colSet d σ, W c = 0 := by
        intro c hcm
        rcases mem_colSet.1 hcm with ⟨j, v, hv, rfl⟩ | ⟨k, rfl⟩
        · have h1 := congrFun (ht j) v
          simp only [t, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Pi.zero_apply] at h1
          have hvmin : v ≠ minV (σ j) := ne_of_mem_erase hv
          rw [Finset.sum_eq_single v (fun v' _ hv' => by
              simp [vertVec, Fin.val_inj, Ne.symm hv', hvmin])
            (fun h => absurd hv h)] at h1
          simpa [vertVec, Fin.val_inj, hvmin] using h1
        · exact congrFun hω k
      exact hw (funext fun b => by rw [← hWι b, hWc _ (hιmem b)]; rfl)
    · exfalso
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      choose ε hε hA using hA1
      have hxz : ∀ j, ∀ u ∉ σ j, x j u = 0 := fun j u hu => by
        by_contra h
        apply hu
        rw [← (hopen j).2]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩
      have hpos : ∀ j, ∀ u ∈ σ j, 0 < x j u := fun j u hu => by
        refine lt_of_le_of_ne ((hopen j).1.1 u) fun h => ?_
        rw [← (hopen j).2] at hu
        exact (Finset.mem_filter.1 hu).2 h.symm
      have hev1 : ∀ j u, ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ x j u + s * t j u := by
        intro j u
        by_cases hu : u ∈ σ j
        · have hc : Continuous fun s : ℝ => x j u + s * t j u := by fun_prop
          have := hc.tendsto 0
          simp only [zero_mul, add_zero] at this
          exact (this.eventually (lt_mem_nhds (hpos j u hu))).mono fun s hs => hs.le
        · exact Eventually.of_forall fun s => by rw [ht0 j u hu, hxz j u hu]; simp
      have hev2 : ∀ j, ∀ᶠ s in 𝓝 (0 : ℝ), dist (x j + s • t j) (x j) < ε j := by
        intro j
        have hc : Continuous fun s : ℝ => x j + s • t j := by fun_prop
        have := hc.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact this (Metric.ball_mem_nhds _ (hε j))
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (∀ j u, 0 ≤ x j u + s * t j u) ∧
          ∀ j, dist (x j + s • t j) (x j) < ε j :=
        (eventually_all.2 fun j => eventually_all.2 fun u => hev1 j u).and
          (eventually_all.2 hev2)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hface : ∀ s ∈ Ioo (0 : ℝ) δ, ∀ j, x j + s • t j ∈ face (σ j) := by
        intro s hs j
        have hsd : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
        refine ⟨⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩
        · simpa [smul_eq_mul] using (hball hsd).1 j u
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
            htsum j, mul_zero, add_zero]
          exact (hopen j).1.2
        · by_contra h
          have h1 := (Finset.mem_filter.1 hu).2
          simp [hxz j u h, ht0 j u h] at h1
      have hval : ∀ s ∈ Ioo (0 : ℝ) δ, ∀ j, f (x j + s • t j) = f (x j) + s • (-ω) := by
        intro s hs j
        have hsd : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
        rw [hA j _ (hface s hs j) ((hball hsd).2 j), hA j _ (hx.1 j) (by simpa using hε j)]
        have e : x j + s • t j = (s • t j) +ᵥ x j := add_comm _ _
        rw [e, AffineMap.map_vadd, vadd_eq_add, map_smul, htω j, add_comm]
      have hmaps : ∀ s ∈ Ioo (0 : ℝ) δ, (fun j => x j + s • t j) ∈ interPts f σ :=
        fun s hs => ⟨fun j => hface s hs j, fun i j => by
          rw [hval s hs i, hval s hs j, hx.2 i j]⟩
      have hinj : InjOn (fun s : ℝ => fun j => x j + s • t j) (Ioo 0 δ) := by
        intro s _ s' _ h
        have := congrFun h j₀
        simp only [add_right_inj] at this
        have h2 : (s - s') • t j₀ = 0 := by rw [sub_smul, this, sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hj₀)
      exact ((Set.Ioo_infinite hδ).image hinj) (hfin.subset fun _ ⟨s, hs, e⟩ => e ▸ hmaps s hs)
  intro h0
  apply hdet
  rcases hs : SignType.sign (interMatrix (f) σ x hcol).det with _ | _ | _
  · exact sign_eq_zero_iff.1 hs
  · rw [hs] at h0
    simp at h0
  · rw [hs] at h0
    simp at h0


end TopComb.HW

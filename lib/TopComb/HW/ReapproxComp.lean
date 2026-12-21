module

public import TopComb.HW.ReapproxGP
public import TopComb.HW.ReapproxLin
public import TopComb.Spaces.Basic

@[expose] public section

/-!
# General position through a triangulation

Let `λ = affMap v` map `|K'|` injectively onto `|K|`, with inverse `Θ`, such that every face of `K`
is a union of images of faces of `K'` (`TopComb.HW.FlatData`, from `TopComb.HW.exists_flat`).
For a map `g'` on `|K'|`, the map `g = g' ∘ Θ` on `|K|` is

* in strong general position if `g'` is (`FlatData.isStrongGP`): the multiple points of `g` are
  images under `λ` of multiple points of `g'` on faces of no larger dimension;
* in general position if `g'` is in general position and strong general position and `g` is PL
  (`FlatData.isGP`): the coincidences of a top cell of `K` come from coincidences of a top cell of
  `K'` (`card_le_of_affMap` and strong general position), so `g` is affine near them, and their
  local signs are nonzero since they are finitely many (`localSign_ne_zero_of_finite`).
-/

noncomputable section

open Set Finset Metric Filter Topology

namespace TopComb.HW

variable {N M d : ℕ}

theorem affMap_vertex (v : Fin (M + 1) → Fin (N + 1) → ℝ) (k : Fin (M + 1)) :
    affMap v (vertex k) = v k := by
  simp [affMap, vertex]

theorem vertex_mem_face {t : Finset (Fin (M + 1))} {k : Fin (M + 1)} (hk : k ∈ t) :
    vertex k ∈ face t :=
  ⟨vertex_mem_Simplex k, by rw [supp_vertex]; exact Finset.singleton_subset_iff.2 hk⟩

/-- **The data of a triangulation of `|K|` by `K'`**: `Θ` inverts `λ = affMap v`, which is
injective on `|K'|`, and every point of a face `τ` of `K` is the image of a point of a face of
`K'` whose image lies in `τ`. -/
structure FlatData (K : Cx N) (K' : Cx M) (v : Fin (M + 1) → Fin (N + 1) → ℝ)
    (Θ : (Fin (N + 1) → ℝ) → Fin (M + 1) → ℝ) : Prop where
  mem : ∀ z ∈ K.space, Θ z ∈ K'.space
  inv : ∀ z ∈ K.space, affMap v (Θ z) = z
  inj : InjOn (affMap v) K'.space
  car : ∀ τ ∈ K.faces, ∀ z ∈ face τ, ∃ s ∈ K'.faces, (∀ u ∈ face s, affMap v u ∈ face τ) ∧
    ∃ u ∈ face s, affMap v u = z

/-- The coincidences on pairwise disjoint faces are multiple points. -/
theorem interPts_subset_coinSet {r : ℕ} (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    {σ : Fin r → Finset (Fin (N + 1))} (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    interPts f σ ⊆ coinSet f σ := by
  rintro x ⟨hx, hfx⟩
  refine ⟨hx, fun i j h => ?_, hfx⟩
  by_contra hij
  exact ne_of_mem_face_of_disjoint (hdisj i j hij) (hx i) (hx j) h

theorem sum_card_sub_one {r n' : ℕ} {σ : Fin r → Finset (Fin n')} (hne : ∀ i, (σ i).Nonempty) :
    ∑ i, ((#(σ i) : ℤ) - 1) = ((∑ i, (#(σ i) - 1) : ℕ) : ℤ) := by
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Finset.card_pos.2 (hne i)
  omega

namespace FlatData

variable {K : Cx N} {K' : Cx M} {v : Fin (M + 1) → Fin (N + 1) → ℝ}
  {Θ : (Fin (N + 1) → ℝ) → Fin (M + 1) → ℝ} (hD : FlatData K K' v Θ)
include hD

/-- The carrier of `Θ z` for `z` in a face `τ` of `K` maps into `τ`. -/
theorem carrier {τ : Finset (Fin (N + 1))} (hτ : τ ∈ K.faces) {z : Fin (N + 1) → ℝ}
    (hz : z ∈ face τ) : supp (Θ z) ∈ K'.faces ∧ Θ z ∈ face (supp (Θ z)) ∧
      ∀ u ∈ face (supp (Θ z)), affMap v u ∈ face τ := by
  have hzK := K.face_subset_space hτ hz
  have hm := hD.mem z hzK
  refine ⟨hm.2.2, ⟨⟨hm.1, hm.2.1⟩, subset_rfl⟩, ?_⟩
  obtain ⟨s, hs, hsub, u, hu, hlu⟩ := hD.car τ hτ z hz
  have huK : u ∈ K'.space := K'.face_subset_space hs hu
  have e : u = Θ z := hD.inj huK hm (by rw [hlu, hD.inv z hzK])
  rw [← e]
  intro w hw
  exact hsub w ⟨hw.1, hw.2.trans hu.2⟩

theorem card_le {τ : Finset (Fin (N + 1))} {t : Finset (Fin (M + 1))} (ht : t ∈ K'.faces)
    (hsub : ∀ u ∈ face t, affMap v u ∈ face τ) : t.card ≤ τ.card :=
  card_le_of_affMap v (hD.inj.mono (K'.face_subset_space ht)) fun k hk => by
    rw [← affMap_vertex v k]; exact hsub _ (vertex_mem_face hk)

/-- **Strong general position through `Θ`.** -/
theorem isStrongGP {g' : (Fin (M + 1) → ℝ) → Fin d → ℝ} (hg' : IsStrongGP K' g') :
    IsStrongGP K (fun z => g' (Θ z)) := by
  intro m ρ hm hρ
  let Λ : (Fin m → Fin (M + 1) → ℝ) →ᵃ[ℝ] (Fin m → Fin (N + 1) → ℝ) :=
    (LinearMap.pi fun j => (affMapLinear v).comp (LinearMap.proj j)).toAffineMap
  have hΛ : ∀ z j, Λ z j = affMap v (z j) := fun z j => rfl
  let S : Set (Fin m → Finset (Fin (M + 1))) :=
    {ρ' | ∀ j, ρ' j ∈ K'.faces ∧ ∀ u ∈ face (ρ' j), affMap v u ∈ face (ρ j)}
  have hbound : ∀ ρ' ∈ S,
      DimLE (Λ '' coinSet g' ρ') (∑ j, ((#(ρ j) : ℤ) - 1) - ((m : ℤ) - 1) * d) := by
    intro ρ' hρ'
    refine ((hg' m ρ' hm fun j => (hρ' j).1).image Λ).mono subset_rfl ?_
    have hc : ∀ j, (#(ρ' j) : ℤ) ≤ #(ρ j) := fun j => by
      exact_mod_cast hD.card_le (hρ' j).1 (hρ' j).2
    have := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
      (by linarith [hc j] : (#(ρ' j) : ℤ) - 1 ≤ #(ρ j) - 1)
    linarith
  refine (DimLE.biUnion (Set.toFinite S) hbound).mono ?_ le_rfl
  rintro z ⟨hz, hzi, hzg⟩
  have hzK : ∀ j, z j ∈ K.space := fun j => K.face_subset_space (hρ j) (hz j)
  have hc := fun j => hD.carrier (hρ j) (hz j)
  refine Set.mem_iUnion₂.2 ⟨fun j => supp (Θ (z j)), fun j => ⟨(hc j).1, (hc j).2.2⟩,
    fun j => Θ (z j), ⟨fun j => (hc j).2.1, fun j k h => hzi ?_, fun j k => hzg j k⟩, ?_⟩
  · have := congrArg (affMap v) h
    simpa only [hD.inv _ (hzK j), hD.inv _ (hzK k)] using this
  · funext j
    rw [hΛ]
    exact hD.inv _ (hzK j)

/-- **General position through `Θ`.** -/
theorem isGP {r : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ} {g' : (Fin (M + 1) → ℝ) → Fin d → ℝ}
    (hGP : IsGP K' dd g') (hSGP : IsStrongGP K' g') (hpl : IsPLOn K (fun z => g' (Θ z)))
    (hΘc : ContinuousOn Θ K.space) : IsGP K dd (fun z => g' (Θ z)) := by
  classical
  set G : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun z => g' (Θ z) with hG
  have hS := hD.isStrongGP hSGP
  have hdimσ : ∀ σ : Fin r → Finset (Fin (N + 1)), IsPiCell K dd σ →
      DimLE (coinSet G σ) ((prodDim σ : ℤ) - ((r : ℤ) - 1) * d) := by
    intro σ hσ
    have := hS r σ hr hσ.1
    rwa [sum_card_sub_one hσ.nonempty] at this
  have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  refine ⟨hpl, hpl.isPiecewiseAffineOn.continuousOn, fun σ hσ hlt => ?_, fun σ hσc => ?_⟩
  · have h := (hdimσ σ hσ).eq_empty (by
      have : (prodDim σ : ℤ) < ((r - 1 : ℕ) : ℤ) * d := by exact_mod_cast hlt
      rw [hcast] at this; linarith)
    exact Set.eq_empty_of_subset_empty (h ▸ interPts_subset_coinSet G hσ.2.1)
  obtain ⟨hσ, hdim⟩ := hσc
  have hdim' : (prodDim σ : ℤ) - ((r : ℤ) - 1) * d = 0 := by
    rw [hdim, ← hcast]; push_cast; ring
  have hfin : (interPts G σ).Finite :=
    (DimLE.finite (hdimσ σ hσ) hdim'.le).subset (interPts_subset_coinSet G hσ.2.1)
  refine ⟨hfin, fun x hx => ?_⟩
  have hxK : ∀ j, x j ∈ K.space := fun j => K.face_subset_space (hσ.1 j) (hx.1 j)
  have hcoin : x ∈ coinSet G σ := interPts_subset_coinSet G hσ.2.1 hx
  -- the points lie in the open faces
  have hopen : ∀ i, x i ∈ openFace (σ i) := by
    intro i
    refine ⟨(hx.1 i).1, ?_⟩
    by_contra hne
    have hss : supp (x i) ⊂ σ i := Finset.ssubset_iff_subset_ne.2 ⟨(hx.1 i).2, hne⟩
    let ρ := Function.update σ i (supp (x i))
    have hρi : ρ i = supp (x i) := by simp [ρ]
    have hρj : ∀ j, j ≠ i → ρ j = σ j := fun j hj => by simp [ρ, hj]
    have hρK : ∀ j, ρ j ∈ K.faces := fun j => by
      by_cases hj : j = i
      · subst hj; rw [hρi]
        exact K.down_closed _ (hσ.1 j) _ (hx.1 j).2 (supp_nonempty_of_mem_Simplex (hx.1 j).1)
      · rw [hρj j hj]; exact hσ.1 j
    have hxρ : x ∈ coinSet G ρ := by
      refine ⟨fun j => ?_, hcoin.2.1, hcoin.2.2⟩
      by_cases hj : j = i
      · subst hj; rw [hρi]; exact ⟨(hx.1 j).1, subset_rfl⟩
      · rw [hρj j hj]; exact hx.1 j
    have hlt : ∑ j, ((#(ρ j) : ℤ) - 1) < ∑ j, ((#(σ j) : ℤ) - 1) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [hρi]
          have := Finset.card_le_card (hx.1 j).2; omega
        · rw [hρj j hj]
      · rw [hρi]; have := Finset.card_lt_card hss; omega
    have hneg := (hS r ρ hr hρK).eq_empty (by
      rw [sum_card_sub_one hσ.nonempty] at hlt
      have hpd : ((∑ i, (#(σ i) - 1) : ℕ) : ℤ) = prodDim σ := rfl
      linarith)
    rw [hneg] at hxρ
    exact hxρ
  -- the carriers in `K'`
  set u : Fin r → Fin (M + 1) → ℝ := fun j => Θ (x j) with hu
  set ρ' : Fin r → Finset (Fin (M + 1)) := fun j => supp (u j) with hρ'
  have hc := fun j => hD.carrier (hσ.1 j) (hx.1 j)
  have hρ'K : ∀ j, ρ' j ∈ K'.faces := fun j => (hc j).1
  have hρ'sub : ∀ j, ∀ w ∈ face (ρ' j), affMap v w ∈ face (σ j) := fun j => (hc j).2.2
  have hcardle : ∀ j, #(ρ' j) ≤ #(σ j) := fun j => hD.card_le (hρ'K j) (hρ'sub j)
  have hucoin : u ∈ coinSet g' ρ' := by
    refine ⟨fun j => (hc j).2.1, fun j k h => hcoin.2.1 ?_, fun j k => hcoin.2.2 j k⟩
    have := congrArg (affMap v) h
    simpa only [hu, hD.inv _ (hxK j), hD.inv _ (hxK k)] using this
  have hcardeq : ∀ j, #(ρ' j) = #(σ j) := by
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    have hlt : ∑ j, ((#(ρ' j) : ℤ) - 1) < ∑ j, ((#(σ j) : ℤ) - 1) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · have := hcardle j; omega
      · have := hcardle j₀; omega
    have hneg := (hSGP r ρ' hr hρ'K).eq_empty (by
      rw [sum_card_sub_one hσ.nonempty] at hlt
      have hpd : ((∑ i, (#(σ i) - 1) : ℕ) : ℤ) = prodDim σ := rfl
      linarith)
    rw [hneg] at hucoin
    exact hucoin
  have hcell : IsCell K' dd ((r - 1) * d) ρ' := by
    refine ⟨⟨hρ'K, fun i j hij => Finset.disjoint_left.2 fun k hki hkj => ?_, ?_⟩, ?_⟩
    · have h1 := hρ'sub i _ (vertex_mem_face hki)
      have h2 := hρ'sub j _ (vertex_mem_face hkj)
      exact ne_of_mem_face_of_disjoint (hσ.2.1 i j hij) h1 h2 rfl
    · have e : (fun j => #(ρ' j)) = fun j => #(σ j) := funext hcardeq
      rw [e]; exact hσ.2.2
    · rw [← hdim]
      unfold prodDim dims
      simp only [hcardeq]
  have hu' : u ∈ interPts g' ρ' := ⟨hucoin.1, hucoin.2.2⟩
  obtain ⟨-, hpt⟩ := hGP.2.2.2 ρ' hcell
  obtain ⟨hall, -⟩ := hpt u hu'
  -- `G` is affine near the coincidence
  have hAN : ∀ i, IsAffineNear G (σ i) (x i) := by
    intro i
    obtain ⟨-, ε', hε', B, hB⟩ := hall i
    have hvS : ∀ k ∈ ρ' i, ∑ j, v k j = 1 := fun k hk => by
      have := hρ'sub i _ (vertex_mem_face hk)
      rw [affMap_vertex] at this
      exact this.1.2
    have hinjρ : InjOn (affMap v) (face (ρ' i)) := hD.inj.mono (K'.face_subset_space (hρ'K i))
    let V : Submodule ℝ (Fin (M + 1) → ℝ) :=
      { carrier := {w | ∀ k ∉ ρ' i, w k = 0}
        add_mem' := fun {a b} ha hb k hk => by simp [ha k hk, hb k hk]
        zero_mem' := fun k _ => rfl
        smul_mem' := fun c w hw k hk => by simp [hw k hk] }
    let φ : V →ₗ[ℝ] (Fin (N + 1) → ℝ) := (affMapLinear v).comp V.subtype
    have hker : LinearMap.ker φ = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (eq_zero_of_affMap_eq_zero v hvS hinjρ (fun k hk => w.2 k hk) hw)
    obtain ⟨Rv, hRv⟩ := LinearMap.exists_leftInverse_of_injective φ hker
    let R : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ) := V.subtype.comp Rv
    have hR : ∀ w ∈ face (ρ' i), R (affMap v w) = w := by
      intro w hw
      have hwV : w ∈ V := fun k hk => by
        by_contra h
        exact hk (hw.2 (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩))
      have := LinearMap.congr_fun hRv ⟨w, hwV⟩
      exact congrArg Subtype.val this
    -- a positive margin on `ρ' i`
    obtain ⟨k₀, hk₀, hmin⟩ := (ρ' i).exists_min_image (u i) (K'.nonempty_of_mem _ (hρ'K i))
    have hupos : 0 < u i k₀ := by
      refine lt_of_le_of_ne ((hc i).2.1.1.1 k₀) fun h => ?_
      exact (Finset.mem_filter.1 hk₀).2 h.symm
    obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousWithinAt_iff.1 (hΘc (x i) (hxK i))
      (min ε' (u i k₀)) (lt_min hε' hupos)
    refine ⟨δ₁, hδ₁, B.comp R.toAffineMap, fun z hz hdist => ?_⟩
    have hzK := K.face_subset_space (hσ.1 i) hz
    have hd := hcont hzK hdist
    have hcz := hD.carrier (hσ.1 i) hz
    have hsub : ρ' i ⊆ supp (Θ z) := by
      intro k hk
      refine Finset.mem_filter.2 ⟨Finset.mem_univ k, fun h0 => ?_⟩
      have h1 : |Θ z k - u i k| ≤ dist (Θ z) (u i) := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact norm_le_pi_norm (Θ z - u i) k
      have h2 : dist (Θ z) (u i) < u i k₀ := lt_of_lt_of_le hd (min_le_right _ _)
      have h3 := hmin k hk
      rw [h0, zero_sub, abs_neg] at h1
      have h4 : |u i k| = u i k := abs_of_nonneg ((hc i).2.1.1.1 k)
      linarith
    have heq : supp (Θ z) = ρ' i :=
      (Finset.eq_of_subset_of_card_le hsub (by
        rw [hcardeq i]; exact hD.card_le hcz.1 hcz.2.2)).symm
    have hwface : Θ z ∈ face (ρ' i) := heq ▸ hcz.2.1
    show g' (Θ z) = B (R z)
    rw [hB (Θ z) hwface (lt_of_lt_of_le hd (min_le_left _ _)), ← hR _ hwface, hD.inv z hzK]
  refine ⟨fun i => ⟨hopen i, hAN i⟩, ?_⟩
  choose ε hε A hA using hAN
  exact localSign_ne_zero_of_finite (by omega) hσ.nonempty hdim hx hopen A
    (fun i => ⟨ε i, hε i, hA i⟩) hfin

end FlatData

end TopComb.HW

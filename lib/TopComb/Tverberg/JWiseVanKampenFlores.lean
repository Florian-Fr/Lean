module

public import TopComb.Tverberg.VanKampenFlores

@[expose] public section

/-!
# Intersections of `j`-wise disjoint faces (Sarkaria 1991)

A family `σ₁, …, σ_r` of faces of a simplex is *`j`-wise disjoint* if any `j` of them (with
different indices) have no common vertex; here `∀ T, #T = j → T.inf σ = ∅`. For `j = 2` the faces
are pairwise disjoint.

* `exists_jWise_of_topPrescribableAt`: a statement about `r` pairwise disjoint faces of dimension at
  most `s` of `Δ_M` gives the corresponding statement about `r` faces of `Δ_N`, any `j` of which are
  disjoint, if `M + 1 ≤ (j - 1)(N + 1)`: the simplicial map `Δ_M → Δ_N` that identifies the vertices
  in blocks of `j - 1` carries pairwise disjoint faces to `j`-wise disjoint ones.
* `sarkaria_jWise`: for a prime power `r`, a continuous map from the `s`-skeleton of `Δ_N` to `ℝ^d`
  maps points of `r` faces, any `j` of which are disjoint, to one point, provided
  `(N + 1)(j - 1) > (d + 2)(r - 1)` and `r s ≥ d(r - 1)`.
* `sarkaria_theorem`: Theorem 1.3 of K. S. Sarkaria, *A generalized van Kampen–Flores theorem*,
  Proc. Amer. Math. Soc. 111 (1991), 559–565, with its numerical conditions, for prime powers `r`.
* `sarkaria_van_kampen_flores`: Theorem 1.5 of that paper, which is also the theorem of its
  abstract, for prime powers `r`.
* `topological_tverberg_jWise`: the version of the topological Tverberg theorem for `j`-wise
  disjoint faces.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N M s j : ℕ}

/-- The simplicial map `Δ_M → Δ_N` given by a map `π` of the vertices. -/
def vertexMap (π : Fin (M + 1) → Fin (N + 1)) (x : Fin (M + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun w => ∑ v with π v = w, x v

theorem continuous_vertexMap (π : Fin (M + 1) → Fin (N + 1)) : Continuous (vertexMap π) := by
  unfold vertexMap
  fun_prop

/-- A simplicial map carries the face spanned by `τ` into the face spanned by the image of `τ`. -/
theorem vertexMap_mem_face (π : Fin (M + 1) → Fin (N + 1)) {τ : Finset (Fin (M + 1))}
    {x : Fin (M + 1) → ℝ} (hx : x ∈ face τ) : vertexMap π x ∈ face (τ.image π) := by
  obtain ⟨⟨h0, h1⟩, hs⟩ := hx
  refine ⟨⟨fun w => sum_nonneg fun v _ => h0 v, ?_⟩, fun w hw => ?_⟩
  · rw [← h1]
    exact sum_fiberwise univ π x
  · have hw' : vertexMap π x w ≠ 0 := mem_supp.1 hw
    obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero hw'
    exact mem_image.2 ⟨v, hs (mem_supp.2 hne), (mem_filter.1 hv).2⟩

/-- A face with at most `s + 1` vertices lies in the `s`-skeleton. -/
theorem face_subset_skel_full {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) (hc : #σ ≤ s + 1) :
    face σ ⊆ ((Cx.full N).skel s).space :=
  Cx.face_subset_space ((Cx.full N).skel s) (show σ ∈ ((Cx.full N).skel s).faces from ⟨hσ, hc⟩)

/-- **From pairwise disjoint to `j`-wise disjoint faces.** If every continuous map `Δ_M → ℝ^d` maps
some `r` pairwise disjoint faces of dimension at most `s` to sets with a common point, and `M + 1 ≤
(j - 1)(N + 1)`, then every map to `ℝ^d` that is continuous on the `s`-skeleton of `Δ_N` maps some
`r` faces of dimension at most `s`, any `j` of which are disjoint, to sets with a common point. -/
theorem exists_jWise_of_topPrescribableAt (h : TopPrescribableAt r d M (fun _ => s))
    (hj : M + 1 ≤ (j - 1) * (N + 1)) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f ((Cx.full N).skel s).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty ∧ #(σ i) ≤ s + 1) ∧
      (∀ T : Finset (Fin r), #T = j → T.inf σ = ∅) ∧ ImagesMeet f σ := by
  classical
  have hj1 : 0 < j - 1 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj
  obtain ⟨F, hF, hFf⟩ := exists_continuous_extension (Cx.isClosed_space _) hf
  let π : Fin (M + 1) → Fin (N + 1) := fun v =>
    ⟨v / (j - 1), (Nat.div_lt_iff_lt_mul hj1).2 (by have := v.2; rw [mul_comm]; omega)⟩
  obtain ⟨τ, ⟨hτ, hdisj⟩, y, hy⟩ :=
    h (F ∘ vertexMap π) (hF.comp (continuous_vertexMap π)).continuousOn
  have hσ : ∀ i, ((τ i).image π).Nonempty ∧ #((τ i).image π) ≤ s + 1 := fun i =>
    ⟨(hτ i).1.image π, card_image_le.trans (hτ i).2⟩
  refine ⟨fun i => (τ i).image π, fun i => ⟨(hτ i).1.image π, card_image_le.trans (hτ i).2⟩, ?_,
    y, fun i => ?_⟩
  · intro T hT
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    have hw' : ∀ i ∈ T, ∃ v ∈ τ i, π v = w := fun i hi =>
      mem_image.1 (inf_le (f := fun i => (τ i).image π) hi hw)
    choose! v hv hvw using hw'
    have hmaps : ∀ i ∈ T, (v i : ℕ) % (j - 1) ∈ range (j - 1) := fun i _ =>
      mem_range.2 (Nat.mod_lt _ hj1)
    obtain ⟨a, ha, b, hb, hab, hmod⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [card_range, hT]; omega) hmaps
    refine disjoint_left.1 (hdisj a b hab) (hv a ha) ?_
    have hdiv : (v a : ℕ) / (j - 1) = v b / (j - 1) :=
      congrArg Fin.val ((hvw a ha).trans (hvw b hb).symm)
    have : v a = v b := Fin.ext (by
      rw [← Nat.div_add_mod (v a : ℕ) (j - 1), ← Nat.div_add_mod (v b : ℕ) (j - 1), hdiv]
      exact congrArg _ hmod)
    rw [this]
    exact hv b hb
  · obtain ⟨x, hx, hxy⟩ := hy i
    have hmem := vertexMap_mem_face π hx
    refine ⟨vertexMap π x, hmem, ?_⟩
    rw [← hxy]
    exact (hFf (face_subset_skel_full (hσ i).1 (hσ i).2 hmem)).symm

/-- **A van Kampen–Flores theorem for `j`-wise disjoint faces**. Let `r` be a prime power, and let
`(d + 2)(r - 1) < (N + 1)(j - 1)` and `d(r - 1) ≤ r s`. For every continuous map `f` from the
`s`-skeleton of the `N`-simplex to `ℝ^d` there are `r` faces of dimension at most `s`, any `j` of
which are disjoint, whose images under `f` have a common point. This contains case (b) of Theorem
1.3 of K. S. Sarkaria, *A generalized van Kampen–Flores theorem* (1991); see `sarkaria_theorem`. -/
theorem sarkaria_jWise (hpp : IsPrimePow r) (hN : (d + 2) * (r - 1) < (N + 1) * (j - 1))
    (hs : d * (r - 1) ≤ r * s) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f ((Cx.full N).skel s).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty ∧ #(σ i) ≤ s + 1) ∧
      (∀ T : Finset (Fin r), #T = j → T.inf σ = ∅) ∧ ImagesMeet f σ := by
  refine exists_jWise_of_topPrescribableAt
    (van_kampen_flores_general hpp (d := d) (k := s) (by rwa [mul_comm])) ?_ f hf
  rw [mul_comm (r - 1), mul_comm (j - 1)]
  exact hN

/-- **Sarkaria's theorem for pairwise disjoint faces** (Theorem 1.5 and the theorem of the abstract
of K. S. Sarkaria, *A generalized van Kampen–Flores theorem* (1991), for primes `r`): if `r` is a
prime power, `s ≥ 1` and `d(r - 1) ≤ r(s - 1)`, then every continuous map from the `(s -
1)`-skeleton of the simplex of dimension `rs + r - 2` to `ℝ^d` maps points of some `r` pairwise
disjoint faces of dimension at most `s - 1` to one point. -/
theorem sarkaria_van_kampen_flores (hpp : IsPrimePow r) (hs : 1 ≤ s)
    (hd : d * (r - 1) ≤ r * (s - 1)) (f : (Fin (r * s + r - 2 + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f ((Cx.full (r * s + r - 2)).skel (s - 1)).space) :
    ∃ σ : Fin r → Finset (Fin (r * s + r - 2 + 1)), DisjFaces (fun _ => s - 1) σ ∧
      ImagesMeet f σ := by
  have hr := hpp.two_le
  obtain ⟨F, hF, hFf⟩ := exists_continuous_extension (Cx.isClosed_space _) hf
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hd ⊢
  have e1 : (q + 1) * (t + 1) = (q + 1) * t + (q + 1) := by ring
  have e2 : (q + 1) * (t + 2) = (q + 1) * t + 2 * (q + 1) := by ring
  have e3 : q * (d + 1 + 1) = d * q + 2 * q := by ring
  obtain ⟨σ, hσ, y, hy⟩ := topPrescribableAt_skel_of_tverbergAt_of_le (d := d) (k := t)
    (N := (q + 1) * (t + 1) + (q + 1) - 2) (by omega)
    (tverbergAt_of_isPrimePow hpp (by simp only [Nat.add_sub_cancel]; omega)) F hF.continuousOn
  refine ⟨σ, hσ, y, fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy i
  exact ⟨x, hx, (hFf (face_subset_skel_full (hσ.1 i).1 (hσ.1 i).2 hx)).symm.trans hxy⟩

/-- **The topological Tverberg theorem for `j`-wise disjoint faces**: if `r` is a prime power and
`(r - 1)(d + 1) + 1 ≤ (j - 1)(N + 1)`, every continuous map `Δ_N → ℝ^d` maps some `r` faces, any `j`
of which are disjoint, to sets with a common point. -/
theorem topological_tverberg_jWise (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1) + 1 ≤ (j - 1) * (N + 1)) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ T : Finset (Fin r), #T = j → T.inf σ = ∅) ∧ ImagesMeet f σ := by
  obtain ⟨σ, hσ, hT, hm⟩ := exists_jWise_of_topPrescribableAt
    (tverbergAt_iff_topPrescribableAt.1 (tverbergAt_of_isPrimePow hpp le_rfl)) hN f
    (hf.mono fun _ hx => ⟨hx.1, hx.2.1⟩)
  exact ⟨σ, fun i => (hσ i).1, hT, hm⟩

/-- **Sarkaria's generalized van Kampen–Flores theorem** (Theorem 1.3 of K. S. Sarkaria, *A
generalized van Kampen–Flores theorem*, Proc. Amer. Math. Soc. 111 (1991), for primes `r`). Let `r`
be a prime power and let either

* (a) `n = s - 1` and `(n + 1)(j - 1) > (d + 1)(r - 1)`, or
* (b) `n > s - 1` and `(m + 1)(r - 1) + r s ≥ (n + 1)(j - 1) > (d + m + 2)(r - 1)` for some `m ≥ 0`.

Then for every continuous map `f` from the `(s - 1)`-skeleton of the `n`-simplex to `ℝ^d` there are
`r` faces of this skeleton, any `j` of which are disjoint, whose images under `f` have a common
point. -/
theorem sarkaria_theorem {n : ℕ} (hpp : IsPrimePow r) (hs : 1 ≤ s)
    (h : (n = s - 1 ∧ (d + 1) * (r - 1) < (n + 1) * (j - 1)) ∨
      (s - 1 < n ∧ ∃ m, (n + 1) * (j - 1) ≤ (m + 1) * (r - 1) + r * s ∧
        (d + m + 2) * (r - 1) < (n + 1) * (j - 1)))
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f ((Cx.full n).skel (s - 1)).space) :
    ∃ σ : Fin r → Finset (Fin (n + 1)), (∀ i, (σ i).Nonempty ∧ #(σ i) ≤ s) ∧
      (∀ T : Finset (Fin r), #T = j → T.inf σ = ∅) ∧ ImagesMeet f σ := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h hf
  rcases h with ⟨rfl, h⟩ | ⟨-, m, h1, h2⟩
  · obtain ⟨σ, hσ, hT, hm⟩ := topological_tverberg_jWise hpp (d := d) (j := j) (N := n)
      (by rw [mul_comm (r - 1), mul_comm (j - 1)]; exact h) f
      (hf.mono fun x hx => face_subset_skel_full (supp_nonempty_of_mem_Simplex hx)
        (by simpa using card_le_univ (supp x)) (mem_face_supp hx))
    exact ⟨σ, fun i => ⟨hσ i, by simpa using card_le_univ (σ i)⟩, hT, hm⟩
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := hpp.two_le; omega⟩
    rw [Nat.add_sub_cancel] at h1 h2
    refine sarkaria_jWise hpp ?_ ?_ f hf
    · rw [Nat.add_sub_cancel]
      nlinarith [Nat.zero_le (m * q)]
    · rw [Nat.add_sub_cancel]
      nlinarith

end TopComb

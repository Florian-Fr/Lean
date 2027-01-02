module

public import HypercubeRips.PuncturedBalls
public import HypercubeRips.UniformBounds
public import TopComb.Leray.SimplicialRetract
public import TopComb.Simplicial.Homology.RedHomVanishing

@[expose] public section

/-!
# The top homology

Section 6.1 of arXiv:2611.20820. The homology is the reduced simplicial homology with integral
coefficients. For a complex with `θ ≤ d` the homology with coefficients in `ℤ` and in `ℤ/p` vanishes
from degree `d` on, and so the group `H̃_{d-1}(-; ℤ)` is free of finite rank; cell complexes are not
used.

* `HypercubeRips.redHomology`, `HypercubeRips.redHomologyMap`: the groups `H̃_d(S; ℤ)` and the maps
  induced by inclusions.
* `HypercubeRips.lemma_2_7_homology`: `H̃_i(X; ℤ) = 0` for `i ≥ θ(X)`, and `H̃_{θ(X)-1}(X; ℤ)` is
  free.
* `HypercubeRips.proposition_6_1`: coordinate subcubes `Q ⊆ Y` of dimension `r + 1` give simplicial
  retracts, and `ℤ` is a direct summand of `H̃_{2^r-1}(VR(Y; r); ℤ)` (Theorem 1.3 (iii)).
* `HypercubeRips.theorem_6_2_a`: the vanishing of the homology of `VR(Y; r)` and the regularity of
  its face ring.
* `HypercubeRips.theorem_6_2_c_of_collapsibilityNumber`, `HypercubeRips.theorem_1_3_ii`: the largest
  degree with nonzero homology is `2^r - 1`, if `C(VR(I_n; r)) = 2^r`, and so for `r ≤ 2` or
  `n ≤ r + 2`; `HypercubeRips.theorem_6_2_c_scale_three`: the scale `r = 3`.
* `HypercubeRips.theorem_6_3_a`, `HypercubeRips.theorem_6_3_b`: split injectivity (Theorem 1.3
  (iv)).
-/

open Finset TopComb TopComb.Leray TopComb.SetChain HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

/-- The **reduced homology** `H̃_d(S; ℤ)` of a complex on the points of the cube. The order
`Point.order` gives the signs of the boundary maps. -/
abbrev redHomology (S : Set (Finset (Point n))) (d : ℕ) : Type :=
  @RedHom (Point n) (Point.order n) ℤ _ S d

/-- The map `H̃_d(A; ℤ) → H̃_d(B; ℤ)` that is induced by an inclusion `A ⊆ B`. -/
noncomputable def redHomologyMap {A B : Set (Finset (Point n))} (h : A ⊆ B) (d : ℕ) :
    redHomology A d →ₗ[ℤ] redHomology B d :=
  @inclusionRedHom (Point n) (Point.order n) A B h d

theorem rips_subset_rips {Y Y' : Finset (Point n)} (h : Y ⊆ Y') : rips Y r ⊆ rips Y' r :=
  fun _ hs => ⟨hs.1.trans h, hs.2⟩

/-- **Lemma 2.7 of arXiv:2611.20820**, the homology: if `θ(X) ≤ d` and `d ≥ 1`, then
`H̃_i(X; ℤ) = 0` for `i ≥ d`, and `H̃_{d-1}(X; ℤ)` is a free abelian group of finite rank. The
linear order of the vertices gives the signs of the boundary maps. -/
theorem lemma_2_7_homology {α : Type*} [LinearOrder α] {S : Set (Finset α)} (hS : IsLowerSet S)
    {d : ℕ} (hd : 1 ≤ d) (h : thetaNumber S ≤ d) :
    (∀ i, d ≤ i → Subsingleton (RedHom ℤ S i)) ∧ Module.Finite ℤ (RedHom ℤ S (d - 1)) ∧
      Module.Free ℤ (RedHom ℤ S (d - 1)) := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 := ((thetaNumber_le_iff.1 h).isCollapsible hS).free_redHom hS
  exact ⟨fun i hi => subsingleton_redHom_iff.2 (h1.1 i hi), h1.2⟩

/-- Lemma 2.7 of arXiv:2611.20820 for the vanishing of the homology of a complex on the points of
the cube. -/
theorem subsingleton_redHomology {S : Set (Finset (Point n))} (hS : IsLowerSet S) {d : ℕ}
    (hd : 1 ≤ d) (h : thetaNumber S ≤ d) (i : ℕ) (hi : d ≤ i) : Subsingleton (redHomology S i) := by
  let _ := Point.order n
  refine (lemma_2_7_homology hS hd ?_).1 i hi
  convert h

/-! ### Spheres from subcubes -/

/-- The projection of the cube to the coordinate subcube through `z` with the free coordinates `s`.
-/
def proj (s : Finset (Fin n)) (z x : Point n) : Point n := fun i => if i ∈ s then x i else z i

theorem proj_mem_subcube (s : Finset (Fin n)) (z x : Point n) : proj s z x ∈ subcube s z :=
  mem_subcube.2 fun _ hi => ite_eq_right hi

theorem proj_eq_self {s : Finset (Fin n)} {z x : Point n} (hx : x ∈ subcube s z) :
    proj s z x = x := by
  ext i
  by_cases hi : i ∈ s
  · rw [proj, ite_eq_left hi]
  · rw [proj, ite_eq_right hi, mem_subcube.1 hx i hi]

theorem hammingDist_proj_le (s : Finset (Fin n)) (z x y : Point n) :
    hammingDist (proj s z x) (proj s z y) ≤ hammingDist x y := by
  rw [← card_diff, ← card_diff]
  refine card_le_card fun i hi => ?_
  rw [mem_diff] at hi ⊢
  intro h
  exact hi (by simp [proj, h])

/-- The projection to a coordinate subcube `Q ⊆ Y` is a simplicial retraction of `VR(Y; r)` to
`VR(Q; r)` (Proposition 6.1 of arXiv:2611.20820). -/
theorem proposition_6_1_retraction (s : Finset (Fin n)) (z : Point n) {Y : Finset (Point n)} :
    (∀ σ ∈ rips Y r, σ.image (proj s z) ∈ rips (subcube s z) r) ∧
      ∀ x ∈ subcube s z, proj s z x = x := by
  refine ⟨fun σ hσ => ⟨image_subset_iff.2 fun x _ => proj_mem_subcube s z x, ?_⟩,
    fun x hx => proj_eq_self hx⟩
  simp only [forall_mem_image]
  exact fun x hx y hy => (hammingDist_proj_le s z x y).trans (hσ.2 x hx y hy)

/-- The faces of `VR(Q; r)`, for a coordinate subcube `Q` of dimension `r + 1`, have at most `2^r`
elements. -/
theorem card_le_of_mem_rips_subcube {s : Finset (Fin n)} (hs : #s = r + 1) {z : Point n}
    {σ : Finset (Point n)} (hσ : σ ∈ rips (subcube s z) r) : #σ ≤ 2 ^ r := by
  obtain ⟨h1, h2⟩ := (theorem_3_2_complex hs).1 hσ
  have h3 : Disjoint σ (σ.image (flip s)) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    exact h2 y hy hx
  have h4 := card_le_card (union_subset h1
    (image_subset_iff.2 fun x hx => flip_mem_subcube (h1 hx)))
  rw [card_union_of_disjoint h3, card_image_of_injective _ (flip_injective s), card_subcube, hs,
    pow_succ] at h4
  omega

/-- **Proposition 6.1 of arXiv:2611.20820** and **Theorem 1.3 (iii)**. Let `Q ⊆ Y` be a coordinate
subcube of dimension `r + 1`. The maps `H̃_d(VR(Q; r); ℤ) → H̃_d(VR(Y; r); ℤ)` have left inverses,
and `H̃_{2^r-1}(VR(Y; r); ℤ)` has `ℤ` as a direct summand. -/
theorem proposition_6_1 {s : Finset (Fin n)} (hs : #s = r + 1) {z : Point n}
    {Y : Finset (Point n)} (hY : subcube s z ⊆ Y) :
    (∀ d, ∃ p : redHomology (rips Y r) d →ₗ[ℤ] redHomology (rips (subcube s z) r) d,
        p ∘ₗ redHomologyMap (rips_subset_rips hY) d = LinearMap.id) ∧
      ∃ (i : ℤ →ₗ[ℤ] redHomology (rips Y r) (2 ^ r - 1))
        (p : redHomology (rips Y r) (2 ^ r - 1) →ₗ[ℤ] ℤ), p ∘ₗ i = LinearMap.id := by
  let _ := Point.order n
  have h1 : ∀ d, ∃ p : redHomology (rips Y r) d →ₗ[ℤ] redHomology (rips (subcube s z) r) d,
      p ∘ₗ redHomologyMap (rips_subset_rips hY) d = LinearMap.id := fun d => by
    refine exists_leftInverse_redHom_of_retraction (T := rips (subcube s z) r)
      (rips_subset_rips hY) (f := proj s z) (fun σ hσ => ?_)
      (fun σ hσ x hx => proj_eq_self (hσ.1 hx)) d
    convert (proposition_6_1_retraction s z).1 σ hσ
  refine ⟨h1, ?_⟩
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, b, ha, hb, -, h2, h3⟩ := exists_pairs_of_subset hs hi₀ (z := z) subset_rfl
  have hsub := subcube_mono (s.erase_subset i₀) z
  have hcard : #(subcube (s.erase i₀) z) = 2 ^ r - 1 + 1 := by
    rw [card_subcube, card_erase_of_mem hi₀, hs, Nat.sub_add_cancel Nat.one_le_two_pow]
    rfl
  obtain ⟨g, hg, hg'⟩ := exists_pairsDisjoint_of_isInducedMatching (G := farGraph n r) (by omega) h2
    fun i j hij => by simpa only [farGraph_adj, not_lt] using h3 i j hij
  obtain ⟨a', b', hab, hab'⟩ : ∃ a' b' : ℕ → Point n, PairsDisjoint a' b' (2 ^ r - 1 + 1) ∧
      ∀ σ, IsPartialTransversal a' b' (2 ^ r - 1 + 1) σ → σ ∈ rips (subcube s z) r := by
    refine ⟨a ∘ g, b ∘ g, by rwa [← hcard], fun σ hσ => ?_⟩
    rw [← hcard] at hσ
    obtain ⟨h4, h5⟩ := hg' σ hσ
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨j, rfl | rfl⟩ := h4 x hx
      · exact hsub (ha j)
      · exact hb j ▸ flip_mem_subcube (hsub (ha j))
    · simpa only [mem_independentFaces, farGraph_adj, not_lt] using h5
  obtain ⟨i, p, hp⟩ := exists_int_summand_of_crossPolytope hab hab' fun σ hσ => by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact card_le_of_mem_rips_subcube hs hσ
  obtain ⟨q, hq⟩ := h1 (2 ^ r - 1)
  refine ⟨redHomologyMap (rips_subset_rips hY) _ ∘ₗ i, p ∘ₗ q, ?_⟩
  refine LinearMap.ext fun x => ?_
  have h4 := LinearMap.congr_fun hq (i x)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h4
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h4]
  exact LinearMap.congr_fun hp x

/-! ### The largest degree with nonzero homology -/

/-- **Theorem 6.2 (c) of arXiv:2611.20820** for every pair `n > r` with `C(VR(I_n; r)) = 2^r`:
`H̃_{2^r-1}(VR(I_n; r); ℤ)` is a nonzero free abelian group of finite rank,
`H̃_i(VR(I_n; r); ℤ) = 0` for `i ≥ 2^r`, and the regularity of the face ring of `VR(I_n; r)` is
`2^r` over every field. -/
theorem theorem_6_2_c_of_collapsibilityNumber (k : Type*) [Field k] (h : r < n)
    (hc : collapsibilityNumber (cubeRips n r) = 2 ^ r) :
    Nontrivial (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      Module.Finite ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      Module.Free ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      (∀ i, 2 ^ r ≤ i → Subsingleton (redHomology (cubeRips n r) i)) ∧
      faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) = 2 ^ r := by
  let _ := Point.order n
  have hlow := isLowerSet_rips (univ : Finset (Point n)) r
  obtain ⟨s, hs⟩ := exists_card_eq h
  obtain ⟨-, i, p, hp⟩ := proposition_6_1 (r := r) hs (z := fun _ => false) (subset_univ _)
  have h1 : IsCollapsible (2 ^ r - 1 + 1) (cubeRips n r) := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact collapsibilityNumber_le_iff.1 (by rw [hc]; norm_cast)
  have h2 := h1.free_redHom hlow
  have h5 := theorem_3_2 k h
  refine ⟨⟨i 1, 0, fun h0 => ?_⟩, h2.2.1, h2.2.2, fun i hi => subsingleton_redHom_iff.2
    (h2.1 i (by have := Nat.one_le_two_pow (n := r); omega)),
      le_antisymm (h5.2.2.1.trans_le (h5.2.2.2.1.trans hc.le)) h5.2.1⟩
  have h3 : p (i 1) = 1 := LinearMap.congr_fun hp 1
  rw [h0] at h3
  exact zero_ne_one ((map_zero p).symm.trans h3)

/-- **Theorem 6.2 (c) and Theorem 1.3 (ii) of arXiv:2611.20820** for `r ≤ 2` or `n ≤ r + 2`: the
largest degree in which `VR(I_n; r)` has nonzero reduced integral homology is `2^r - 1`, and the
homology in this degree is free of finite rank. The regularity of the face ring is `2^r` over every
field. -/
theorem theorem_1_3_ii (k : Type*) [Field k] (hr : 1 ≤ r) (h : r < n) (hc : r ≤ 2 ∨ n ≤ r + 2) :
    Nontrivial (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      Module.Finite ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      Module.Free ℤ (redHomology (cubeRips n r) (2 ^ r - 1)) ∧
      (∀ i, 2 ^ r ≤ i → Subsingleton (redHomology (cubeRips n r) i)) ∧
      faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) = 2 ^ r :=
  theorem_6_2_c_of_collapsibilityNumber k h (theorem_1_1 k h (by omega)).2.2.1

/-- **Theorem 6.2 (a) of arXiv:2611.20820**, the homology and the regularity: for `n > r` and every
set `Y` of points, `H̃_i(VR(Y; r); ℤ) = 0` for all `i ≥ d`, and the regularity of the face ring of
`VR(Y; r)` is at most `d` over every field, for every natural number `d ≥ κ(n, r)` and, under
Hypothesis `(S_r)`, for every `d ≥ 2^(r+1) - 4` if `r ≥ 2`. -/
theorem theorem_6_2_a_of_hypothesisS (k : Type*) [Field k] (h : r < n) (hS : HypothesisS r)
    (Y : Finset (Point n)) {d : ℕ}
    (hd : kappa (cubeRips n r) ≤ d ∨ 2 ≤ r ∧ 2 ^ (r + 1) - 4 ≤ d) :
    (∀ i, d ≤ i → Subsingleton (redHomology (rips Y r) i)) ∧
      faceRingRegularity k (rips Y r) (isLowerSet_rips Y r) ≤ d := by
  have h0 : (1 : ℕ∞) ≤ kappa (cubeRips n r) := by
    refine le_iSup₂_of_le {origin n} (singleton_mem_rips.2 (mem_univ _)) ?_
    simp
  have h1 : 1 ≤ d ∧ thetaNumber (rips Y r) ≤ d := by
    rcases hd with hd | ⟨hr, hd⟩
    · have h2 := corollary_5_8_a n r
      exact ⟨by exact_mod_cast h0.trans hd, (thetaNumber_rips_mono (subset_univ Y)).trans
        (h2.2.1.trans (h2.2.2.trans hd))⟩
    · have h2 := theorem_5_7_of_hypothesisS ℚ hr h hS Y
      have h8 : 8 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r + 1)
      exact ⟨by omega, (h2.2.2.1.trans h2.2.2.2).trans (by exact_mod_cast hd)⟩
  refine ⟨subsingleton_redHomology (isLowerSet_rips Y r) h1.1 h1.2, ?_⟩
  have h3 := chain_rips k Y r
  rw [faceRingRegularity_eq k (isLowerSet_rips Y r) (empty_mem_rips Y r)]
  exact h3.1.trans (h3.2.1.trans h1.2)

/-- **Theorem 6.2 (a) of arXiv:2611.20820**, the homology and the regularity, with `(S_r)` proved.
-/
theorem theorem_6_2_a (k : Type*) [Field k] (h : r < n) (Y : Finset (Point n)) {d : ℕ}
    (hd : kappa (cubeRips n r) ≤ d ∨ 2 ≤ r ∧ 2 ^ (r + 1) - 4 ≤ d) :
    (∀ i, d ≤ i → Subsingleton (redHomology (rips Y r) i)) ∧
      faceRingRegularity k (rips Y r) (isLowerSet_rips Y r) ≤ d :=
  theorem_6_2_a_of_hypothesisS k h (hypothesisS r) Y hd

/-- **Theorem 6.2 (c) and Theorem 1.3 (ii) of arXiv:2611.20820** for `r = 3`, the part that does not
depend on the value of `C(VR(I_n; 3))`: for `n > 3` the group `H̃_7(VR(I_n; 3); ℤ)` is nonzero,
`H̃_i(VR(I_n; 3); ℤ) = 0` for `i ≥ 12`, and the regularity of the face ring of `VR(I_n; 3)` is at
least `8` and at most `12` over every field. -/
theorem theorem_6_2_c_scale_three (k : Type*) [Field k] (h : 3 < n) :
    Nontrivial (redHomology (cubeRips n 3) 7) ∧
      (∀ i, 12 ≤ i → Subsingleton (redHomology (cubeRips n 3) i)) ∧
      8 ≤ faceRingRegularity k (cubeRips n 3) (isLowerSet_rips univ 3) ∧
      faceRingRegularity k (cubeRips n 3) (isLowerSet_rips univ 3) ≤ 12 := by
  obtain ⟨s, hs⟩ := exists_card_eq h
  obtain ⟨-, i, p, hp⟩ := proposition_6_1 (r := 3) hs (z := fun _ => false) (subset_univ _)
  have h1 := theorem_6_2_a (r := 3) k h univ (d := 12) (Or.inr ⟨by norm_num, by norm_num⟩)
  have h2 := (theorem_3_2 k h).2.1
  norm_num at h2
  refine ⟨⟨i 1, 0, fun h0 => ?_⟩, h1.1, h2, h1.2⟩
  have h3 : p (i 1) = 1 := LinearMap.congr_fun hp 1
  exact zero_ne_one ((map_zero p).symm.trans ((congrArg p h0).symm.trans h3))

/-! ### Split injectivity -/

/-- **Theorem 6.3 (a) and Theorem 1.3 (iv) of arXiv:2611.20820**. Let `n > r ≥ 1`, and `r ≤ 2` or
`n ≤ r + 2`. For `Y' ⊆ Y` the map `H̃_{2^r-1}(VR(Y'; r); ℤ) → H̃_{2^r-1}(VR(Y; r); ℤ)` has a left
inverse, and its cokernel is free of finite rank. -/
theorem theorem_6_3_a (hr : 1 ≤ r) (h : r < n) (hc : r ≤ 2 ∨ n ≤ r + 2) {Y' Y : Finset (Point n)}
    (hY : Y' ⊆ Y) :
    (∃ p : redHomology (rips Y r) (2 ^ r - 1) →ₗ[ℤ] redHomology (rips Y' r) (2 ^ r - 1),
      p ∘ₗ redHomologyMap (rips_subset_rips hY) (2 ^ r - 1) = LinearMap.id) ∧
      Module.Finite ℤ (redHomology (rips Y r) (2 ^ r - 1) ⧸
        LinearMap.range (redHomologyMap (rips_subset_rips (r := r) hY) (2 ^ r - 1))) ∧
      Module.Free ℤ (redHomology (rips Y r) (2 ^ r - 1) ⧸
        LinearMap.range (redHomologyMap (rips_subset_rips (r := r) hY) (2 ^ r - 1))) := by
  have h2 : 2 ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hr
  have h1 : ∀ v : Point n, {v} ∈ cubeRips n r →
      IsCollapsible (2 ^ r - 1) (link (cubeRips n r) {v}) := fun v _ => by
    rw [link_cubeRips]
    refine (thetaNumber_le_iff.1 ((thetaNumber_rips_le_of_isometry
      (f := Point.flip (diff v (origin n))) (fun x y => hammingDist_flip_flip _ x y)
      (fun x hx => flip_mem_punctured hx) r).trans ?_)).isCollapsible (isLowerSet_rips _ r)
    exact (lemma_4_7 ℚ h (by omega)).2.2.2.le
  have h3 : ∀ Z : Finset (Point n), rips Z r = induced (cubeRips n r) Z :=
    fun Z => rips_eq_induced Z r
  have h4 := isLowerSet_rips (univ : Finset (Point n)) r
  have key : ∀ (A B : Set (Finset (Point n))) (hAB : A ⊆ B), A = induced (cubeRips n r) Y' →
      B = induced (cubeRips n r) Y → ∀ d, d = 2 ^ r - 1 →
      (∃ p : redHomology B d →ₗ[ℤ] redHomology A d, p ∘ₗ redHomologyMap hAB d = LinearMap.id) ∧
        Module.Finite ℤ (redHomology B d ⧸ LinearMap.range (redHomologyMap hAB d)) ∧
        Module.Free ℤ (redHomology B d ⧸ LinearMap.range (redHomologyMap hAB d)) := by
    rintro A B hAB rfl rfl d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    refine @exists_leftInverse_redHom_induced (Point n) (Point.order n) _ h4 m (fun v hv => ?_)
      _ _ hAB hY
    rw [hd]
    convert h1 v hv
    rfl
  exact key _ _ (rips_subset_rips hY) (h3 Y') (h3 Y) _ rfl

/-- **Theorem 6.3 (b) of arXiv:2611.20820**. Let `n > r ≥ 1`, and `r ≤ 2` or `n ≤ r + 2`. If `Y` has
a subset `Y'` such that `H̃_{2^r-1}(VR(Y'; r); ℤ) ≠ 0`, for instance a coordinate subcube of
dimension `r + 1` (`proposition_6_1`), then `H̃_{2^r-1}(VR(Y; r); ℤ) ≠ 0`, and `2^r - 1` is the
largest degree in which `VR(Y; r)` has nonzero reduced homology. -/
theorem theorem_6_3_b (hr : 1 ≤ r) (h : r < n) (hc : r ≤ 2 ∨ n ≤ r + 2) {Y' Y : Finset (Point n)}
    (hY : Y' ⊆ Y) (hY' : Nontrivial (redHomology (rips Y' r) (2 ^ r - 1))) :
    Nontrivial (redHomology (rips Y r) (2 ^ r - 1)) ∧
      ∀ i, 2 ^ r ≤ i → Subsingleton (redHomology (rips Y r) i) := by
  obtain ⟨⟨p, hp⟩, -⟩ := theorem_6_3_a hr h hc hY
  refine ⟨Function.Injective.nontrivial (f := redHomologyMap (rips_subset_rips hY) (2 ^ r - 1))
    (Function.LeftInverse.injective (g := p) fun x => LinearMap.congr_fun hp x), ?_⟩
  refine subsingleton_redHomology (isLowerSet_rips Y r) Nat.one_le_two_pow
    ((thetaNumber_rips_mono (subset_univ Y)).trans ?_)
  exact_mod_cast (theorem_1_1 ℚ h (by omega)).2.2.2.le

end HypercubeRips

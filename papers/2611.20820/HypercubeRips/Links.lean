module

public import HypercubeRips.Matching
public import TopComb.Leray.LerayVertexLinks
public import TopComb.Leray.Relabel

@[expose] public section

/-!
# Monotonicity in the dimension, and vertex links

Sections 3.4 and 3.5 of arXiv:2611.20820.

* `HypercubeRips.proposition_3_8`: the invariants of `VR(I_n; r)` and `H_{n,r}` are monotone in `n`,
  and `HypercubeRips.proposition_3_8_consequence`: one bound `θ(VR(I_N; r)) ≤ 2^r` gives all
  invariants for `r < n ≤ N`.
* `HypercubeRips.punctured n r`: the punctured ball `B*_{n,r}`.
* `HypercubeRips.proposition_3_9`: the invariants of `VR(I_n; r)` and of `VR(B*_{n,r}; r)` differ by
  at most one.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

variable {m n r : ℕ}

/-! ### Distance-preserving maps -/

/-- A map that preserves the distance is injective. -/
theorem injective_of_isometry {f : Point m → Point n}
    (hf : ∀ x y, hammingDist (f x) (f y) = hammingDist x y) : Function.Injective f :=
  fun x y h => by
  rw [← hammingDist_eq_zero, ← hf, h, hammingDist_self]

theorem rips_eq_induced_image {f : Point m → Point n}
    (hf : ∀ x y, hammingDist (f x) (f y) = hammingDist x y) {Y : Finset (Point m)}
    {Y' : Finset (Point n)} (hY : ∀ x ∈ Y, f x ∈ Y') (r : ℕ) :
    rips Y r = induced {s | s.image f ∈ rips Y' r} Y := by
  ext s
  simp only [mem_induced, Set.mem_ofPred_eq, mem_rips, forall_mem_image, hf, image_subset_iff]
  exact ⟨fun h => ⟨⟨fun x hx => hY x (h.1 hx), h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem isLowerSet_setOf_image_mem (f : Point m → Point n) (Y : Finset (Point n)) (r : ℕ) :
    IsLowerSet {s : Finset (Point m) | s.image f ∈ rips Y r} :=
  fun _ _ h hs => isLowerSet_rips Y r (image_subset_image h) hs

/-- The theta-number of `VR(Y; r)` is at most that of `VR(Y'; r)` if `Y` has a distance-preserving
map to `Y'`. -/
theorem thetaNumber_rips_le_of_isometry {f : Point m → Point n}
    (hf : ∀ x y, hammingDist (f x) (f y) = hammingDist x y) {Y : Finset (Point m)}
    {Y' : Finset (Point n)} (hY : ∀ x ∈ Y, f x ∈ Y') (r : ℕ) :
    thetaNumber (rips Y r) ≤ thetaNumber (rips Y' r) := by
  rw [rips_eq_induced_image hf hY]
  refine (thetaNumber_induced_le (isLowerSet_setOf_image_mem f Y' r) Y).trans ?_
  exact le_iInf₂ fun _ h =>
    thetaNumber_le_iff.2 (h.comap (injective_of_isometry hf) (isLowerSet_rips Y' r))

/-- The Leray number of `VR(Y; r)` is at most that of `VR(Y'; r)` if `Y` has a distance-preserving
map to `Y'`. -/
theorem leray_rips_le_of_isometry (k : Type*) [CommRing k] {f : Point m → Point n}
    (hf : ∀ x y, hammingDist (f x) (f y) = hammingDist x y) {Y : Finset (Point m)}
    {Y' : Finset (Point n)} (hY : ∀ x ∈ Y, f x ∈ Y') (r : ℕ) :
    leray k (rips Y r) ≤ leray k (rips Y' r) := by
  let _ := Point.order m
  let _ := Point.order n
  rw [rips_eq_induced_image hf hY]
  refine (lerayNumber_induced_le _ Y).trans ?_
  refine le_iInf₂ fun _ h => IsLeray.lerayNumber_le ?_
  have e : {s : Finset (Point m) | s.image f ∈ rips Y' r} = Leray.preimage f (rips Y' r) := by
    ext s
    simp only [Leray.preimage, Set.mem_ofPred_eq]
    convert Iff.rfl
  exact e ▸ h.preimage (injective_of_isometry hf)

/-- The collapsibility number of `VR(Y; r)` is at most that of `VR(Y'; r)` if `Y` has a
distance-preserving map to `Y'`. -/
theorem collapsibilityNumber_rips_le_of_isometry {f : Point m → Point n}
    (hf : ∀ x y, hammingDist (f x) (f y) = hammingDist x y) {Y : Finset (Point m)}
    {Y' : Finset (Point n)} (hY : ∀ x ∈ Y, f x ∈ Y') (r : ℕ) :
    collapsibilityNumber (rips Y r) ≤ collapsibilityNumber (rips Y' r) := by
  rw [rips_eq_induced_image hf hY]
  refine le_iInf₂ fun _ h => iInf₂_le _ ?_
  exact (h.setOf_image_mem (isLowerSet_rips Y' r) (injective_of_isometry hf)).induced
    (isLowerSet_setOf_image_mem f Y' r) Y

/-! ### Monotonicity in the dimension -/

/-- The slice `α ↦ α0` of the cube. -/
def slice (x : Point n) : Point (n + 1) := Fin.snoc x false

theorem hammingDist_snoc (x y : Point n) (s t : Bool) :
    hammingDist (Fin.snoc x s : Point (n + 1)) (Fin.snoc y t) =
      hammingDist x y + if s = t then 0 else 1 := by
  rw [hammingDist_eq_card, hammingDist_eq_card, card_filter, card_filter, Fin.sum_univ_castSucc]
  by_cases h : s = t <;> simp [h]

theorem hammingDist_slice (x y : Point n) : hammingDist (slice x) (slice y) = hammingDist x y := by
  simp [slice, hammingDist_snoc]

theorem farGraph_eq_comap (n r : ℕ) : farGraph n r = (farGraph (n + 1) r).comap slice := by
  ext x y
  simp [farGraph_adj, hammingDist_slice]

/-- **Proposition 3.8 of arXiv:2611.20820**: `im(H_{n,r})`, `L_k(VR(I_n; r))`, `C(VR(I_n; r))`,
`θ(VR(I_n; r))`, `d'(VR(I_n; r))` and `cochord(H_{n,r})` are monotone in `n`. -/
theorem proposition_3_8 (k : Type*) [CommRing k] (n r : ℕ) :
    inducedMatchingNumber (farGraph n r) ≤ inducedMatchingNumber (farGraph (n + 1) r) ∧
      leray k (cubeRips n r) ≤ leray k (cubeRips (n + 1) r) ∧
      collapsibilityNumber (cubeRips n r) ≤ collapsibilityNumber (cubeRips (n + 1) r) ∧
      thetaNumber (cubeRips n r) ≤ thetaNumber (cubeRips (n + 1) r) ∧
      lewNumber (cubeRips n r) ≤ lewNumber (cubeRips (n + 1) r) ∧
      cochordalCoverNumber (farGraph n r) ≤ cochordalCoverNumber (farGraph (n + 1) r) := by
  have h : ∀ x ∈ (univ : Finset (Point n)), slice x ∈ (univ : Finset (Point (n + 1))) :=
    fun _ _ => mem_univ _
  refine ⟨?_, leray_rips_le_of_isometry k hammingDist_slice h r,
    collapsibilityNumber_rips_le_of_isometry hammingDist_slice h r,
    thetaNumber_rips_le_of_isometry hammingDist_slice h r, ?_, ?_⟩
  · rw [farGraph_eq_comap]
    exact inducedMatchingNumber_comap_le _ _
  · rw [proposition_3_1_flag, proposition_3_1_flag]
    refine ENat.forall_natCast_le_iff_le.1 fun c hc => ?_
    by_contra hcon
    have h1 : ¬ lewNumber (independentFaces (farGraph n r)) ≤ (c - 1 : ℕ) ∨ c = 0 := by
      rcases c with _ | c
      · exact .inr rfl
      · left
        rw [not_le]
        exact lt_of_lt_of_le (by norm_cast; omega) hc
    rcases h1 with h1 | rfl
    · rw [lewNumber_le_iff] at h1
      push Not at h1
      obtain ⟨d, v, τ, hv, hd⟩ := h1
      obtain ⟨p, q, hp, h2, h3, h4⟩ :=
        (exists_isExclusionSequence_independentFaces_iff _).1 ⟨v, τ, hv⟩
      obtain ⟨v', τ', hv'⟩ :=
        (exists_isExclusionSequence_independentFaces_iff (farGraph (n + 1) r)).2
          ⟨slice ∘ p, slice ∘ q, (injective_of_isometry hammingDist_slice).comp hp,
            fun i j => by simpa [farGraph_adj, hammingDist_slice] using h2 i j,
            fun i => by simpa [farGraph_adj, hammingDist_slice] using h3 i,
            fun i j hij => by simpa [farGraph_adj, hammingDist_slice] using h4 i j hij⟩
      refine hcon (le_trans ?_ hv'.le_lewNumber)
      norm_cast
      omega
    · simp at hcon
  · rw [farGraph_eq_comap]
    exact cochordalCoverNumber_comap_le _ _

/-- The theta-number of `VR(I_n; r)` is monotone in `n`. -/
theorem thetaNumber_cubeRips_mono (r : ℕ) : Monotone fun n => thetaNumber (cubeRips n r) :=
  monotone_nat_of_le_succ fun n => (proposition_3_8 ℤ n r).2.2.2.1

/-- If `θ(VR(I_n; r)) ≤ 2^r` and `r < n`, then the Leray number, the collapsibility number and the
theta-number of `VR(I_n; r)` are `2^r`. -/
theorem eq_two_pow_of_thetaNumber_le (k : Type*) [Field k] (h : r < n)
    (hθ : thetaNumber (cubeRips n r) ≤ 2 ^ r) :
    faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) = 2 ^ r ∧
      leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧
      thetaNumber (cubeRips n r) = 2 ^ r := by
  obtain ⟨-, h1, h2, h3, h4⟩ := theorem_3_2 k h
  rw [h2] at h1 ⊢
  have h5 := le_antisymm (h3.trans (h4.trans hθ)) h1
  exact ⟨h5, h5, le_antisymm (h4.trans hθ) (h1.trans h3),
    le_antisymm hθ (h1.trans (h3.trans h4))⟩

/-- **Proposition 3.8 of arXiv:2611.20820**, the consequence: if `θ(VR(I_N; r)) ≤ 2^r`, then
`L_k(VR(I_n; r)) = C(VR(I_n; r)) = θ(VR(I_n; r)) = 2^r` for `r < n ≤ N`. -/
theorem proposition_3_8_consequence (k : Type*) [Field k] {N : ℕ}
    (hθ : thetaNumber (cubeRips N r) ≤ 2 ^ r) (h : r < n) (hN : n ≤ N) :
    leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧
      thetaNumber (cubeRips n r) = 2 ^ r :=
  (eq_two_pow_of_thetaNumber_le k h ((thetaNumber_cubeRips_mono r hN).trans hθ)).2

/-! ### Vertex links -/

/-- The point `0` of the cube. -/
def origin (n : ℕ) : Point n := fun _ => false

/-- The **punctured Hamming ball** `B*_{n,r}`: the points different from `0` at distance at most `r`
from `0`. -/
def punctured (n r : ℕ) : Finset (Point n) := {x | x ≠ origin n ∧ hammingDist (origin n) x ≤ r}

theorem mem_punctured {x : Point n} :
    x ∈ punctured n r ↔ x ≠ origin n ∧ hammingDist (origin n) x ≤ r := by simp [punctured]

/-- The link of a vertex `v` of `VR(I_n; r)` is the Vietoris–Rips complex of the punctured ball with
centre `v`. -/
theorem link_cubeRips (r : ℕ) (v : Point n) :
    link (cubeRips n r) {v} = rips {x | x ≠ v ∧ hammingDist v x ≤ r} r := by
  ext s
  simp only [mem_link, disjoint_singleton_right, mem_cubeRips, mem_rips, subset_iff, mem_filter,
    mem_univ, true_and, mem_union, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => ⟨fun e => h1 (e ▸ hx), h2 v (.inr rfl) x (.inl hx)⟩,
      fun x hx y hy => h2 x (.inl hx) y (.inl hy)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun hv => (h1 hv).1 rfl, ?_⟩
    rintro x (hx | rfl) y (hy | rfl)
    · exact h2 x hx y hy
    · exact hammingDist_comm y x ▸ (h1 hx).2
    · exact (h1 hy).2
    · simp

/-- The translation that maps `v` to `0` maps the punctured ball with centre `v` to `B*_{n,r}`. -/
theorem flip_mem_punctured {v x : Point n} (hx : x ∈ ({x | x ≠ v ∧ hammingDist v x ≤ r} :
    Finset (Point n))) : flip (diff v (origin n)) x ∈ punctured n r := by
  obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
  have h : flip (diff v (origin n)) v = origin n := flip_diff _ _
  refine mem_punctured.2 ⟨fun e => h1 (flip_injective _ (e.trans h.symm)), ?_⟩
  exact ((congrArg (hammingDist · (flip (diff v (origin n)) x)) h).symm.trans
    (hammingDist_flip_flip _ _ _)).trans_le h2

/-- There are `2^r - 1` pairs of points of `B*_{n,r}` that form an induced matching of `H_{n,r}`,
for `r < n`: the antipodal pairs of a coordinate subcube through `0`, without the pair of `0`. -/
theorem exists_pairs_punctured (h : r < n) : ∃ a b : Fin (2 ^ r - 1) → Point n,
    (∀ i, a i ∈ punctured n r) ∧ (∀ i, b i ∈ punctured n r) ∧
      (∀ i, r < hammingDist (a i) (b i)) ∧ ∀ i j, i ≠ j → hammingDist (a i) (a j) ≤ r ∧
        hammingDist (a i) (b j) ≤ r ∧ hammingDist (b i) (b j) ≤ r := by
  obtain ⟨s, hs⟩ := exists_card_eq h
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, b, ha, hb, -, h1, h2⟩ := exists_pairs_of_subset hs hi₀
    (erase_subset (origin n) (subcube (s.erase i₀) (origin n)))
  have hcard : #((subcube (s.erase i₀) (origin n)).erase (origin n)) = 2 ^ r - 1 := by
    rw [card_erase_of_mem (self_mem_subcube _ _), card_subcube, card_erase_of_mem hi₀, hs,
      Nat.add_sub_cancel]
  have hsub := subcube_mono (s.erase_subset i₀) (origin n)
  have ha' : ∀ i, a i ≠ origin n ∧ a i ∈ subcube (s.erase i₀) (origin n) :=
    fun i => mem_erase.1 (ha i)
  have h3 : ∀ x ∈ subcube s (origin n), x ≠ origin n → x ≠ flip s (origin n) →
      x ∈ punctured n r := fun x hx h0 h4 => by
    refine mem_punctured.2 ⟨h0, not_lt.1 fun hcon => h4 ?_⟩
    exact (theorem_3_2_matching hs (self_mem_subcube _ _) hx).1 hcon
  rw [← hcard]
  refine ⟨a, b, fun i => h3 _ (hsub (ha' i).2) (ha' i).1 ?_,
    fun i => h3 _ (hb i ▸ flip_mem_subcube (hsub (ha' i).2)) ?_ ?_, h1, h2⟩
  · intro e
    have h5 := mem_subcube.1 (ha' i).2 i₀ (notMem_erase _ _)
    rw [e, flip_apply, ite_eq_left hi₀] at h5
    simp at h5
  · intro e
    have h5 := mem_subcube.1 (ha' i).2 i₀ (notMem_erase _ _)
    have h6 := congrFun e i₀
    rw [hb, flip_apply, ite_eq_left hi₀, h5] at h6
    simp at h6
  · intro e
    rw [hb] at e
    exact (ha' i).1 (flip_injective s e)

/-- **Proposition 3.9 of arXiv:2611.20820**: for `r < n`, `Δ = VR(I_n; r)` and
`P = VR(B*_{n,r}; r)`, `2^r - 1 ≤ L_k(P) ≤ L_k(Δ) ≤ L_k(P) + 1` and
`2^r - 1 ≤ θ(P) ≤ θ(Δ) ≤ θ(P) + 1`. -/
theorem proposition_3_9 (k : Type*) [Field k] (h : r < n) :
    (((2 ^ r - 1 : ℕ) : ℕ∞) ≤ leray k (rips (punctured n r) r) ∧
      leray k (rips (punctured n r) r) ≤ leray k (cubeRips n r) ∧
      leray k (cubeRips n r) ≤ leray k (rips (punctured n r) r) + 1) ∧
    ((2 ^ r - 1 : ℕ) : ℕ∞) ≤ thetaNumber (rips (punctured n r) r) ∧
      thetaNumber (rips (punctured n r) r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤ thetaNumber (rips (punctured n r) r) + 1 := by
  have key : ((2 ^ r - 1 : ℕ) : ℕ∞) ≤ leray k (rips (punctured n r) r) := by
    obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_pairs_punctured h
    exact le_leray_rips k ha hb h1 h2
  have h1 := chain_rips k (punctured n r) r
  refine ⟨⟨key, ?_, ?_⟩, key.trans (h1.1.trans h1.2.1), thetaNumber_rips_mono (subset_univ _), ?_⟩
  · exact leray_rips_le_of_isometry k (f := id) (fun _ _ => rfl) (fun _ _ => mem_univ _) r
  · refine @lerayNumber_le_add_one_of_forall_link (Point n) (Point.order n) k _ _
      (isLowerSet_rips univ r) _ fun v _ => ?_
    have h2 := leray_rips_le_of_isometry k (hammingDist_flip_flip _)
      (fun x hx => flip_mem_punctured (r := r) (v := v) hx) r
    rw [← link_cubeRips] at h2
    convert h2 using 1
    unfold leray cubeRips
    congr!
  · rcases eq_or_ne (thetaNumber (rips (punctured n r) r)) ⊤ with h2 | h2
    · simp [h2]
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h2
      rw [← hd]
      refine thetaNumber_le_iff.2 (thetaLE_of_forall_link (isLowerSet_rips univ r)
        (Set.toFinite _) (empty_mem_rips _ _) fun v _ => thetaNumber_le_iff.1 ?_)
      rw [hd]
      rw [link_cubeRips]
      exact thetaNumber_rips_le_of_isometry (hammingDist_flip_flip _)
        (fun x hx => flip_mem_punctured (r := r) (v := v) hx) r

/-- **Proposition 3.9 of arXiv:2611.20820**, part (a): if `θ(VR(B*_{n,r}; r)) = 2^r - 1`, then
`L_k(VR(I_n; r)) = C(VR(I_n; r)) = θ(VR(I_n; r)) = 2^r`. -/
theorem proposition_3_9_a (k : Type*) [Field k] (h : r < n)
    (hP : thetaNumber (rips (punctured n r) r) = (2 ^ r - 1 : ℕ)) :
    leray k (cubeRips n r) = 2 ^ r ∧ collapsibilityNumber (cubeRips n r) = 2 ^ r ∧
      thetaNumber (cubeRips n r) = 2 ^ r := by
  refine (eq_two_pow_of_thetaNumber_le k h ?_).2
  refine (proposition_3_9 k h).2.2.2.trans ?_
  rw [hP]
  have := Nat.one_le_two_pow (n := r)
  exact_mod_cast (Nat.sub_add_cancel this).le

/-- **Proposition 3.9 of arXiv:2611.20820**, part (b): if `θ(VR(I_n; r)) = 2^r`, then
`θ(VR(B*_{n,r}; r))` is `2^r - 1` or `2^r`. -/
theorem proposition_3_9_b (h : r < n) (hΔ : thetaNumber (cubeRips n r) = 2 ^ r) :
    thetaNumber (rips (punctured n r) r) = (2 ^ r - 1 : ℕ) ∨
      thetaNumber (rips (punctured n r) r) = 2 ^ r := by
  obtain ⟨-, h1, h2, -⟩ := proposition_3_9 ℚ h
  rw [hΔ] at h2
  have h3 : thetaNumber (rips (punctured n r) r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ h2
    exact_mod_cast ENat.natCast_ne_top (2 ^ r)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h3
  rw [← hd] at h1 h2 ⊢
  norm_cast at h1 h2 ⊢
  omega

end HypercubeRips

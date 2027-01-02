module

public import HypercubeRips.Invariants
public import TopComb.Combinatorics.SkewHammingPairs

@[expose] public section

/-!
# Coordinate subcubes and the induced matching number

Section 3.2 of arXiv:2611.20820.

* `HypercubeRips.subcube s z`: the coordinate subcube through `z` with the free coordinates `s`.
* `HypercubeRips.theorem_3_2`: an `(r+1)`-dimensional coordinate subcube induces in `H_{n,r}` a
  perfect matching, and `2^r ≤ im(H_{n,r})`,
  `2^r ≤ L_k(VR(I_n; r)) ≤ C(VR(I_n; r)) ≤ θ(VR(I_n; r))`.
* `HypercubeRips.theorem_3_3`: the two-sided set-pair theorem of Alon, Jin and Sudakov for the
  Hamming distance.
* `HypercubeRips.corollary_3_4`: `im(H_{n,r}) = 2^r` for `n > r`.
* `HypercubeRips.corollary_3_5`, `HypercubeRips.corollary_3_5_sharp`: the colorful diameter theorem.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

/-! ### Coordinate subcubes -/

/-- The **coordinate subcube** through `z` with the set `s` of free coordinates; its dimension
is `#s`. -/
def subcube (s : Finset (Fin n)) (z : Point n) : Finset (Point n) := {x | ∀ i ∉ s, x i = z i}

theorem mem_subcube {s : Finset (Fin n)} {z x : Point n} :
    x ∈ subcube s z ↔ ∀ i ∉ s, x i = z i := by simp [subcube]

theorem self_mem_subcube (s : Finset (Fin n)) (z : Point n) : z ∈ subcube s z :=
  mem_subcube.2 fun _ _ => rfl

theorem flip_mem_subcube {s : Finset (Fin n)} {z x : Point n} (hx : x ∈ subcube s z) :
    flip s x ∈ subcube s z :=
  mem_subcube.2 fun i hi => by rw [flip_apply, ite_eq_right hi, mem_subcube.1 hx i hi]

theorem diff_subset_of_mem_subcube {s : Finset (Fin n)} {z x y : Point n} (hx : x ∈ subcube s z)
    (hy : y ∈ subcube s z) : diff x y ⊆ s := fun i hi => by
  by_contra hcon
  exact mem_diff.1 hi ((mem_subcube.1 hx i hcon).trans (mem_subcube.1 hy i hcon).symm)

theorem subcube_mono {s t : Finset (Fin n)} (h : s ⊆ t) (z : Point n) :
    subcube s z ⊆ subcube t z := fun _ hx =>
  mem_subcube.2 fun i hi => mem_subcube.1 hx i fun hs => hi (h hs)

/-- A subcube of dimension `k` has `2^k` points. -/
theorem card_subcube (s : Finset (Fin n)) (z : Point n) : #(subcube s z) = 2 ^ #s := by
  rw [← card_powerset]
  refine card_nbij' (fun x => diff z x) (fun t => flip t z) (fun x hx => ?_) (fun t ht => ?_)
    (fun x _ => flip_diff z x) fun t _ => diff_flip t z
  · exact mem_coe.2 (mem_powerset.2
      (diff_subset_of_mem_subcube (self_mem_subcube s z) (mem_coe.1 hx)))
  · refine mem_coe.2 (mem_subcube.2 fun i hi => ?_)
    change flip t z i = z i
    rw [flip_apply, ite_eq_right fun h => hi (mem_powerset.1 (mem_coe.1 ht) h)]

/-- **Theorem 3.2 of arXiv:2611.20820**, the matching: in a coordinate subcube of dimension `r + 1`
two points are adjacent in `H_{n,r}` if and only if they are antipodal in the subcube. So `H_{n,r}`
induces a perfect matching on the `2^(r+1)` points of the subcube. -/
theorem theorem_3_2_matching {s : Finset (Fin n)} (hs : #s = r + 1) {z x y : Point n}
    (hx : x ∈ subcube s z) (hy : y ∈ subcube s z) :
    (farGraph n r).Adj x y ↔ y = flip s x := by
  rw [farGraph_adj, ← card_diff]
  constructor
  · intro h
    rw [← eq_of_subset_of_card_le (diff_subset_of_mem_subcube hx hy) (by omega), flip_diff]
  · rintro rfl
    rw [diff_flip]
    omega

/-- **Theorem 3.2 of arXiv:2611.20820**, the complex: the faces of `VR(Q; r)`, for a coordinate
subcube `Q` of dimension `r + 1`, are the sets that contain no antipodal pair of `Q`. So `VR(Q; r)`
is the boundary of the cross-polytope of dimension `2^r`. -/
theorem theorem_3_2_complex {s : Finset (Fin n)} (hs : #s = r + 1) {z : Point n}
    {σ : Finset (Point n)} :
    σ ∈ rips (subcube s z) r ↔ σ ⊆ subcube s z ∧ ∀ x ∈ σ, flip s x ∉ σ := by
  rw [mem_rips]
  refine and_congr_right fun h => ⟨fun h1 x hx hx' => ?_, fun h1 x hx y hy => ?_⟩
  · have := h1 x hx _ hx'
    rw [hammingDist_flip] at this
    omega
  · by_contra hcon
    have := (theorem_3_2_matching hs (h hx) (h hy)).1 (not_le.1 hcon)
    exact h1 x hx (this ▸ hy)

/-- A set `T` of points of a facet of a coordinate subcube of dimension `r + 1` gives an induced
matching of `H_{n,r}` with the edges `{x, x̄}`, `x ∈ T`, where `x̄` is the antipode in the subcube.
-/
theorem exists_pairs_of_subset {s : Finset (Fin n)} (hs : #s = r + 1) {i₀ : Fin n} (hi₀ : i₀ ∈ s)
    {z : Point n} {T : Finset (Point n)} (hT : T ⊆ subcube (s.erase i₀) z) :
    ∃ a b : Fin #T → Point n, (∀ i, a i ∈ T) ∧ (∀ i, b i = flip s (a i)) ∧
      Function.Injective a ∧ (∀ i, r < hammingDist (a i) (b i)) ∧
      ∀ i j, i ≠ j → hammingDist (a i) (a j) ≤ r ∧ hammingDist (a i) (b j) ≤ r ∧
        hammingDist (b i) (b j) ≤ r := by
  have hsub := (subcube_mono (s.erase_subset i₀) z)
  have h1 : ∀ x ∈ T, ∀ y ∈ T, hammingDist x y ≤ r := fun x hx y hy => by
    have := card_le_card (diff_subset_of_mem_subcube (hT hx) (hT hy))
    rw [card_erase_of_mem hi₀, card_diff] at this
    omega
  have hinj : Function.Injective fun i => (T.equivFin.symm i : Point n) :=
    Subtype.val_injective.comp T.equivFin.symm.injective
  refine ⟨fun i => T.equivFin.symm i, fun i => flip s (T.equivFin.symm i),
    fun i => (T.equivFin.symm i).2, fun _ => rfl, hinj, fun i => ?_, fun i j hij => ⟨?_, ?_, ?_⟩⟩
  · rw [hammingDist_flip]
    omega
  · exact h1 _ (T.equivFin.symm i).2 _ (T.equivFin.symm j).2
  · by_contra hcon
    have := (theorem_3_2_matching hs (hsub (hT (T.equivFin.symm i).2))
      (flip_mem_subcube (hsub (hT (T.equivFin.symm j).2)))).1 (not_le.1 hcon)
    exact hij (hinj (flip_injective s this).symm)
  · rw [hammingDist_flip_flip]
    exact h1 _ (T.equivFin.symm i).2 _ (T.equivFin.symm j).2

/-- There is a coordinate subcube of dimension `r + 1` for `r < n`. -/
theorem exists_card_eq (h : r < n) : ∃ s : Finset (Fin n), #s = r + 1 := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r + 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨s, hs⟩

/-- **Theorem 3.2 of arXiv:2611.20820**, the lower bounds: if `VR(Y; r)` contains a coordinate
subcube of dimension `r + 1`, its Leray number is at least `2^r`. -/
theorem two_pow_le_leray_of_subcube (k : Type*) [CommRing k] [Nontrivial k] {Y : Finset (Point n)}
    {s : Finset (Fin n)} (hs : #s = r + 1) {z : Point n} (hY : subcube s z ⊆ Y) :
    2 ^ r ≤ leray k (rips Y r) := by
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, b, ha, hb, -, h1, h2⟩ := exists_pairs_of_subset hs hi₀ (z := z) subset_rfl
  have hsub := (subcube_mono (s.erase_subset i₀) z)
  have := le_leray_rips k (fun i => hY (hsub (ha i)))
    (fun i => hY (hb i ▸ flip_mem_subcube (hsub (ha i)))) h1 h2
  rw [card_subcube, card_erase_of_mem hi₀, hs] at this
  exact_mod_cast this

/-- **Theorem 3.2 of arXiv:2611.20820**, the lower bounds for `n > r`: `2^r ≤ im(H_{n,r})`, and
`2^r ≤ reg(S/I) = L_k(VR(I_n; r)) ≤ C(VR(I_n; r)) ≤ θ(VR(I_n; r))` for every field `k`. -/
theorem theorem_3_2 (k : Type*) [Field k] (h : r < n) :
    2 ^ r ≤ inducedMatchingNumber (farGraph n r) ∧
      2 ^ r ≤ faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) ∧
      faceRingRegularity k (cubeRips n r) (isLowerSet_rips univ r) = leray k (cubeRips n r) ∧
      leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) := by
  obtain ⟨s, hs⟩ := exists_card_eq h
  have h1 := faceRingRegularity_eq k (isLowerSet_rips (univ : Finset (Point n)) r)
    (empty_mem_rips _ _)
  have h2 := chain_rips k (univ : Finset (Point n)) r
  refine ⟨?_, h1 ▸ two_pow_le_leray_of_subcube k hs (z := fun _ => false) (subset_univ _), h1,
    h2.1, h2.2.1⟩
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, b, ha, hb, -, h1, h2⟩ :=
    exists_pairs_of_subset hs hi₀ (z := fun _ => false) subset_rfl
  have := (le_inducedMatchingNumber_iff (G := farGraph n r)).2 ⟨a, b, h1, fun i j hij => by
    simpa only [farGraph_adj, not_lt] using h2 i j hij⟩
  rw [card_subcube, card_erase_of_mem hi₀, hs] at this
  exact_mod_cast this

/-! ### The induced matching number -/

/-- **The set-pair theorem of Alon, Jin and Sudakov for the Hamming distance** (Theorem 3.3 of
arXiv:2611.20820). -/
theorem theorem_3_3 {A : Type*} [DecidableEq A] {n m t : ℕ} (a b : Fin m → Fin n → A)
    (h : ∀ i, t + 1 ≤ hammingDist (a i) (b i))
    (h' : ∀ i j, i ≠ j → hammingDist (a i) (b j) ≤ t) : m ≤ 2 ^ (t + 1) :=
  card_le_two_pow_of_hammingDist a b h h'

/-- An induced matching of `H_{n,r}` has at most `2^r` edges. -/
theorem card_le_of_pairs {m : ℕ} {a b : Fin m → Point n}
    (hab : ∀ i, r < hammingDist (a i) (b i))
    (h : ∀ i j, i ≠ j → hammingDist (a i) (a j) ≤ r ∧ hammingDist (a i) (b j) ≤ r ∧
      hammingDist (b i) (b j) ≤ r) : m ≤ 2 ^ r := by
  have key := theorem_3_3 (t := r) (Fin.append a b) (Fin.append b a) (fun i => ?_)
    fun i j hij => ?_
  · rw [pow_succ] at key
    omega
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hab i
    · exact hammingDist_comm (b i) (a i) ▸ hab i
  · revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact (h i j fun e => hij (e ▸ rfl)).2.1
    · rcases eq_or_ne i j with rfl | e
      · simp
      · exact (h i j e).1
    · rcases eq_or_ne i j with rfl | e
      · simp
      · exact (h i j e).2.2
    · rw [hammingDist_comm]
      exact (h j i fun e => hij (e ▸ rfl)).2.1

/-- **Corollary 3.4 of arXiv:2611.20820**: the induced matching number of `H_{n,r}` is `2^r` for all
`n > r ≥ 0`. -/
theorem corollary_3_4 (h : r < n) : inducedMatchingNumber (farGraph n r) = 2 ^ r := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun m hm => ?_) (theorem_3_2 ℚ h).1
  obtain ⟨a, b, h1, h2⟩ := le_inducedMatchingNumber_iff.1 hm
  have := card_le_of_pairs (r := r) h1 fun i j hij => by
    simpa only [farGraph_adj, not_lt] using h2 i j hij
  exact_mod_cast this

/-- **Corollary 3.5 of arXiv:2611.20820** (colorful diameter theorem). Let `V₀, …, V_{2^r}` be
nonempty sets of points of the cube such that every choice of points `vᵢ ∈ Vᵢ` has diameter at most
`r`. Then some `Vᵢ` has diameter at most `r`. -/
theorem corollary_3_5 (V : Fin (2 ^ r + 1) → Set (Point n)) (hV : ∀ i, (V i).Nonempty)
    (h : ∀ v : Fin (2 ^ r + 1) → Point n, (∀ i, v i ∈ V i) →
      ∀ i j, hammingDist (v i) (v j) ≤ r) :
    ∃ i, ∀ x ∈ V i, ∀ y ∈ V i, hammingDist x y ≤ r := by
  by_contra! hcon
  choose a ha b hb hab using hcon
  have key : ∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j, hammingDist x y ≤ r := fun i j hij x hx y hy => by
    choose v hv using hV
    have := h (Function.update (Function.update v i x) j y) (fun l => ?_) i j
    · simpa [Function.update_of_ne hij] using this
    · rcases eq_or_ne l j with rfl | hl
      · simpa using hy
      · rw [Function.update_of_ne hl]
        rcases eq_or_ne l i with rfl | hl'
        · simpa using hx
        · rw [Function.update_of_ne hl']
          exact hv l
  have := card_le_of_pairs hab fun i j hij =>
    ⟨key i j hij _ (ha i) _ (ha j), key i j hij _ (ha i) _ (hb j), key i j hij _ (hb i) _ (hb j)⟩
  omega

/-- **Corollary 3.5 of arXiv:2611.20820**, sharpness: for `r < n` there are `2^r` pairwise disjoint
nonempty sets of points such that every choice of one point of each set has diameter at most `r`,
and no set has diameter at most `r`. -/
theorem corollary_3_5_sharp (h : r < n) : ∃ V : Fin (2 ^ r) → Set (Point n),
    (∀ i, (V i).Nonempty) ∧ Pairwise (Function.onFun Disjoint V) ∧
      (∀ v : Fin (2 ^ r) → Point n, (∀ i, v i ∈ V i) → ∀ i j, hammingDist (v i) (v j) ≤ r) ∧
      ∀ i, ∃ x ∈ V i, ∃ y ∈ V i, r < hammingDist x y := by
  obtain ⟨a, b, h1, h2⟩ := le_inducedMatchingNumber_iff.1
    (show ((2 ^ r : ℕ) : ℕ∞) ≤ inducedMatchingNumber (farGraph n r) by
      rw [corollary_3_4 h]; exact_mod_cast le_rfl)
  simp only [farGraph_adj, not_lt] at h1 h2
  refine ⟨fun i => {a i, b i}, fun i => ⟨a i, .inl rfl⟩, fun i j hij => ?_, fun v hv i j => ?_,
    fun i => ⟨a i, .inl rfl, b i, .inr rfl, h1 i⟩⟩
  · rw [Function.onFun, Set.disjoint_left]
    rintro x (rfl | hx) (hx' | hx')
    · exact absurd (h2 i j hij).2.1 (by rw [hx']; exact not_le.2 (h1 j))
    · refine absurd (h2 i j hij).1 ?_
      rw [Set.mem_singleton_iff.1 hx', hammingDist_comm]
      exact not_le.2 (h1 j)
    · refine absurd (h2 i j hij).2.2 ?_
      rw [← Set.mem_singleton_iff.1 hx, hx']
      exact not_le.2 (h1 j)
    · refine absurd (h2 j i hij.symm).2.1 ?_
      rw [← Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hx']
      exact not_le.2 (h1 j)
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · rcases hv i with hi | hi <;> rcases hv j with hj | hj <;>
        rw [show v i = _ from hi, show v j = _ from hj]
      · exact (h2 i j hij).1
      · exact (h2 i j hij).2.1
      · rw [hammingDist_comm]; exact (h2 j i hij.symm).2.1
      · exact (h2 i j hij).2.2

end HypercubeRips

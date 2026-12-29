module

public import TopComb.AbstractConvexity.Breadth

/-!
# Colorful Helly numbers and comatchings

For a family `𝓕` of subsets of `X` the *colorful Helly number* `η` is the least `k ≥ 1` such that
any `k` finite subfamilies with empty intersections have a transversal with empty intersection. A
*comatching* consists of points `p i` and members `A i` of `𝓕` such that `p i ∈ A j` if and only if
`i ≠ j`. Let `τ` be the largest size of a comatching, and `τ'` the largest size of a comatching
whose sets have a common point.

* `comatchingNumberWithInter_eq_or`: `τ' ∈ {τ - 1, τ}`.
* `colorfulHellyNumber_le_comatchingNumberWithInter`, `colorfulHellyNumber_le_comatchingNumber`:
  `η ≤ 1 + τ' ≤ 1 + τ`.
* `colorfulHellyNumber_eq_comatchingNumber`: if `τ' < τ`, then the Helly number and the colorful
  Helly number are equal to `τ`.
* `colorfulHellyNumber_cubeFacets`: `η = 1 + τ` for the facets of a cube.
* `IsNoetherianFamily.infiniteColorfulHellyNumber_eq`: for Noetherian families the subfamilies in
  the definition of `η` can be infinite.

## References

* C. Pohoata, K. Yang, S. Zhang, *Colorful Helly via induced matchings*, arXiv:2501.17149.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity

namespace TopComb.ColorfulHelly

variable {X : Type*} {𝓕 : Set (Set X)} {k m n : ℕ}

/-! ### Properties of Helly type -/

/-- `HasHelly 𝓕 k`: if all subfamilies with at most `k` members of a finite subfamily `K` of `𝓕`
have a common point, then `K` has a common point. -/
def HasHelly (𝓕 : Set (Set X)) (k : ℕ) : Prop :=
  ∀ K : Finset (Set X), (K : Set (Set X)) ⊆ 𝓕 →
    (∀ G ⊆ K, #G ≤ k → (⋂₀ (G : Set (Set X))).Nonempty) → (⋂₀ (K : Set (Set X))).Nonempty

/-- `HasColorfulHelly 𝓕 k`: any `k` nonempty finite subfamilies of `𝓕` with empty intersections have
a transversal with empty intersection. For nonempty `X` the word nonempty can be omitted, because
the intersection of the empty family is `X`. -/
def HasColorfulHelly (𝓕 : Set (Set X)) (k : ℕ) : Prop :=
  ∀ F : Fin k → Finset (Set X), (∀ i, (F i : Set (Set X)) ⊆ 𝓕) → (∀ i, (F i).Nonempty) →
    (∀ i, ⋂₀ (F i : Set (Set X)) = ∅) → ∃ T : Fin k → Set X, (∀ i, T i ∈ F i) ∧ ⋂ i, T i = ∅

/-- `HasInfiniteColorfulHelly 𝓕 k`: any `k` nonempty subfamilies of `𝓕` with empty intersections,
which may be infinite, have a transversal with empty intersection. -/
def HasInfiniteColorfulHelly (𝓕 : Set (Set X)) (k : ℕ) : Prop :=
  ∀ F : Fin k → Set (Set X), (∀ i, F i ⊆ 𝓕) → (∀ i, (F i).Nonempty) → (∀ i, ⋂₀ F i = ∅) →
    ∃ T : Fin k → Set X, (∀ i, T i ∈ F i) ∧ ⋂ i, T i = ∅

/-- The *Helly number* of a family of sets, in `ℕ∞`. -/
noncomputable def hellyNumber (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasHelly 𝓕 k), (k : ℕ∞)

/-- The *colorful Helly number* `η` of a family of sets: the least `k ≥ 1` such that any `k` finite
subfamilies with empty intersections have a transversal with empty intersection, in `ℕ∞`. -/
noncomputable def colorfulHellyNumber (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 1 ≤ k ∧ HasColorfulHelly 𝓕 k), (k : ℕ∞)

/-- The colorful Helly number `η^∞` for subfamilies that may be infinite, in `ℕ∞`. -/
noncomputable def infiniteColorfulHellyNumber (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 1 ≤ k ∧ HasInfiniteColorfulHelly 𝓕 k), (k : ℕ∞)

/-- `HasInfiniteColorfulHelly 𝓕 k` is monotone in `k`. -/
theorem HasInfiniteColorfulHelly.mono (h : HasInfiniteColorfulHelly 𝓕 m) (hmn : m ≤ n) :
    HasInfiniteColorfulHelly 𝓕 n := by
  intro F hF hne h0
  obtain ⟨T, hT, hT0⟩ := h (F ∘ Fin.castLE hmn) (fun i => hF _) (fun i => hne _) fun i => h0 _
  classical
  choose S hS using hne
  obtain ⟨T', hT', hTT⟩ := exists_transversal_extension (F := fun i =>
    {A ∈ insert (S i) (univ.image T) | A ∈ F i}) (fun i => ⟨S i, by simp [hS]⟩) hmn (T := T)
    fun i => mem_filter.2 ⟨by simp, hT i⟩
  exact ⟨T', fun i => (mem_filter.1 (hT' i)).2, Set.subset_empty_iff.1 (hTT.trans hT0.subset)⟩

/-- `HasColorfulHelly 𝓕 k` is monotone in `k`. -/
theorem HasColorfulHelly.mono (h : HasColorfulHelly 𝓕 m) (hmn : m ≤ n) : HasColorfulHelly 𝓕 n := by
  intro F hF hne h0
  obtain ⟨T, hT, hT0⟩ := h (F ∘ Fin.castLE hmn) (fun i => hF _) (fun i => hne _) fun i => h0 _
  obtain ⟨T', hT', hTT⟩ := exists_transversal_extension hne hmn hT
  exact ⟨T', hT', Set.subset_empty_iff.1 (hTT.trans hT0.subset)⟩

/-- Infinite subfamilies include the finite ones. -/
theorem HasInfiniteColorfulHelly.hasColorfulHelly (h : HasInfiniteColorfulHelly 𝓕 k) :
    HasColorfulHelly 𝓕 k :=
  fun F hF hne h0 => h (fun i => (F i : Set (Set X))) hF (fun i => coe_nonempty.2 (hne i)) h0

/-- The colorful Helly property implies the Helly property. -/
theorem HasColorfulHelly.hasHelly (h : HasColorfulHelly 𝓕 k) : HasHelly 𝓕 k := by
  classical
  intro K hK hG
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact hG ∅ subset_rfl (by simp)
  by_contra h0
  obtain ⟨T, hT, hT0⟩ := h (fun _ => K) (fun _ => hK) (fun _ => hne) fun _ =>
    Set.not_nonempty_iff_eq_empty.1 h0
  refine Set.not_nonempty_iff_eq_empty.2 hT0 ?_
  simpa using hG (univ.image T) (image_subset_iff.2 fun i _ => hT i)
    (card_image_le.trans_eq (by simp))

/-- `hellyNumber 𝓕 ≤ k` means that `k` has the Helly property. -/
theorem hellyNumber_le_iff : hellyNumber 𝓕 ≤ k ↔ HasHelly 𝓕 k :=
  iInf_natCast_le_iff fun _ _ hmn h K hK hG => h K hK fun G hG' hc => hG G hG' (hc.trans hmn)

/-- `colorfulHellyNumber 𝓕 ≤ k` means that `k ≥ 1` has the colorful Helly property. -/
theorem colorfulHellyNumber_le_iff : colorfulHellyNumber 𝓕 ≤ k ↔ 1 ≤ k ∧ HasColorfulHelly 𝓕 k :=
  iInf_natCast_le_iff (P := fun k => 1 ≤ k ∧ HasColorfulHelly 𝓕 k)
    fun _ _ hmn h => ⟨h.1.trans hmn, h.2.mono hmn⟩

/-- `infiniteColorfulHellyNumber 𝓕 ≤ k` means that `k ≥ 1` has the colorful Helly property for
infinite subfamilies. -/
theorem infiniteColorfulHellyNumber_le_iff :
    infiniteColorfulHellyNumber 𝓕 ≤ k ↔ 1 ≤ k ∧ HasInfiniteColorfulHelly 𝓕 k :=
  iInf_natCast_le_iff (P := fun k => 1 ≤ k ∧ HasInfiniteColorfulHelly 𝓕 k)
    fun _ _ hmn h => ⟨h.1.trans hmn, h.2.mono hmn⟩

variable (𝓕)

/-- The Helly number is at most the colorful Helly number. -/
theorem hellyNumber_le_colorfulHellyNumber : hellyNumber 𝓕 ≤ colorfulHellyNumber 𝓕 :=
  enat_le_of_forall_natCast fun _ hn =>
    hellyNumber_le_iff.2 (colorfulHellyNumber_le_iff.1 hn).2.hasHelly

/-- The colorful Helly number for finite subfamilies is at most the number for arbitrary
subfamilies: `η ≤ η^∞`. -/
theorem colorfulHellyNumber_le_infiniteColorfulHellyNumber :
    colorfulHellyNumber 𝓕 ≤ infiniteColorfulHellyNumber 𝓕 :=
  enat_le_of_forall_natCast fun _ hn => colorfulHellyNumber_le_iff.2
    ((infiniteColorfulHellyNumber_le_iff.1 hn).imp_right fun h => h.hasColorfulHelly)

/-! ### Comatchings -/

/-- `τ' ≤ τ`. -/
theorem comatchingNumberWithInter_le_comatchingNumber :
    comatchingNumberWithInter 𝓕 ≤ comatchingNumber 𝓕 :=
  enat_le_of_forall_natCast fun _ hn => comatchingNumberWithInter_le_iff.2 fun h =>
    comatchingNumber_le_iff.1 hn h.hasComatching

/-- `τ ≤ τ' + 1`. -/
theorem comatchingNumber_le_comatchingNumberWithInter_add_one :
    comatchingNumber 𝓕 ≤ comatchingNumberWithInter 𝓕 + 1 :=
  enat_le_add_one_of_forall_natCast fun _ hn => comatchingNumber_le_iff.2 fun h =>
    comatchingNumberWithInter_le_iff.1 hn h.hasComatchingWithInter

/-- **The two comatching numbers** (Section 1 of arXiv:2501.17149): `τ' ∈ {τ - 1, τ}`. -/
theorem comatchingNumberWithInter_eq_or :
    comatchingNumberWithInter 𝓕 = comatchingNumber 𝓕 - 1 ∨
      comatchingNumberWithInter 𝓕 = comatchingNumber 𝓕 := by
  refine or_iff_not_imp_right.2 fun hne => ?_
  have h1 := (comatchingNumberWithInter_le_comatchingNumber 𝓕).lt_of_ne hne
  have h2 := comatchingNumber_le_comatchingNumberWithInter_add_one 𝓕
  rw [h2.antisymm (Order.add_one_le_of_lt h1)]
  exact ((ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_tsub_cancel_right).symm

variable {𝓕}

/-- **The colorful Helly theorem for comatchings**: if there is no comatching with intersection of
size `k + 1`, then any `k + 1` nonempty finite subfamilies with empty intersections have a
transversal with empty intersection. A transversal with minimal intersection has the required
property: if it has a common point, then one of its sets contains the intersection of the others and
can be exchanged for a set that does not contain this point. -/
theorem hasColorfulHelly_of_not_hasComatchingWithInter (h : ¬ HasComatchingWithInter 𝓕 (k + 1)) :
    HasColorfulHelly 𝓕 (k + 1) := by
  intro F hF hne h0
  obtain ⟨T, hT, hmin⟩ := exists_transversal_minimal hne
  refine ⟨T, hT, Set.not_nonempty_iff_eq_empty.1 fun hx => ?_⟩
  have key (i) : ∃ x, (∀ j, j ≠ i → x ∈ T j) ∧ x ∉ T i := by
    by_contra! hi
    exact (hx.mono (hmin i hi)).ne_empty (h0 i)
  choose p hp hp' using key
  refine h ⟨p, T, fun i => hF i (hT i), fun i j => ⟨?_, fun hij => hp i j hij.symm⟩, hx⟩
  rintro hi rfl
  exact hp' i hi

/-- If `τ' ≤ m`, then `η ≤ m + 1`. -/
theorem colorfulHellyNumber_le_of_comatchingNumberWithInter_le
    (h : comatchingNumberWithInter 𝓕 ≤ m) : colorfulHellyNumber 𝓕 ≤ (m + 1 : ℕ) :=
  colorfulHellyNumber_le_iff.2 ⟨by omega, hasColorfulHelly_of_not_hasComatchingWithInter
    (comatchingNumberWithInter_le_iff.1 h)⟩

variable (𝓕) in
/-- **The colorful Helly number and comatchings with intersection** (Theorem 1.3 of
arXiv:2501.17149): `η ≤ 1 + τ'`. -/
theorem colorfulHellyNumber_le_comatchingNumberWithInter :
    colorfulHellyNumber 𝓕 ≤ 1 + comatchingNumberWithInter 𝓕 := by
  rw [add_comm]
  exact enat_le_add_one_of_forall_natCast fun _ =>
    colorfulHellyNumber_le_of_comatchingNumberWithInter_le

variable (𝓕) in
/-- **The colorful Helly number and comatchings** (Theorem 1.1 of arXiv:2501.17149):
`η ≤ 1 + τ`. -/
theorem colorfulHellyNumber_le_comatchingNumber :
    colorfulHellyNumber 𝓕 ≤ 1 + comatchingNumber 𝓕 :=
  (colorfulHellyNumber_le_comatchingNumberWithInter 𝓕).trans
    (by gcongr; exact comatchingNumberWithInter_le_comatchingNumber 𝓕)

/-- If there is a comatching of size `m` whose sets have no common point, then the Helly number is
at least `m`. -/
theorem le_hellyNumber_of_comatching {p : Fin m → X} {A : Fin m → Set X} (hA : ∀ i, A i ∈ 𝓕)
    (hp : ∀ i j, p i ∈ A j ↔ i ≠ j) (h0 : ⋂ i, A i = ∅) : (m : ℕ∞) ≤ hellyNumber 𝓕 := by
  classical
  refine enat_le_of_forall_natCast fun k hk => Nat.cast_le.2 (not_lt.1 fun hlt => ?_)
  have hinj : Function.Injective A := fun i j hij => by
    by_contra hne
    exact (hp i i).1 (hij ▸ (hp i j).2 hne) rfl
  have h1 := hellyNumber_le_iff.1 hk (univ.image A) (by simpa [Set.range_subset_iff] using hA)
    fun G hG hc => by
      obtain ⟨i, hi⟩ : ∃ i, A i ∉ G := by
        by_contra! hall
        have := card_le_card_of_injOn A (fun i (_ : i ∈ univ) => hall i) hinj.injOn
        rw [card_fin] at this
        omega
      refine ⟨p i, fun S hS => ?_⟩
      obtain ⟨j, -, rfl⟩ := mem_image.1 (hG hS)
      exact (hp i j).2 fun hij => hi (hij ▸ hS)
  simp [h0] at h1

/-- **Exact values** from `τ' ≤ m` and a comatching of size `m + 1`: then `τ = η = h = m + 1` and
`τ' = m`. -/
theorem helly_numbers_eq_of_hasComatching (h : comatchingNumberWithInter 𝓕 ≤ m)
    (hc : HasComatching 𝓕 (m + 1)) :
    comatchingNumber 𝓕 = (m + 1 : ℕ) ∧ comatchingNumberWithInter 𝓕 = m ∧
      colorfulHellyNumber 𝓕 = (m + 1 : ℕ) ∧ hellyNumber 𝓕 = (m + 1 : ℕ) := by
  obtain ⟨p, A, hA, hp⟩ := id hc
  have h1 := le_hellyNumber_of_comatching hA hp (Set.not_nonempty_iff_eq_empty.1 fun hx =>
    comatchingNumberWithInter_le_iff.1 h ⟨p, A, hA, hp, hx⟩)
  have h2 := hellyNumber_le_colorfulHellyNumber 𝓕
  have h3 := colorfulHellyNumber_le_of_comatchingNumberWithInter_le h
  exact ⟨((comatchingNumber_le_comatchingNumberWithInter_add_one 𝓕).trans
    (by push_cast; gcongr)).antisymm (le_iSup₂_of_le _ hc le_rfl),
    h.antisymm (le_iSup₂_of_le _ hc.hasComatchingWithInter le_rfl),
    h3.antisymm (h1.trans h2), (h2.trans h3).antisymm h1⟩

/-- **The case `τ' = τ - 1`** (Theorem 1.3 of arXiv:2501.17149): if `τ' < τ`, then the colorful
Helly number and the Helly number are equal to `τ = 1 + τ'`. -/
theorem colorfulHellyNumber_eq_comatchingNumber
    (h : comatchingNumberWithInter 𝓕 < comatchingNumber 𝓕) :
    colorfulHellyNumber 𝓕 = comatchingNumber 𝓕 ∧ hellyNumber 𝓕 = comatchingNumber 𝓕 ∧
      comatchingNumber 𝓕 = 1 + comatchingNumberWithInter 𝓕 := by
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 h.ne_top
  obtain ⟨h1, h2, h3, h4⟩ := helly_numbers_eq_of_hasComatching ht.ge (by_contra fun hcon =>
    absurd (comatchingNumber_le_iff.2 hcon) (ht ▸ h).not_ge)
  exact ⟨h3.trans h1.symm, h4.trans h1.symm, by rw [h1, h2, add_comm, Nat.cast_add, Nat.cast_one]⟩

/-- The facets `{x | x i = b}` of the cube `{0, 1} ^ M`. -/
def cubeFacets (M : ℕ) : Set (Set (Fin M → Bool)) := {A | ∃ i b, A = {x | x i = b}}

/-- **Sharpness of the bound `η ≤ 1 + τ`** (Section 3 of arXiv:2501.17149, there with another family
for `M ≥ 3`). For `M ≥ 2` the facets of the cube `{0, 1} ^ M` satisfy `τ = M` and `η = 1 + τ`. Of
`M + 1` facets two belong to the same coordinate; if they are different, they have no common point.
The `M` pairs of opposite facets show that `η > M`. -/
theorem colorfulHellyNumber_cubeFacets {M : ℕ} (hM : 2 ≤ M) :
    comatchingNumber (cubeFacets M) = M ∧
      colorfulHellyNumber (cubeFacets M) = 1 + comatchingNumber (cubeFacets M) := by
  classical
  have h1 := (comatchingNumber_le_iff (𝓕 := cubeFacets M) (d := M)).2 fun ⟨p, A, hA, hp⟩ => by
    choose i b hA using hA
    obtain ⟨j, k, hjk, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
    obtain ⟨l, hlj, hlk⟩ := Fin.exists_ne_and_ne_of_two_lt j k (by omega)
    simp only [hA, Set.mem_ofPred_eq] at hp
    exact (hp j j).1 (((hi ▸ (hp j k).2 hjk).trans ((hp l k).2 hlk).symm).trans
      (hi ▸ (hp l j).2 hlj)) rfl
  have h2 : (M : ℕ∞) + 1 ≤ colorfulHellyNumber (cubeFacets M) := by
    refine Order.add_one_le_of_lt (not_le.1 fun hk => ?_)
    obtain ⟨T, hT, hT0⟩ := (colorfulHellyNumber_le_iff.1 hk).2
      (fun i => univ.image fun b => {x | x i = b})
      (fun i => by simpa [Set.subset_def] using ⟨⟨i, _, rfl⟩, ⟨i, _, rfl⟩⟩) (fun i => by simp)
      fun i => by ext x; simp
    choose b _ hb using fun i => mem_image.1 (hT i)
    exact (hT0 ▸ Set.mem_iInter.2 fun i => hb i ▸ rfl : b ∈ (∅ : Set _))
  have h3 := colorfulHellyNumber_le_comatchingNumber (cubeFacets M)
  have h4 := h1.antisymm ((ENat.add_le_add_iff_left ENat.one_ne_top).1
    ((add_comm _ _).trans_le (h2.trans h3)))
  exact ⟨h4, h3.antisymm (by rwa [h4, add_comm])⟩

/-! ### Noetherian families -/

/-- A family of sets is *Noetherian* if for every sequence `F 0, F 1, …` of members the descending
chain of the sets `F 0 ∩ ⋯ ∩ F n` stabilizes. -/
def IsNoetherianFamily (𝓕 : Set (Set X)) : Prop :=
  ∀ F : ℕ → Set X, (∀ n, F n ∈ 𝓕) → ∃ N, ∀ n ≥ N, ⋂ i ≤ n, F i = ⋂ i ≤ N, F i

/-- Every nonempty subfamily of a Noetherian family contains a finite nonempty subfamily with the
same intersection. -/
theorem IsNoetherianFamily.exists_finset (h : IsNoetherianFamily 𝓕) {F : Set (Set X)} (hF : F ⊆ 𝓕)
    (hne : F.Nonempty) : ∃ G : Finset (Set X), (G : Set (Set X)) ⊆ F ∧ G.Nonempty ∧
      ⋂₀ (G : Set (Set X)) = ⋂₀ F := by
  classical
  by_contra! hcon
  obtain ⟨B, hB⟩ := hne
  -- a sequence of members `A` and points `x ∉ A` that lie in all previous members
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists
    (fun p : Set X × X => p.1 ∈ F ∧ p.2 ∉ p.1) (fun p q => q.2 ∈ p.1) fun s hs => by
      by_contra! h1
      have hG : ((insert B (s.image Prod.fst) : Finset (Set X)) : Set (Set X)) ⊆ F := by
        simpa [Set.insert_subset_iff, hB, Set.subset_def] using fun A x hA => (hs _ hA).1
      refine hcon _ hG (insert_nonempty _ _) ((Set.subset_sInter fun A hA x hx => ?_).antisymm
        (Set.sInter_mono hG))
      by_contra hxA
      obtain ⟨p, hp, hxp⟩ := h1 (A, x) ⟨hA, hxA⟩
      exact hxp (hx _ (mem_coe.2 (mem_insert_of_mem (mem_image_of_mem _ hp))))
  obtain ⟨N, hN⟩ := h (fun n => (f n).1) fun n => hF (hf n).1
  have h1 : (f (N + 1)).2 ∈ ⋂ i ≤ N, (f i).1 :=
    Set.mem_iInter₂.2 fun i hi => hf' i (N + 1) (Nat.lt_succ_of_le hi)
  rw [← hN (N + 1) N.le_succ] at h1
  exact (hf (N + 1)).2 (Set.mem_iInter₂.1 h1 (N + 1) le_rfl)

/-- **Noetherian families** (Proposition 1.2 of arXiv:2501.17149): `η^∞ = η`. -/
theorem IsNoetherianFamily.infiniteColorfulHellyNumber_eq (h : IsNoetherianFamily 𝓕) :
    infiniteColorfulHellyNumber 𝓕 = colorfulHellyNumber 𝓕 :=
  enat_eq_of_forall_le_natCast_iff fun k => by
    rw [infiniteColorfulHellyNumber_le_iff, colorfulHellyNumber_le_iff]
    refine and_congr_right fun _ => ⟨fun hk => hk.hasColorfulHelly, fun hk F hF hne h0 => ?_⟩
    choose G hG hGne hG0 using fun i => h.exists_finset (hF i) (hne i)
    obtain ⟨T, hT, hT0⟩ := hk G (fun i => (hG i).trans (hF i)) hGne fun i => (hG0 i).trans (h0 i)
    exact ⟨T, fun i => hG i (hT i), hT0⟩

end TopComb.ColorfulHelly

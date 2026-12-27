module

public import TopComb.InjectiveWords.WordPoset
public import Mathlib.Combinatorics.Derangements.Finite
public import TopComb.SubgroupComplexes.ConnectedComplexes
import TopComb.GraphConfiguration.CoWeight
import TopComb.ConnectedMaps.Fibers

/-!
# The complex of all injective words on a finite set

* `TopComb.InjectiveWords.eulerChar_orderComplex_letters_subset`: the Euler characteristic
  `∑_{k ≥ 1} (-1)^{k - 1} C(n, k) k!` of the complex of all injective words on `n` letters.
* `TopComb.InjectiveWords.reducedEulerChar_orderComplex_letters_subset`: its reduced Euler
  characteristic is `(-1)^{n - 1} D(n)`, where `D(n)` is the number of derangements of `n` elements.
* `TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_letters_subset`: **the theorem of
  Björner and Wachs**. The complex of all injective words on `n ≥ 1` letters is homotopy equivalent
  to a wedge of `D(n)` spheres of dimension `n - 1`.
* `TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_injWord`: the same statement for the
  poset of all injective words on a finite type.

The complex is `(n - 2)`-connected by
`TopComb.InjectiveWords.isConnBelow_orderComplex_letters_subset`, and its dimension is `n - 1`, so
that it is a wedge of spheres whose number is given by the Euler characteristic. The Euler
characteristic of the order complex is `∑_w (-1)^{|w| - 1}`, since this alternating sum over the
nonempty subwords of a word is `1`.

## References

* F. D. Farmer, *Cellular homology for posets*, Math. Japon. 23 (1978/79), 607–613.
* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
* W. Chachólski, R. Levi, R. Meshulam, *On the topology of complexes of injective words*,
  arXiv:1908.03394, Theorem 1.2.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopologicalSpace TopComb.Nerve Finset
open scoped ContinuousMap Nat

namespace TopComb.InjectiveWords

variable {V : Type*}

/-! ### Counting words -/

/-- A subword is determined by the set of its letters. -/
theorem InjWord.eq_of_le_of_letters_eq {u v w : InjWord V} (hu : u ≤ w) (hv : v ≤ w)
    (h : u.letters = v.letters) : u = v := by
  classical
  have key : ∀ {x : InjWord V}, x ≤ w → x.toList = w.toList.filter (· ∈ x.letters) := by
    intro x hx
    have h₁ : x.toList.filter (· ∈ x.letters) = x.toList :=
      List.filter_eq_self.2 fun a ha => by simpa using ha
    have h₂ := hx.filter (· ∈ x.letters)
    rw [h₁] at h₂
    refine h₂.eq_of_length_le ?_
    have h₃ : (w.toList.filter (· ∈ x.letters)).toFinset ⊆ x.toList.toFinset := fun a ha => by
      simpa using (List.mem_filter.1 (List.mem_toFinset.1 ha)).2
    have h₄ := Finset.card_le_card h₃
    rwa [List.toFinset_card_of_nodup (w.nodup.filter _),
      List.toFinset_card_of_nodup x.nodup] at h₄
  exact InjWord.ext (by rw [key hu, key hv, h])

/-- Every nonempty set of letters of a word is the set of the letters of a subword. -/
theorem InjWord.exists_le_letters_eq (w : InjWord V) {s : Finset V} (hs : s.Nonempty)
    (h : s ⊆ w.letters) : ∃ u ≤ w, u.letters = s := by
  classical
  have hmem : ∀ a, a ∈ w.toList.filter (· ∈ s) ↔ a ∈ s := fun a => by
    simpa using fun ha => h ha
  obtain ⟨a, ha⟩ := hs
  exact ⟨⟨w.toList.filter (· ∈ s), w.nodup.filter _, List.ne_nil_of_mem ((hmem a).2 ha)⟩,
    List.filter_sublist, Finset.ext hmem⟩

/-- There are `n!` injective words with `n` given letters. -/
theorem card_filter_letters_eq [DecidableEq V] {σ s : Finset V}
    [Fintype {u : InjWord V // u.letters ⊆ σ}] (hs : s.Nonempty) (hsσ : s ⊆ σ) :
    #{w : {u : InjWord V // u.letters ⊆ σ} | w.1.letters = s} = (#s)! := by
  have hperm : ∀ w : InjWord V, w.letters = s ↔ w.toList.Perm s.toList := fun w => by
    rw [List.perm_ext_iff_of_nodup w.nodup s.nodup_toList, Finset.ext_iff]
    simp
  have hinj : Function.Injective fun w : {u : InjWord V // u.letters ⊆ σ} => w.1.toList :=
    fun u v h => Subtype.ext (InjWord.ext h)
  have himg : ({w : {u : InjWord V // u.letters ⊆ σ} | w.1.letters = s} : Finset _).image
      (fun w => w.1.toList) = s.toList.permutations.toFinset := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_permutations, hperm]
    refine ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hl => ?_⟩
    have hne : l ≠ [] := by
      rintro rfl
      exact hs.ne_empty (Finset.toList_eq_nil.1 hl.symm.eq_nil)
    let w : InjWord V := ⟨l, hl.nodup_iff.2 s.nodup_toList, hne⟩
    exact ⟨⟨w, ((hperm w).2 hl).trans_subset hsσ⟩, hl, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj, himg,
    List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, Finset.length_toList]

/-! ### The Euler characteristic -/

/-- The alternating sum over the nonempty subsets of a nonempty finite set. -/
theorem sum_powerset_erase_empty_neg_one_pow_card [DecidableEq V] {s : Finset V}
    (hs : s.Nonempty) : ∑ t ∈ s.powerset.erase ∅, (-1 : ℤ) ^ (#t + 1) = 1 := by
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty hs
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)] at h
  simp only [Finset.card_empty, pow_zero] at h
  simp only [pow_succ, ← Finset.sum_mul]
  linarith

/-- The alternating sum of the lengths over the nonempty subwords of a word is `1`. -/
theorem finsum_subwords (σ : Finset V) (q : {u : InjWord V // u.letters ⊆ σ}) :
    ∑ᶠ p : {p : {u : InjWord V // u.letters ⊆ σ} // p ≤ q}, (-1 : ℤ) ^ (#p.1.1.letters + 1) =
      1 := by
  classical
  have : Finite {u : InjWord V // u.letters ⊆ σ} := InjWord.finite_setOf_letters_subset σ
  let := Fintype.ofFinite {p : {u : InjWord V // u.letters ⊆ σ} // p ≤ q}
  rw [finsum_eq_sum_of_fintype]
  refine Eq.trans ?_ (sum_powerset_erase_empty_neg_one_pow_card q.1.letters_nonempty)
  refine Finset.sum_bij (fun p _ => p.1.1.letters) (fun p _ => ?_) (fun p _ p' _ h => ?_)
    (fun s hs => ?_) fun _ _ => rfl
  · exact Finset.mem_erase.2 ⟨p.1.1.letters_nonempty.ne_empty,
      Finset.mem_powerset.2 (InjWord.letters_mono p.2)⟩
  · exact Subtype.ext (Subtype.ext (InjWord.eq_of_le_of_letters_eq p.2 p'.2 h))
  · obtain ⟨hne, hs⟩ := Finset.mem_erase.1 hs
    obtain ⟨u, hu, rfl⟩ := q.1.exists_le_letters_eq (Finset.nonempty_iff_ne_empty.2 hne)
      (Finset.mem_powerset.1 hs)
    exact ⟨⟨⟨u, (InjWord.letters_mono hu).trans q.2⟩, hu⟩, Finset.mem_univ _, rfl⟩

/-- **The Euler characteristic of the complex of injective words** on `n` letters is
`∑_{k ≥ 1} (-1)^{k - 1} C(n, k) k!`. -/
theorem eulerChar_orderComplex_letters_subset (σ : Finset V) :
    (orderComplex {u : InjWord V // u.letters ⊆ σ}).eulerChar =
      ∑ k ∈ range #σ, (-1 : ℤ) ^ k * ((#σ).choose (k + 1) * (k + 1)! : ℕ) := by
  classical
  have : Finite {u : InjWord V // u.letters ⊆ σ} := InjWord.finite_setOf_letters_subset σ
  let := Fintype.ofFinite {u : InjWord V // u.letters ⊆ σ}
  let f : ℕ → ℤ := fun k => if k = 0 then 0 else (-1) ^ (k + 1) * (k ! : ℕ)
  have hfib : ∀ s ∈ σ.powerset, ∑ u : {u : InjWord V // u.letters ⊆ σ} with u.1.letters = s,
      (-1 : ℤ) ^ (#u.1.letters + 1) = f #s := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.filter_false_of_mem fun u _ => u.1.letters_nonempty.ne_empty]
      rfl
    · rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2], Finset.sum_const,
        card_filter_letters_eq hne (Finset.mem_powerset.1 hs), nsmul_eq_mul, mul_comm]
      exact (ite_eq_right hne.card_pos.ne').symm
  rw [eulerChar_orderComplex_eq_sum
      (g := fun u => (-1 : ℤ) ^ (#u.1.letters + 1)) (finsum_subwords σ), finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (t := σ.powerset) (g := fun u => u.1.letters)
      (fun u _ => Finset.mem_powerset.2 u.2), Finset.sum_congr rfl hfib,
    Finset.sum_powerset_apply_card, Finset.sum_range_succ']
  simp only [f, ite_eq_left, smul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ite_false]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, Nat.cast_mul, pow_add _ k 2]
  ring

/-- The number of derangements of `n` elements: `∑_k (-1)^k C(n, k) k! = (-1)^n D(n)`. -/
theorem sum_neg_one_pow_mul_choose_mul_factorial (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (n.choose k * k ! : ℕ) =
      (-1) ^ n * numDerangements n := by
  rw [numDerangements_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h₁ : n + 1 - 1 - k = n - k := by omega
  have h₂ : n.choose (n - k) * (n - k)! = (k + 1).ascFactorial (n - k) := by
    have := Nat.ascFactorial_eq_factorial_mul_choose k (n - k)
    rw [this, Nat.add_sub_cancel' hkn, mul_comm]
  rw [h₁, h₂, ← mul_assoc, ← pow_add]
  congr 1
  rw [show n + k = n - k + 2 * k by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **The reduced Euler characteristic of the complex of injective words** on `n ≥ 1` letters is
`(-1)^{n - 1} D(n)`, where `D(n)` is the number of derangements. -/
theorem reducedEulerChar_orderComplex_letters_subset (σ : Finset V) :
    (orderComplex {u : InjWord V // u.letters ⊆ σ}).reducedEulerChar =
      (-1) ^ (#σ + 1) * numDerangements #σ := by
  have h := sum_neg_one_pow_mul_choose_mul_factorial #σ
  rw [Finset.sum_range_succ'] at h
  rw [reducedEulerChar_eq_sub_one, eulerChar_orderComplex_letters_subset, pow_succ, mul_neg_one,
    neg_mul, ← h]
  simp [pow_succ, Finset.sum_neg_distrib]
  ring

/-! ### The theorem of Björner and Wachs -/

/-- A chain of words on `n` letters has at most `n` elements. -/
theorem card_le_of_mem_orderComplex {W : Type*} [PartialOrder W] {f : W → Finset V}
    (hf : StrictMono f) {σ : Finset V} (hσ : ∀ w, f w ⊆ σ) (hne : ∀ w, (f w).Nonempty)
    {τ : Finset W} (hτ : τ ∈ orderComplex W) : #τ ≤ #σ := by
  classical
  have hinj : Set.InjOn (fun w => #(f w)) τ := by
    intro a ha b hb hab
    by_contra h
    rcases (mem_orderComplex_iff'.1 hτ).2 a ha b hb with h' | h'
    · exact (Finset.card_lt_card (hf (lt_of_le_of_ne h' h))).ne hab
    · exact (Finset.card_lt_card (hf (lt_of_le_of_ne h' (Ne.symm h)))).ne' hab
  have himg : τ.image (fun w => #(f w)) ⊆ Finset.Icc 1 #σ := fun k hk => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_Icc.2 ⟨(hne w).card_pos, Finset.card_le_card (hσ w)⟩
  have h := Finset.card_le_card himg
  rwa [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at h

/-- **The theorem of Björner and Wachs**: the complex of all injective words on `n ≥ 1` letters is
homotopy equivalent to a wedge of `D(n)` spheres of dimension `n - 1`, where `D(n)` is the number of
derangements of `n` elements. Theorem 1.2 of arXiv:1908.03394, here for the words with letters in a
finite set `σ`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_letters_subset {V : Type} (σ : Finset V)
    (hσ : σ.Nonempty) : Nonempty (Realization (orderComplex {u : InjWord V // u.letters ⊆ σ}) ≃ₕ
      TopCat.sphereBouquet (numDerangements #σ) (#σ - 1)) := by
  classical
  have : Finite {u : InjWord V // u.letters ⊆ σ} := InjWord.finite_setOf_letters_subset σ
  have h := (nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow
    (orderComplex {u : InjWord V // u.letters ⊆ σ}) (d := #σ - 1) (fun τ hτ => ?_)
      (ConnectedMaps.isConnBelow_poly_fullSub_iff.1
        (isConnBelow_orderComplex_letters_subset σ hσ))).2
  · rwa [reducedEulerChar_orderComplex_letters_subset, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast] at h
  · rw [Nat.sub_add_cancel hσ.card_pos]
    exact card_le_of_mem_orderComplex (W := {u : InjWord V // u.letters ⊆ σ})
      (f := fun w => w.1.letters)
      (fun _ _ h => InjWord.letters_strictMono h) (fun w => w.2) (fun w => w.1.letters_nonempty) hτ

/-- **The theorem of Björner and Wachs** for the poset of all injective words on a nonempty finite
type with `n` elements: its order complex is homotopy equivalent to a wedge of `D(n)` spheres of
dimension `n - 1`. Theorem 1.2 of arXiv:1908.03394. -/
theorem nonempty_homotopyEquiv_sphereBouquet_injWord (V : Type) [Fintype V] [Nonempty V] :
    Nonempty (Realization (orderComplex (InjWord V)) ≃ₕ
      TopCat.sphereBouquet (numDerangements (Fintype.card V)) (Fintype.card V - 1)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sphereBouquet_letters_subset (Finset.univ : Finset V)
    Finset.univ_nonempty
  let i : InjWord V ≃o {u : InjWord V // u.letters ⊆ Finset.univ} :=
    { toFun := fun u => ⟨u, Finset.subset_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨(orderComplexHomeomorphOfOrderIso i).toHomotopyEquiv.trans e⟩

end TopComb.InjectiveWords

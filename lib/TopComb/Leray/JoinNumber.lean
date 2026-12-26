module

public import TopComb.Leray.Join
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Leray number of a join is the sum of the Leray numbers

Over a field, `L(X * Y) = L(X) + L(Y)` for complexes `X` and `Y` that contain the empty face
(`TopComb.Leray.lerayNumber_join`). One inequality is `TopComb.Leray.lerayNumber_join_le`. For the
other one, a cycle of `X` and a cycle of `Y` that do not bound are detected by linear forms that
vanish on the boundaries; the product of the two linear forms vanishes on the boundaries of the join
and detects the join of the two cycles (`TopComb.Leray.acyc_or_acyc_of_acyc_blockJoin`).

## References

* G. Kalai, R. Meshulam, *Intersections of Leray complexes and regularity of monomial ideals*,
  J. Combin. Theory Ser. A 113 (2006), 1586–1592, arXiv:math/0601745.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

section Block

variable {β : Type*} [LinearOrder β] {K : Type*} [Field K]

/-- If some cycle of `X` with `n` vertices does not bound, then there is a linear form that vanishes
on the boundaries of the faces of `X` and on the faces that do not have `n` vertices, and that does
not vanish on some cycle of `X` with `n` vertices. -/
theorem exists_linearForm_of_not_acyc {X : Set (Finset β)} {n : ℕ} (h : ¬ Acyc K X n) :
    ∃ f : (Finset β →₀ K) →ₗ[K] K, (∀ s ∈ X, f (bdFace K s) = 0) ∧
      ∃ z, supp K X n z ∧ bd K z = 0 ∧ f z ≠ 0 := by
  classical
  unfold Acyc at h
  push Not at h
  obtain ⟨z, hz, hbz, hne⟩ := h
  let B : Submodule K (Finset β →₀ K) := (Finsupp.supported K K (faces X (n + 1))).map (bd K)
  have hzB : z ∉ B := by
    rintro ⟨y, hy, hyz⟩
    exact hne y hy hyz
  obtain ⟨f, hfz, hfB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzB inferInstance
  let f' : (Finset β →₀ K) →ₗ[K] K :=
    linearCombination K fun s => if #s = n then f (single s 1) else 0
  have hf' : ∀ s, f' (single s 1) = if #s = n then f (single s 1) else 0 := fun s => by simp [f']
  refine ⟨f', fun s hs => ?_, z, hz, hbz, ?_⟩
  · by_cases hsn : #s = n + 1
    · have h1 : f (bdFace K s) = 0 := by
        have h2 : f (bdFace K s) ∈ B.map f := Submodule.mem_map_of_mem
          ⟨single s 1, Finsupp.single_mem_supported K _ ⟨hs, hsn⟩, bd_single_one K s⟩
        rw [hfB] at h2
        exact h2
      rw [← h1, bdFace, map_sum, map_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smul, map_smul, hf', ite_eq_left (by rw [card_erase_of_mem hv, hsn]; rfl)]
    · rw [bdFace, map_sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [map_smul, hf', ite_eq_right, smul_zero]
      rw [card_erase_of_mem hv]
      have := card_pos.2 ⟨v, hv⟩
      omega
  · rwa [eq_of_supp K hz f' f fun s _ hs => by rw [hf', ite_eq_left hs]]

/-- **Cycles of a join.** Let `X` be a complex with vertices in `A` and `Y` a complex with vertices
in the complement of `A`, where the elements of `A` come first. Over a field, if the cycles of the
join with `m + n` vertices bound, then the cycles of `X` with `m` vertices bound or the cycles of
`Y` with `n` vertices bound. -/
theorem acyc_or_acyc_of_acyc_blockJoin {X Y : Set (Finset β)} {A : Set β}
    (hA : ∀ a ∈ A, ∀ b ∉ A, a < b) (hXA : ∀ s ∈ X, (s : Set β) ⊆ A)
    (hYA : ∀ t ∈ Y, (t : Set β) ⊆ Aᶜ) {m n : ℕ} (h : Acyc K (blockJoin X Y) (m + n)) :
    Acyc K X m ∨ Acyc K Y n := by
  classical
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  obtain ⟨f, hf, x, hx, hbx, hfx⟩ := exists_linearForm_of_not_acyc h1
  obtain ⟨g, hg, y, hy, hby, hgy⟩ := exists_linearForm_of_not_acyc h2
  have hxA : ∀ s, x s ≠ 0 → (s : Set β) ⊆ A := fun s hs => hXA s ((supp_iff K).1 hx s hs).1
  have hyA : ∀ t, y t ≠ 0 → (t : Set β) ⊆ Aᶜ := fun t ht => hYA t ((supp_iff K).1 hy t ht).1
  have hlt : ∀ {s t : Finset β}, (s : Set β) ⊆ A → (t : Set β) ⊆ Aᶜ → ∀ a ∈ s, ∀ b ∈ t, a < b :=
    fun hs ht a ha b hb => hA a (hs ha) b (ht hb)
  -- the product of the linear forms
  let F : (Finset β →₀ K) →ₗ[K] K := linearCombination K fun u =>
    f (single (u.filter (· ∈ A)) 1) * g (single (u.filter (· ∉ A)) 1)
  have hF : ∀ {x y : Finset β →₀ K}, (∀ s, x s ≠ 0 → (s : Set β) ⊆ A) →
      (∀ t, y t ≠ 0 → (t : Set β) ⊆ Aᶜ) → F (bjoin K x y) = f x * g y := by
    intro x y hx hy
    conv_rhs => rw [← sum_single x, ← sum_single y]
    rw [bjoin_eq]
    simp only [Finsupp.sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    have hsA := hx s (mem_support_iff.1 hs)
    have htA := hy t (mem_support_iff.1 ht)
    have h3 : (s ∪ t).filter (· ∈ A) = s := by
      rw [filter_union, filter_true_of_mem fun a ha => hsA ha,
        filter_false_of_mem fun a ha => htA ha, union_empty]
    have h4 : (s ∪ t).filter (· ∉ A) = t := by
      rw [filter_union, filter_false_of_mem fun a ha => not_not.2 (hsA ha),
        filter_true_of_mem (p := (· ∉ A)) fun a ha => htA ha, empty_union]
    have h5 : ∀ (l : (Finset β →₀ K) →ₗ[K] K) (u : Finset β) (a : K),
        l (single u a) = a * l (single u 1) := fun l u a => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rw [h5 f, h5 g, h5 F]
    simp only [F, linearCombination_single, one_smul, h3, h4]
    ring
  have hs1 : ∀ {s : Finset β} {B : Set β}, (s : Set β) ⊆ B →
      ∀ u, (single s (1 : K)) u ≠ 0 → (u : Set β) ⊆ B := by
    intro s B hs u hu
    rw [single_apply_ne_zero] at hu
    exact hu.1 ▸ hs
  have hb1 : ∀ {s : Finset β} {B : Set β}, (s : Set β) ⊆ B →
      ∀ u, (bdFace K s) u ≠ 0 → (u : Set β) ⊆ B := by
    intro s B hs u hu
    obtain ⟨v, -, rfl⟩ : ∃ v ∈ s, s.erase v = u := by
      by_contra hne
      push Not at hne
      refine hu ?_
      rw [bdFace, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finsupp.smul_apply, single_eq_of_ne (hne v hv).symm, smul_zero]
    exact (coe_subset.2 (erase_subset v s)).trans hs
  -- it vanishes on the boundaries of the join
  have hF0 : ∀ u ∈ blockJoin X Y, F (bdFace K u) = 0 := by
    rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [bdFace_union K (hlt (hXA s hs) (hYA t ht)), map_add, map_smul,
      hF (hb1 (hXA s hs)) (hs1 (hYA t ht)), hF (hs1 (hXA s hs)) (hb1 (hYA t ht)), hf s hs, hg t ht,
      zero_mul, mul_zero, smul_zero, add_zero]
  obtain ⟨w, hw, hwb⟩ := h (bjoin K x y) (supp_bjoin hXA hYA hx hy) (by
    rw [bd_bjoin K (m := m) (fun s hs => ((supp_iff K).1 hx s hs).2)
      (fun s t hs ht => hlt (hxA s hs) (hyA t ht)), hbx, hby, map_zero, map_zero,
      LinearMap.zero_apply, smul_zero, add_zero])
  refine mul_ne_zero hfx hgy ?_
  rw [← hF hxA hyA, ← hwb]
  exact eq_of_supp K hw (F ∘ₗ bd K) 0 fun u hu _ => by
    rw [LinearMap.comp_apply, bd_single_one, hF0 u hu, LinearMap.zero_apply]

/-- A complex with the empty face that is not `(d - 1)`-Leray has an induced subcomplex with a cycle
that has at least `d` vertices and does not bound. -/
theorem exists_not_acyc_of_le_lerayNumber {X : Set (Finset β)} (hX : ∅ ∈ X) {d : ℕ}
    (hd : (d : ℕ∞) ≤ lerayNumber K X) : ∃ a ≥ d, ∃ W, ¬ Acyc K (induced X W) a := by
  cases d with
  | zero =>
    refine ⟨0, le_rfl, ∅, fun h => ?_⟩
    obtain ⟨y, hy, hyb⟩ := h (single ∅ 1)
      (Finsupp.single_mem_supported K _ ⟨⟨hX, Subset.refl _⟩, rfl⟩)
      (by simp [bd_single_one, bdFace])
    have hy0 : y = 0 := by
      ext s
      by_contra hs
      obtain ⟨⟨-, h1⟩, h2⟩ := (supp_iff K).1 hy s hs
      rw [subset_empty.1 h1] at h2
      exact absurd h2 (by simp)
    rw [hy0, map_zero] at hyb
    exact one_ne_zero ((single_eq_zero (a := (∅ : Finset β))).1 hyb.symm)
  | succ e =>
    have h : ¬ IsLeray K e X := fun h => by
      have := hd.trans h.lerayNumber_le
      exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self e)
    rw [isLeray_iff_acyc] at h
    push Not at h
    obtain ⟨W, n, hn, h⟩ := h
    exact ⟨n, hn, W, h⟩

end Block

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {K : Type*} [Field K]

/-- **The Leray number of a join.** Over a field, `L(X * Y) = L(X) + L(Y)` for complexes that
contain the empty face. -/
theorem lerayNumber_join {X : Set (Finset α)} {Y : Set (Finset β)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) (hX0 : X.Nonempty) (hY0 : Y.Nonempty) :
    lerayNumber K (join X Y) = lerayNumber K X + lerayNumber K Y := by
  classical
  refine (lerayNumber_join_le hX hY).antisymm ?_
  have h0X : ∅ ∈ X := let ⟨s, hs⟩ := hX0; hX (empty_subset s) hs
  have h0Y : ∅ ∈ Y := let ⟨s, hs⟩ := hY0; hY (empty_subset s) hs
  have key : ∀ d e : ℕ, (d : ℕ∞) ≤ lerayNumber K X → (e : ℕ∞) ≤ lerayNumber K Y →
      ((d + e : ℕ) : ℕ∞) ≤ lerayNumber K (join X Y) := by
    intro d e hd he
    obtain ⟨a, ha, W, hW⟩ := exists_not_acyc_of_le_lerayNumber h0X hd
    obtain ⟨b, hb, W', hW'⟩ := exists_not_acyc_of_le_lerayNumber h0Y he
    refine le_iInf₂ fun D hD => ?_
    by_contra hlt
    have hlt' : D < a + b := by
      have : D < d + e := by exact_mod_cast not_le.1 hlt
      omega
    have h1 := hD.acyc (W.image inlLex ∪ W'.image inrLex) hlt'
    have h2 : induced (join X Y) (W.image inlLex ∪ W'.image inrLex) =
        blockJoin (Finset.image inlLex '' induced X W) (Finset.image inrLex '' induced Y W') := by
      rw [← join_eq_blockJoin]
      ext u
      rw [mem_induced, mem_join, mem_join, mem_induced, mem_induced]
      have h3 : u ⊆ W.image inlLex ∪ W'.image inrLex ↔ leftPart u ⊆ W ∧ rightPart u ⊆ W' := by
        constructor
        · intro h
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · have := h (mem_leftPart.1 ha)
            simpa [inlLex_injective.eq_iff, (inlLex_ne_inrLex a _).symm] using this
          · have := h (mem_rightPart.1 hb)
            simpa [inrLex_injective.eq_iff, inlLex_ne_inrLex _ b] using this
        · rintro ⟨h1, h2⟩ x hx
          obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := lexSum_cases x
          · exact mem_union_left _ (mem_image_of_mem _ (h1 (mem_leftPart.2 hx)))
          · exact mem_union_right _ (mem_image_of_mem _ (h2 (mem_rightPart.2 hx)))
      rw [h3]
      tauto
    rw [h2] at h1
    rcases acyc_or_acyc_of_acyc_blockJoin (A := Set.range inlLex) (by
        rintro _ ⟨a, rfl⟩ b hb
        obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := lexSum_cases b
        · exact absurd ⟨c, rfl⟩ hb
        · exact Sum.Lex.inl_lt_inr a c) (by
        rintro _ ⟨s, -, rfl⟩ x hx
        obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact ⟨a, rfl⟩) (by
        rintro _ ⟨s, -, rfl⟩ x hx ⟨a, ha⟩
        obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact inlLex_ne_inrLex a b ha) h1 with h | h
    · exact hW ((acyc_image_iff inlLex_injective).1 h)
    · exact hW' ((acyc_image_iff inrLex_injective).1 h)
  -- the sum is the supremum of the sums of smaller natural numbers
  refine ENat.forall_natCast_le_iff_le.1 fun n hn => ?_
  obtain ⟨d, e, hd, he, rfl⟩ : ∃ d e : ℕ, (d : ℕ∞) ≤ lerayNumber K X ∧
      (e : ℕ∞) ≤ lerayNumber K Y ∧ d + e = n := by
    by_cases h1 : (n : ℕ∞) ≤ lerayNumber K X
    · exact ⟨n, 0, h1, by simp, rfl⟩
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 h1))
    rw [← hd] at h1 hn ⊢
    have h2 : d < n := by exact_mod_cast not_le.1 h1
    refine ⟨d, n - d, le_rfl, ?_, by omega⟩
    have h3 : (n : ℕ∞) = d + (n - d : ℕ) := by exact_mod_cast (by omega : n = d + (n - d))
    rw [h3] at hn
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top d)).1 hn
  exact key d e hd he

end TopComb.Leray

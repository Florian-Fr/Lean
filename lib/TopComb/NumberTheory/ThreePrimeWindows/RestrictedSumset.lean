module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Restricted sumsets and a robust Kneser-type bound

For finite subsets `A`, `B` of an abelian group and a set `Γ ⊆ A × B` of pairs, the restricted
sumset `A +_Γ B` is the set of all sums `a + b` with `(a, b) ∈ Γ`. Following X. Shao and M. W. Xu,
`A +_Γ B` is `(K, s)`-regular if every element of `A` (resp. `B`) is paired in `Γ` with all but at
most `s` elements of `B` (resp. `A`), and every sum with at least `K` representations `a + b` lies
in `A +_Γ B`.

* `TopComb.NumberTheory.ThreePrimeWindows.restrictedSum`, `repCount`, `IsRegular`: the
  definitions;
* `TopComb.NumberTheory.ThreePrimeWindows.goldenRatio_mul_card_sub_lt_card_restrictedSum`:
  **Shao–Xu, Proposition 3.1.** If `A +_Γ B` is `(K, s)`-regular, `|A| ≤ |B|` and
  `A +_Γ B ≠ A + B`, then `|A +_Γ B| > θ |A| - K - 2 s` with `θ = (1 + √5) / 2`.

The proof is the one of the source (four steps: a popular sum `σ`, many representations of the
differences, `(A - A) ∪ (B - B) + σ ⊆ A +_Γ B`, and a lower bound for `(A - A) ∪ (B - B)`). In
Step 2 of the source the differences `b' - b` are taken with `b, b' ∈ B`.

## References

* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060, Section 3.
-/

@[expose] public section

open Finset Pointwise

namespace TopComb.NumberTheory.ThreePrimeWindows

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The restricted sumset `A +_Γ B = {a + b | (a, b) ∈ Γ}`. -/
def restrictedSum (Γ : Finset (G × G)) : Finset G := Γ.image fun p => p.1 + p.2

/-- The number `r_{A + B}(x)` of pairs `(a, b) ∈ A × B` with `a + b = x`. -/
def repCount (A B : Finset G) (x : G) : ℕ := #{p ∈ A ×ˢ B | p.1 + p.2 = x}

/-- `A +_Γ B` is `(K, s)`-regular (Shao–Xu, Definition 2.1): `Γ ⊆ A × B`, each element of `A`
or of `B` misses at most `s` partners in `Γ`, and each sum with at least `K` representations lies
in `A +_Γ B`. -/
structure IsRegular (A B : Finset G) (Γ : Finset (G × G)) (K s : ℝ) : Prop where
  subset : Γ ⊆ A ×ˢ B
  left : ∀ a ∈ A, (#{b ∈ B | (a, b) ∉ Γ} : ℝ) ≤ s
  right : ∀ b ∈ B, (#{a ∈ A | (a, b) ∉ Γ} : ℝ) ≤ s
  popular : ∀ x, K ≤ repCount A B x → x ∈ restrictedSum Γ

theorem mem_restrictedSum {Γ : Finset (G × G)} {x : G} :
    x ∈ restrictedSum Γ ↔ ∃ p ∈ Γ, p.1 + p.2 = x := by
  simp [restrictedSum]

theorem add_mem_restrictedSum {Γ : Finset (G × G)} {a b : G} (h : (a, b) ∈ Γ) :
    a + b ∈ restrictedSum Γ :=
  mem_restrictedSum.2 ⟨_, h, rfl⟩

theorem restrictedSum_subset_add {A B : Finset G} {Γ : Finset (G × G)} (h : Γ ⊆ A ×ˢ B) :
    restrictedSum Γ ⊆ A + B := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_restrictedSum.1 hx
  have := mem_product.1 (h hp)
  exact add_mem_add this.1 this.2

theorem repCount_comm (A B : Finset G) (x : G) : repCount A B x = repCount B A x := by
  unfold repCount
  refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
  · simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, add_comm, hp.2]⟩
  · simpa using h
  · simp only [mem_filter, mem_product] at hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap]
    exact ⟨⟨hq.1.2, hq.1.1⟩, by rw [add_comm, hq.2]⟩

/-- `r_{A + B}(x)` is the number of `a ∈ A` with `x - a ∈ B`. -/
theorem repCount_eq_card_filter (A B : Finset G) (x : G) :
    repCount A B x = #{a ∈ A | x - a ∈ B} := by
  unfold repCount
  refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun a ha => ?_)
  · simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨hp.1.1, by rw [← hp.2, add_sub_cancel_left]; exact hp.1.2⟩
  · simp only [mem_filter] at hp hq
    refine Prod.ext h ?_
    have h1 := hp.2
    have h2 := hq.2
    rw [h] at h1
    exact add_left_cancel (h1.trans h2.symm)
  · simp only [mem_filter] at ha
    exact ⟨(a, x - a), by simp [ha.1, ha.2], rfl⟩

/-- A lower bound for `r_{X + Y}(z)` from an injective family of representations. -/
theorem le_repCount_of_injOn {X Y W : Finset G} {z : G} (f : G → G)
    (hX : ∀ w ∈ W, f w ∈ X) (hY : ∀ w ∈ W, z - f w ∈ Y) (hf : Set.InjOn f W) :
    #W ≤ repCount X Y z := by
  rw [repCount_eq_card_filter]
  refine card_le_card_of_injOn f (fun w hw => ?_) hf
  simp only [coe_filter, Set.mem_ofPred_eq]
  exact ⟨hX w hw, hY w hw⟩

section Proposition31

variable {X Y S : Finset G} {n s K : ℝ}

/-- Steps 2 and 3 of Shao–Xu, Proposition 3.1, for one of the two sets: if `σ` has at least
`(θ - 1) n` representations, then `y' - y + σ ∈ S` for all `y, y' ∈ Y`. -/
theorem sub_add_mem_of_popular (hn : n ≤ #X)
    (hXY : ∀ y ∈ Y, (#{x ∈ X | x + y ∉ S} : ℝ) ≤ s)
    (hpop : ∀ z, K ≤ repCount X Y z → z ∈ S)
    (hS : (#S : ℝ) ≤ Real.goldenRatio * n - K - 2 * s) {σ : G}
    (hσ : (Real.goldenRatio - 1) * n ≤ #{x ∈ X | σ - x ∈ Y}) {y y' : G} (hy : y ∈ Y)
    (hy' : y' ∈ Y) : y' - y + σ ∈ S := by
  set T := X.filter fun x => x + (y' - y) ∈ X with hT
  -- `T` is in bijection with `(X + y') ∩ (X + y)`.
  set U := X.image (· + y') with hU
  set V := X.image (· + y) with hV
  have hUV : U ∩ V = T.image (· + y') := by
    ext z
    simp only [hU, hV, hT, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have : x + (y' - y) = x' := by rw [← add_sub_cancel_right x' y, hxx']; abel
      rw [this]; exact hx'
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨_, hx', by abel⟩⟩
  have hcardU : #U = #X := card_image_of_injective _ (add_left_injective y')
  have hcardV : #V = #X := card_image_of_injective _ (add_left_injective y)
  have hcardT : #(U ∩ V) = #T := by
    rw [hUV]; exact card_image_of_injective _ (add_left_injective y')
  have hunion : U ∪ V ⊆ S ∪ ((X.filter fun x => x + y' ∉ S).image (· + y') ∪
      (X.filter fun x => x + y ∉ S).image (· + y)) := by
    intro z hz
    rw [mem_union] at hz
    by_cases hzS : z ∈ S
    · exact mem_union_left _ hzS
    refine mem_union_right _ ?_
    rcases hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_union_left _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, hzS⟩, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, hzS⟩, rfl⟩)
  have hcardUV : (#(U ∪ V) : ℝ) ≤ #S + s + s := by
    have h1 := card_le_card hunion
    have h2 := card_union_le S (((X.filter fun x => x + y' ∉ S).image (· + y')) ∪
      ((X.filter fun x => x + y ∉ S).image (· + y)))
    have h3 := card_union_le ((X.filter fun x => x + y' ∉ S).image (· + y'))
      ((X.filter fun x => x + y ∉ S).image (· + y))
    have h4 := card_image_le (s := X.filter fun x => x + y' ∉ S) (f := (· + y'))
    have h5 := card_image_le (s := X.filter fun x => x + y ∉ S) (f := (· + y))
    have h6 := hXY y' hy'
    have h7 := hXY y hy
    have : (#(U ∪ V) : ℝ) ≤ #S + #(X.filter fun x => x + y' ∉ S) +
        #(X.filter fun x => x + y ∉ S) := by exact_mod_cast by omega
    linarith
  have hTbound : (2 * #X : ℝ) - #S - 2 * s ≤ #T := by
    have := card_union_add_card_inter U V
    rw [hcardU, hcardV, hcardT] at this
    have : (#(U ∪ V) : ℝ) + #T = #X + #X := by exact_mod_cast this
    linarith
  -- Intersect `T` with the representations of `σ`.
  set F := X.filter fun x => σ - x ∈ Y with hF
  have hW : (#T : ℝ) + #F - #X ≤ #(T ∩ F) := by
    have h1 := card_union_add_card_inter T F
    have h2 : #(T ∪ F) ≤ #X := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have : (#(T ∪ F) : ℝ) + #(T ∩ F) = #T + #F := by exact_mod_cast h1
    have : (#(T ∪ F) : ℝ) ≤ #X := by exact_mod_cast h2
    linarith
  have hK : K ≤ #(T ∩ F) := by linarith
  have hrep : #(T ∩ F) ≤ repCount X Y (y' - y + σ) := by
    refine le_repCount_of_injOn (fun x => x + (y' - y)) (fun w hw => ?_) (fun w hw => ?_)
      (fun a _ b _ h => add_right_cancel h)
    · exact (mem_filter.1 (mem_inter.1 hw).1).2
    · have := (mem_filter.1 (mem_inter.1 hw).2).2
      convert this using 1
      abel
  exact hpop _ (hK.trans (by exact_mod_cast hrep))

end Proposition31

/-- **Shao–Xu, Proposition 3.1.** Let `A`, `B` be finite subsets of an abelian group with
`|A| ≤ |B|`, and let `A +_Γ B` be `(K, s)`-regular with `K, s ≥ 0`. If `A +_Γ B ≠ A + B`, then
`|A +_Γ B| > θ |A| - K - 2 s`, where `θ = (1 + √5) / 2` is the golden ratio. -/
theorem goldenRatio_mul_card_sub_lt_card_restrictedSum {A B : Finset G} {Γ : Finset (G × G)}
    {K s : ℝ} (h : IsRegular A B Γ K s) (hK : 0 ≤ K) (hs : 0 ≤ s) (hAB : #A ≤ #B)
    (hne : restrictedSum Γ ≠ A + B) :
    Real.goldenRatio * #A - K - 2 * s < #(restrictedSum Γ) := by
  set S := restrictedSum Γ with hSdef
  set n : ℝ := (#A : ℝ) with hn
  by_contra hlt
  push Not at hlt
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hφsq := Real.goldenRatio_sq
  -- A sum outside `S`.
  obtain ⟨z, hzAB, hzS⟩ : ∃ z ∈ A + B, z ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Subset.antisymm (restrictedSum_subset_add h.subset) hall)
  obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := mem_add.1 hzAB
  have hnB : n ≤ #B := by rw [hn]; exact_mod_cast hAB
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast card_pos.2 ⟨a₀, ha₀⟩
  -- `n > s`, since otherwise `|S| < 0`.
  have hns : s < n := by
    by_contra hns
    push Not at hns
    have : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    nlinarith
  -- The size of `Γ`: `|Γ| ≥ n (n - s)`.
  have hΓ : n * (n - s) ≤ #Γ := by
    have hsplit := card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => p ∈ Γ)
    have hfilt : (A ×ˢ B).filter (fun p => p ∈ Γ) = Γ := by
      ext p; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hp => h.subset hp
    rw [hfilt, card_product] at hsplit
    have hcompl : #((A ×ˢ B).filter fun p => p ∉ Γ) = ∑ a ∈ A, #{b ∈ B | (a, b) ∉ Γ} := by
      simp only [card_filter, sum_product]
    have hle : (∑ a ∈ A, (#{b ∈ B | (a, b) ∉ Γ} : ℝ)) ≤ ∑ _a ∈ A, s :=
      sum_le_sum fun a ha => h.left a ha
    rw [sum_const, nsmul_eq_mul] at hle
    have : (#Γ : ℝ) + ∑ a ∈ A, (#{b ∈ B | (a, b) ∉ Γ} : ℝ) = n * #B := by
      rw [hn]; exact_mod_cast (hcompl ▸ hsplit)
    nlinarith
  -- Step 1: a popular sum `σ`.
  have hΓpos : 0 < #Γ := by
    have : (0 : ℝ) < #Γ := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hΓ
    exact_mod_cast this
  have hSne : S.Nonempty := (card_pos.1 hΓpos).image _
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  obtain ⟨σ, -, hσ⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Γ) (t := S) (f := fun p => p.1 + p.2) (b := (#Γ : ℝ) / #S)
    (fun p hp => add_mem_restrictedSum hp) hSne
    (by rw [nsmul_eq_mul, mul_div_cancel₀ _ hSpos.ne'])
  have hfib : #{p ∈ Γ | p.1 + p.2 = σ} ≤ repCount A B σ :=
    card_le_card fun p hp => by
      simp only [mem_filter] at hp ⊢; exact ⟨h.subset hp.1, hp.2⟩
  have hσA : (Real.goldenRatio - 1) * n ≤ #{a ∈ A | σ - a ∈ B} := by
    rw [← repCount_eq_card_filter]
    refine le_trans ?_ (hσ.trans (by exact_mod_cast hfib))
    rw [le_div_iff₀ hSpos]
    have hSφ : (#S : ℝ) ≤ Real.goldenRatio * (n - s) := by nlinarith
    calc (Real.goldenRatio - 1) * n * #S ≤ (Real.goldenRatio - 1) * n *
          (Real.goldenRatio * (n - s)) :=
          mul_le_mul_of_nonneg_left hSφ (mul_nonneg (by linarith) (by linarith))
      _ = n * (n - s) := by linear_combination n * (n - s) * hφsq
      _ ≤ #Γ := hΓ
  have hσB : (Real.goldenRatio - 1) * n ≤ #{b ∈ B | σ - b ∈ A} := by
    rw [← repCount_eq_card_filter, ← repCount_comm, repCount_eq_card_filter]; exact hσA
  -- Steps 2 and 3: `(B - B) + σ ⊆ S` and `(A - A) + σ ⊆ S`.
  have hleA : ∀ b ∈ B, (#{a ∈ A | a + b ∉ S} : ℝ) ≤ s := by
    intro b hb
    refine le_trans ?_ (h.right b hb)
    refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
    simp only [mem_filter] at ha ⊢
    exact ⟨ha.1, fun hΓ' => ha.2 (add_mem_restrictedSum hΓ')⟩
  have hleB : ∀ a ∈ A, (#{b ∈ B | b + a ∉ S} : ℝ) ≤ s := by
    intro a ha
    refine le_trans ?_ (h.left a ha)
    refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
    simp only [mem_filter] at hb ⊢
    exact ⟨hb.1, fun hΓ' => hb.2 (by rw [add_comm]; exact add_mem_restrictedSum hΓ')⟩
  have hBB : ∀ b ∈ B, ∀ b' ∈ B, b' - b + σ ∈ S := fun b hb b' hb' =>
    sub_add_mem_of_popular (X := A) le_rfl hleA h.popular hlt hσA hb hb'
  have hAA : ∀ a ∈ A, ∀ a' ∈ A, a' - a + σ ∈ S := fun a ha a' ha' =>
    sub_add_mem_of_popular (X := B) hnB hleB
      (fun z hz => h.popular z (by rwa [repCount_comm])) hlt hσB ha ha'
  -- Step 4: `|(A - a₀) ∪ (b₀ - B)| > 2 n - K`.
  set U₁ := A.image (· - a₀)
  set U₂ := B.image (b₀ - ·)
  have hU : #((U₁ ∪ U₂).image (· + σ)) ≤ #S := by
    refine card_le_card fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hw; exact hAA a₀ ha₀ a ha
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hw; exact hBB b hb b₀ hb₀
  rw [card_image_of_injective _ (add_left_injective σ)] at hU
  have hinter : #(U₁ ∩ U₂) ≤ repCount A B (a₀ + b₀) := by
    refine le_repCount_of_injOn (fun w => w + a₀) (fun w hw => ?_) (fun w hw => ?_)
      (fun x _ y _ hxy => add_right_cancel hxy)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_inter.1 hw).1
      simpa using ha
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_inter.1 hw).2
      convert hb using 1; abel
  have hrep : (repCount A B (a₀ + b₀) : ℝ) < K := by
    by_contra hK'
    exact hzS (h.popular _ (not_lt.1 hK'))
  have hU₁ : #U₁ = #A := card_image_of_injective _ (sub_left_injective)
  have hU₂ : #U₂ = #B := card_image_of_injective _ (sub_right_injective)
  have hUU := card_union_add_card_inter U₁ U₂
  rw [hU₁, hU₂] at hUU
  have hUU' : (#(U₁ ∪ U₂) : ℝ) + #(U₁ ∩ U₂) = #A + #B := by exact_mod_cast hUU
  have hU' : (#(U₁ ∪ U₂) : ℝ) ≤ #S := by exact_mod_cast hU
  have hinter' : (#(U₁ ∩ U₂) : ℝ) ≤ repCount A B (a₀ + b₀) := by exact_mod_cast hinter
  nlinarith

end TopComb.NumberTheory.ThreePrimeWindows

end

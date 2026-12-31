module

public import TopComb.LoopHomology.CubicalClass
public import TopComb.Hedetniemi.Gysin.DiagonalSquaring
public import TopComb.WreathSquare.InfiniteComparison

/-!
# Topological monoids with vanishing cup squares

Let `G` be a path connected topological monoid, `k ≥ 2`, and let `ζₛ ∈ H_{k 2ˢ - 1}(G; 𝔽₂)`,
`s ≥ 0`, be classes that generate the homology of `G` in positive degrees as a right ideal:
`Hₙ(G; 𝔽₂)` is spanned by the Pontryagin products `ζₛ · β` for `n > 0`.  Then the homology groups
of `G` are finite dimensional and `a ∪ a = 0` for every class `a ∈ Hᵖ(G; 𝔽₂)` of positive degree.

For the proof let `μ` be the product of `G`.  Then `⟨a², ζₛ · β⟩ = ⟨(μ^* a)², ζₛ × β⟩`, and
`μ^* a` is a sum of cross products `c × d`.  Squaring is additive modulo 2 and
`(c × d)² = c² × d²`, so that the value is a sum of terms `⟨c², ζₛ⟩ ⟨d², β⟩`.  A term can only be
nonzero if `2 deg c = k 2ˢ - 1`.  Then `s = 0` and `0 < deg c < k - 1`, and the cohomology of `G`
vanishes in these degrees.

## Main results

* `TopComb.LoopHomology.crossEval_cup_self_eq_zero`: the value of a square `u ∪ u` of a class of
  `X × Y` on a cross product `ζ × β` vanishes if `X` has no classes of half the degree of `ζ`.
* `TopComb.LoopHomology.finite_homology_of_span_pontryagin`: the homology groups are finite
  dimensional.
* `TopComb.LoopHomology.cup_self_eq_zero_of_span_pontryagin`: the cup squares vanish.
* `TopComb.LoopHomology.cup_self_eq_zero_of_generated`: the same, with the hypothesis on the
  homology expressed by normalized cubical chains.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.C, for the Pontryagin product and its relation to the
  cup product.
-/

@[expose] public section

noncomputable section

open TauCeti Module HomologicalComplex

namespace TopComb.LoopHomology

open Height (H HomologyGroup dualEquiv pushHomology cup cross crossRing crossRing_mul crossRing_cls
  cls cls_mul cls_injective)
open Postnikov (pull)
open WreathSquareSpectral (crossEval crossEval_apply crossEval_add crossEval_cross
  crossEval_cross_of_ne homologyProduct)

local notation "𝔽" => ZMod 2

/-! ### Squares on a product -/

section Product

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

/-- `(c × d) ∪ (c × d) = (c ∪ c) × (d ∪ d)` modulo 2. -/
theorem cup_cross_self {i j : ℕ} (h : p + p = n) (hij : i + j = p) (h' : (i + i) + (j + j) = n)
    (c : H X i) (d : H Y j) :
    cup h (cross hij c d) (cross hij c d) = cross h' (cup rfl c c) (cup rfl d d) := by
  refine cls_injective (X := X × Y) n ?_
  rw [← cls_mul h, ← crossRing_cls hij, ← crossRing_cls h', crossRing_mul, cls_mul rfl, cls_mul rfl]

/-- Squaring is additive modulo 2. -/
theorem cup_self_add (h : p + p = n) (u v : H X p) :
    cup h (u + v) (u + v) = cup h u u + cup h v v := by
  have h2 : cup h u v + cup h u v = 0 := by
    rw [← two_smul 𝔽, show (2 : 𝔽) = 0 by decide, zero_smul]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Height.cup_comm h h v u,
    add_assoc, ← add_assoc (cup h u v) (cup h u v), h2, zero_add]

/-- The value of the square of a class of `X × Y` on a cross product `ζ × β` is zero, if there are
no nonzero classes of `X` of half the degree of `ζ`. -/
theorem crossEval_cup_self_eq_zero (hY : ∀ j, Module.Finite 𝔽 (H Y j)) (h : p + p = n) {e m : ℕ}
    (he : e + m = n) (hX : ∀ i, i + i = e → Subsingleton (H X i)) (u : H (X × Y) p)
    (ζ : HomologyGroup X e) (β : HomologyGroup Y m) : crossEval he (cup h u u) ζ β = 0 := by
  have hu : u ∈ Submodule.span 𝔽 {z : H (X × Y) p | ∃ i j, ∃ (h : i + j = p) (a : H X i)
      (b : H Y j), cross h a b = z} := by
    rw [Height.span_cross hY]
    trivial
  have h0 : crossEval he (cup h (0 : H (X × Y) p) 0) ζ β = 0 := by
    rw [map_zero, crossEval_apply, map_zero, LinearMap.zero_apply]
  induction hu using Submodule.span_induction with
  | zero => exact h0
  | add u v _ _ hu hv =>
    rw [cup_self_add, crossEval_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv, add_zero]
  | smul r u _ hu =>
    rcases Height.bit r with rfl | rfl
    · rwa [zero_smul]
    · rwa [one_smul]
  | mem u hu =>
    obtain ⟨i, j, hij, c, d, rfl⟩ := hu
    have h' : (i + i) + (j + j) = n := by omega
    rw [cup_cross_self h hij h']
    by_cases hi : i + i = e
    · subst hi
      obtain rfl : j + j = m := by omega
      have := hX i rfl
      rw [crossEval_cross, Subsingleton.elim c 0, map_zero, map_zero, LinearMap.zero_apply,
        zero_mul]
    · rw [crossEval_cross_of_ne he h' (Ne.symm hi)]
      rfl

end Product

/-! ### The homology of the monoid -/

variable {G : Type} [TopologicalSpace G] [Monoid G] [ContinuousMul G] {k : ℕ}

/-- The products `ζₛ · β` in `Hₙ(G; 𝔽₂)`. -/
def generatedClasses (ζ : ∀ s, Homol 𝔽 G (k * 2 ^ s - 1)) (n : ℕ) : Set (Homol 𝔽 G n) :=
  {y | ∃ s m, ∃ (h : k * 2 ^ s - 1 + m = n) (β : Homol 𝔽 G m), y = pontryagin _ _ _ h (ζ s) β}

private theorem two_pow_le_mul (hk : 2 ≤ k) (s : ℕ) : 2 * 2 ^ s ≤ k * 2 ^ s :=
  Nat.mul_le_mul_right _ hk

variable {ζ : ∀ s, Homol 𝔽 G (k * 2 ^ s - 1)}

/-- The homology vanishes in the degrees `0 < n < k - 1`. -/
theorem subsingleton_homology_of_span_pontryagin
    (hζ : ∀ n ≠ 0, Submodule.span 𝔽 (generatedClasses ζ n) = ⊤) {n : ℕ} (h0 : n ≠ 0)
    (hn : n < k - 1) : Subsingleton (Homol 𝔽 G n) := by
  have h : generatedClasses ζ n = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨s, m, h, -⟩
    have := Nat.mul_le_mul_left k (Nat.one_le_two_pow (n := s))
    omega
  have h1 := hζ n h0
  rw [h, Submodule.span_empty] at h1
  exact (Submodule.subsingleton_iff 𝔽).1 (subsingleton_of_bot_eq_top h1)

/-- **The homology groups are finite dimensional.** -/
theorem finite_homology_of_span_pontryagin [PathConnectedSpace G] (hk : 2 ≤ k)
    (hζ : ∀ n ≠ 0, Submodule.span 𝔽 (generatedClasses ζ n) = ⊤) (n : ℕ) :
    Module.Finite 𝔽 (Homol 𝔽 G n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | h0
    · exact Module.Finite.of_surjective (LinearMap.toSpanSingleton 𝔽 _ (pointClass 𝔽 (1 : G)))
        (bijective_smul_pointClass (R := 𝔽) (1 : G)).2
    · let P : Submodule 𝔽 (Homol 𝔽 G n) := ⨆ (s : Fin (n + 1)) (m : Fin n)
        (h : k * 2 ^ (s : ℕ) - 1 + m = n), LinearMap.range (pontryagin _ _ _ h (ζ s))
      have hP : P.FG := by
        refine Submodule.fg_iSup _ fun s ↦ Submodule.fg_iSup _ fun m ↦ Submodule.fg_iSup _
          fun h ↦ ?_
        have := ih m m.2
        rw [LinearMap.range_eq_map]
        exact Module.Finite.fg_top.map _
      suffices hT : P = ⊤ from ⟨hT ▸ hP⟩
      rw [← top_le_iff, ← hζ n h0, Submodule.span_le]
      rintro _ ⟨s, m, h, β, rfl⟩
      have h1 := two_pow_le_mul hk s
      have h2 : s < 2 ^ s := Nat.lt_two_pow_self
      have hs : s < n + 1 := by omega
      have hm : m < n := by omega
      exact Submodule.mem_iSup_of_mem ⟨s, hs⟩ (Submodule.mem_iSup_of_mem ⟨m, hm⟩
        (Submodule.mem_iSup_of_mem h ⟨β, rfl⟩))

/-- **Vanishing of the cup squares**: if the homology of `G` in positive degrees is spanned by the
products `ζₛ · β` with classes `ζₛ` of degree `k 2ˢ - 1`, then the square of every cohomology class
of positive degree is zero. -/
theorem cup_self_eq_zero_of_span_pontryagin [PathConnectedSpace G] (hk : 2 ≤ k)
    (hζ : ∀ n ≠ 0, Submodule.span 𝔽 (generatedClasses ζ n) = ⊤) {p n : ℕ} (hp : 0 < p)
    (h : p + p = n) (a : H G p) : cup h a a = 0 := by
  have hfin (j : ℕ) : Module.Finite 𝔽 (H G j) :=
    (Height.finite_iff_homology j).2 (finite_homology_of_span_pontryagin hk hζ j)
  refine (dualEquiv G n).map_eq_zero_iff.1 ?_
  suffices hker : LinearMap.ker (dualEquiv G n (cup h a a)) = ⊤ from LinearMap.ker_eq_top.1 hker
  refine top_le_iff.1 ((hζ n (by omega)).symm.le.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨s, m, he, β, rfl⟩
  have h1 : pontryagin _ _ _ he (ζ s) β = pushHomology (mulMap G) n
      (homologyProduct he (ζ s) β) := by
    have h2 := pontryagin_map_map (R := 𝔽) (ContinuousMap.id G) (ContinuousMap.id G) he (ζ s) β
    rw [ContinuousMap.singularHomologyMap_id, ContinuousMap.singularHomologyMap_id,
      mulFamily_id_id] at h2
    exact h2
  refine (congrArg (dualEquiv G n (cup h a a)) h1).trans
    ((Height.dualEquiv_pull (mulMap G) n _ _).symm.trans ?_)
  rw [Height.pull_cup]
  refine crossEval_cup_self_eq_zero hfin h he (fun i hi ↦ ?_) _ _ _
  refine (Height.subsingleton_iff_homology i).2 ?_
  rcases s with _ | s
  · rw [pow_zero, mul_one] at hi
    exact subsingleton_homology_of_span_pontryagin hζ (by omega) (by omega)
  · have h4 : k * 2 ^ (s + 1) = 2 * (k * 2 ^ s) := by ring
    have h5 := two_pow_le_mul hk s
    have h6 := Nat.one_le_two_pow (n := s)
    omega

/-! ### The hypothesis on the chains -/

/-- A homogeneous chain with vanishing differential comes from a cycle of the cubical chain
complex. -/
theorem exists_cycles_of_mem_chainsIn {m : ℕ} {x : normalizedCubicalChainAlgebra G 𝔽}
    (hx : x ∈ chainsIn 𝔽 (Set.univ : Set G) m) (hdx : cubicalChainDifferential G 𝔽 x = 0) :
    ∃ v : ((normalizedCubicalChainComplex 𝔽).obj (TopCat.of G)).cycles m,
      cubicalChainLof G 𝔽 m
        (((normalizedCubicalChainComplex 𝔽).obj (TopCat.of G)).iCycles m v) = x := by
  obtain ⟨c, rfl⟩ := exists_lof_eq_of_mem_chainsIn hx
  obtain ⟨v, hv⟩ := exists_cycle_of_differential_eq_zero (Y := TopCat.of G) c hdx
  exact ⟨v, congrArg _ hv⟩

/-- A combination of products `zₛ b` of cycles, `zₛ` of degree `k 2ˢ - 1`, is a cycle whose class
is a combination of products `ζₛ · β`, where `ζₛ` is the class of `zₛ`. -/
theorem exists_cubicalClass_mem_span (hk : 2 ≤ k)
    (v : ∀ s, ((normalizedCubicalChainComplex 𝔽).obj (TopCat.of G)).cycles (k * 2 ^ s - 1)) (n : ℕ)
    {a : normalizedCubicalChainAlgebra G 𝔽}
    (ha : a ∈ Submodule.span 𝔽 {y | ∃ s b,
      b ∈ chainsIn 𝔽 (Set.univ : Set G) (n + 1 - k * (2 ^ s : ℕ)) ∧
      cubicalChainDifferential G 𝔽 b = 0 ∧ y = cubicalChainLof G 𝔽 (k * 2 ^ s - 1)
        (((normalizedCubicalChainComplex 𝔽).obj (TopCat.of G)).iCycles _ (v s)) * b}) :
    ∃ u : ((normalizedCubicalChainComplex 𝔽).obj (TopCat.of G)).cycles n,
      cubicalChainLof G 𝔽 n
        (((normalizedCubicalChainComplex 𝔽).obj (TopCat.of G)).iCycles n u) = a ∧
      cubicalClass 𝔽 (TopCat.of G) n u ∈
        Submodule.span 𝔽 (generatedClasses (fun s ↦ cubicalClass 𝔽 (TopCat.of G) _ (v s)) n) := by
  induction ha using Submodule.span_induction with
  | zero => exact ⟨0, by rw [map_zero]; exact map_zero _, by rw [map_zero]; exact zero_mem _⟩
  | add a a' _ _ h h' =>
    obtain ⟨u, rfl, hu⟩ := h
    obtain ⟨u', rfl, hu'⟩ := h'
    exact ⟨u + u', by rw [map_add]; exact map_add _ _ _, by rw [map_add]; exact add_mem hu hu'⟩
  | smul r a _ h =>
    obtain ⟨u, rfl, hu⟩ := h
    exact ⟨r • u, by rw [map_smul]; exact map_smul _ _ _, by
      rw [map_smul]; exact Submodule.smul_mem _ _ hu⟩
  | mem a h =>
    obtain ⟨s, b, hb, hdb, rfl⟩ := h
    have h1 := two_pow_le_mul hk s
    have h2 := Nat.one_le_two_pow (n := s)
    by_cases hs : k * 2 ^ s ≤ n + 1
    · have hm : k * 2 ^ s - 1 + (n + 1 - k * 2 ^ s) = n := by omega
      have hb' : b ∈ chainsIn 𝔽 (Set.univ : Set G) ((n + 1 - k * 2 ^ s : ℕ) : ℤ) := by
        rw [Nat.cast_sub hs]
        exact_mod_cast hb
      obtain ⟨b, rfl⟩ := exists_cycles_of_mem_chainsIn hb' hdb
      obtain ⟨u, hu, hc⟩ := exists_cubicalClass_eq_pontryagin hm (v s) b
      exact ⟨u, hu, Submodule.subset_span ⟨s, _, hm, _, hc⟩⟩
    · have h3 : ((n + 1 : ℕ) : ℤ) < (k * 2 ^ s : ℕ) := by exact_mod_cast not_le.1 hs
      rw [chainsIn_of_neg _ (by push_cast at h3 ⊢; linarith), Submodule.mem_bot] at hb
      subst hb
      exact ⟨0, by rw [map_zero, mul_zero]; exact map_zero _, by rw [map_zero]; exact zero_mem _⟩

/-- **Vanishing of the cup squares**, in terms of cubical chains.  Let `zₛ` be cycles of degree
`k 2ˢ - 1` in the algebra of normalized cubical chains of `G` such that every cycle of positive
degree is the sum of a combination of products `zₛ b`, `b` a cycle, and a boundary.  Then the
square of every cohomology class of `G` of positive degree is zero. -/
theorem cup_self_eq_zero_of_generated {G : Type} [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [PathConnectedSpace G] (k : ℕ) (hk : 2 ≤ k)
    (z : ℕ → normalizedCubicalChainAlgebra G (ZMod 2))
    (hz : ∀ s, z s ∈ chainsIn (ZMod 2) (Set.univ : Set G) (k * (2 ^ s : ℕ) - 1))
    (hdz : ∀ s, cubicalChainDifferential G (ZMod 2) (z s) = 0)
    (hgen : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ chainsIn (ZMod 2) (Set.univ : Set G) n,
      cubicalChainDifferential G (ZMod 2) x = 0 →
      ∃ a ∈ Submodule.span (ZMod 2) {y | ∃ s b,
          b ∈ chainsIn (ZMod 2) (Set.univ : Set G) (n + 1 - k * (2 ^ s : ℕ)) ∧
          cubicalChainDifferential G (ZMod 2) b = 0 ∧ y = z s * b},
        ∃ w ∈ chainsIn (ZMod 2) (Set.univ : Set G) (n + 1),
          x = a + cubicalChainDifferential G (ZMod 2) w)
    (p n : ℕ) (hp : 0 < p) (h : p + p = n) (a : TopComb.Height.H (TopCat.of G) p) :
    TopComb.Height.cup h a a = 0 := by
  have hz' (s : ℕ) := exists_cycles_of_mem_chainsIn (m := k * 2 ^ s - 1) (x := z s) (by
    have h1 := two_pow_le_mul hk s
    have h2 := Nat.one_le_two_pow (n := s)
    rw [Nat.cast_sub (by omega)]
    exact_mod_cast hz s) (hdz s)
  choose v hv using hz'
  obtain rfl : (fun s ↦ cubicalChainLof G 𝔽 (k * 2 ^ s - 1)
    (((normalizedCubicalChainComplex 𝔽).obj (TopCat.of G)).iCycles _ (v s))) = z := funext hv
  refine cup_self_eq_zero_of_span_pontryagin
    (ζ := fun s ↦ cubicalClass 𝔽 (TopCat.of G) _ (v s)) hk (fun n hn ↦ ?_) hp h a
  refine top_le_iff.1 fun x _ ↦ ?_
  obtain ⟨x, rfl⟩ := cubicalClass_surjective n x
  obtain ⟨a, ha, w, hw, hxa⟩ := hgen n hn _ (lof_mem_chainsIn_univ _)
    (differential_iCycles (Y := TopCat.of G) x)
  obtain ⟨u, rfl, hu⟩ := exists_cubicalClass_mem_span hk v n ha
  obtain ⟨w, rfl⟩ := exists_lof_eq_of_mem_chainsIn (n := n + 1) (by exact_mod_cast hw)
  have hxu : cubicalClass 𝔽 (TopCat.of G) n (x - u) = 0 := by
    refine cubicalClass_eq_zero_of_eq_differential _ w ?_
    rw [map_sub]
    exact (map_sub _ _ _).trans (sub_eq_iff_eq_add'.2 hxa)
  rw [map_sub, sub_eq_zero] at hxu
  exact hxu ▸ hu

end TopComb.LoopHomology

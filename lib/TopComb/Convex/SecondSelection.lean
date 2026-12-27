module

public import TopComb.ColoredTverberg.BaranyLarmanPrime
public import TopComb.Combinatorics.MultipartiteCopies
public import TopComb.Leray.FractionalHelly
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.Bertrand

/-!
# The second selection lemma

Let `n` points be given in a real vector space of dimension `d`, in arbitrary position, and let `F`
be a family of at least `α C(n, d + 1)` of the sets of `d + 1` points. Then some point lies in the
convex hulls of at least `c α ^ s C(n, d + 1)` members of `F`, where `c > 0` and `s` depend on `d`
only.

* `TopComb.exists_div_mul_le_ncard_tuples`: the partite form. For `d + 1` families of `n` points
  each and a set `A` of at least `ε n ^ (d + 1)` tuples, some point lies in the convex hulls of at
  least `ε ^ s n ^ (d + 1) / selectionConstant d t` of the tuples.
* `TopComb.exists_div_mul_le_ncard_mem_convexHull`: **the second selection lemma**, with explicit
  constants.
* `TopComb.exists_second_selection`: the second selection lemma with constants that depend on `d`
  only.
* `TopComb.exists_rainbow_embeddings`: the form of the colored Tverberg theorem that is used.

The exponent is `s = t ^ (d + 1) - d`, where `t ≥ d + 1` is any number such that `t` or `t + 1` is
prime; there is such a number `t ≤ 2 d` if `d ≥ 1`. For `d = 1, 2, 3` one can take `t = 2, 3, 4` and
`s = 3, 25, 253`.

The proof follows the one in the literature. By the theorem of Erdős and Simonovits there are many
arrays of `d + 1` rows of `t` points such that all transversals belong to `A`. By the colored
Tverberg theorem for each of them there are `d + 1` disjoint transversals whose convex hulls have a
common point. Hence many of the `(d + 1)`-element subsets of `A` have a common point, and the
fractional Helly theorem applies. If `ε ^ (t ^ d) n` is bounded, then one of the given points
belongs to sufficiently many of the tuples.

## References

* I. Bárány, Z. Füredi, L. Lovász, *On the number of halving planes*, Combinatorica 10 (1990),
  175–183.
* N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman, *Point selections and weak ε-nets for convex
  hulls*, Combin. Probab. Comput. 1 (1992), 189–200.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 9.2.1.
-/

@[expose] public section

open Finset Module

namespace TopComb

/-- **The colored Tverberg theorem for `d + 1` parts**: let `t ≥ d + 1` be a number such that `t` or
`t + 1` is prime. From `d + 1` families of `t` points each in a space of dimension `d` one can
choose `d + 1` disjoint transversals whose convex hulls have a common point. -/
theorem exists_rainbow_embeddings {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d t : ℕ} (hd : finrank ℝ E = d) (hdt : d + 1 ≤ t)
    (ht : t.Prime ∨ (t + 1).Prime) (X : Fin (d + 1) → Fin t → E) :
    ∃ π : Fin (d + 1) → (Fin (d + 1) ↪ Fin t),
      (⋂ j, convexHull ℝ (Set.range fun c => X c (π c j))).Nonempty := by
  classical
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hd, finrank_euclideanSpace_fin])
  have hcard : ∀ c, t ≤ #{x ∈ (univ : Finset (Fin (d + 1) × Fin t)) | x.1 = c} := fun c => by
    have h : ({x ∈ (univ : Finset (Fin (d + 1) × Fin t)) | x.1 = c}) = {c} ×ˢ univ := by
      ext x
      simp [mem_product, -singleton_product]
    simp [h]
  obtain ⟨B, hdisj, hcol, y, hy⟩ : ∃ B : Fin t → Finset (Fin (d + 1) × Fin t),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (∀ i c, #{x ∈ B i | x.1 = c} = 1) ∧
      (⋂ i, convexHull ℝ ((fun x => L (X x.1 x.2)) '' (B i : Set (Fin (d + 1) × Fin t)))).Nonempty
      := by
    rcases ht with ht | ht
    · obtain ⟨B, -, h⟩ := exists_rainbow_simplices_of_prime ht
        (univ : Finset (Fin (d + 1) × Fin t)) (fun x => L (X x.1 x.2)) Prod.fst hcard
      exact ⟨B, h⟩
    · obtain ⟨B, -, h⟩ := exists_rainbow_simplices_of_succ_prime ht
        (univ : Finset (Fin (d + 1) × Fin t)) (fun x => L (X x.1 x.2)) Prod.fst hcard
      exact ⟨B, h⟩
  choose x hx using fun i c => card_eq_one.1 (hcol i c)
  have hxB (i c) : x i c ∈ B i ∧ (x i c).1 = c :=
    mem_filter.1 ((hx i c).symm ▸ mem_singleton_self _)
  have hinj (c) : Function.Injective fun j => (x j c).2 := by
    intro i j hij
    by_contra hne
    have h : x i c = x j c := Prod.ext ((hxB i c).2.trans (hxB j c).2.symm) hij
    exact disjoint_left.1 (hdisj i j hne) (hxB i c).1 (h ▸ (hxB j c).1)
  refine ⟨fun c => (Fin.castLEEmb hdt).trans ⟨_, hinj c⟩, L.symm y, Set.mem_iInter.2 fun j => ?_⟩
  have h := Set.mem_iInter.1 hy (Fin.castLE hdt j)
  have h1 : (fun x : Fin (d + 1) × Fin t => L (X x.1 x.2)) '' (B (Fin.castLE hdt j) : Set _) ⊆
      L.toLinearMap '' Set.range fun c => X c (x (Fin.castLE hdt j) c).2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzx : z = x (Fin.castLE hdt j) z.1 :=
      mem_singleton.1 (hx (Fin.castLE hdt j) z.1 ▸ mem_filter.2 ⟨hz, rfl⟩)
    exact ⟨_, ⟨z.1, rfl⟩, congrArg L (congrArg (X z.1) (congrArg Prod.snd hzx).symm)⟩
  have h2 := convexHull_mono h1 h
  rw [← LinearMap.image_convexHull] at h2
  obtain ⟨z, hz, rfl⟩ := h2
  simpa using hz

/-- The constant in the second selection lemma in dimension `d`, for a number `t ≥ d + 1` such that
`t` or `t + 1` is prime. -/
def selectionConstant (d t : ℕ) : ℕ :=
  (d + 1) * t.descFactorial (d + 1) ^ (d + 1) * boxConstant (d + 1) t

theorem selectionConstant_pos {d t : ℕ} (h : d + 1 ≤ t) : 0 < selectionConstant d t := by
  have h1 := Nat.descFactorial_pos.2 h
  have h2 := boxConstant_pos (d + 1) t
  unfold selectionConstant
  positivity

private theorem two_mul_boxConstant_le {d t : ℕ} (h : d + 1 ≤ t) :
    2 * t * boxConstant d t ≤ selectionConstant d t := by
  have h1 : 0 < (d + 1) * t.descFactorial (d + 1) ^ (d + 1) := by
    have := Nat.descFactorial_pos.2 h
    positivity
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ h1)
  rw [boxConstant_succ, mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  calc 2 * t ≤ 2 ^ (t + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))

section Tuples

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [Fintype V] {d t : ℕ}

/-- The number of intersecting `(d + 1)`-element subfamilies of the convex hulls of the tuples in
`A`, in the main range of the densities. -/
private theorem pow_mul_le_card_intersecting [FiniteDimensional ℝ E] [DecidableEq V]
    (hd : finrank ℝ E = d) (hdt : d + 1 ≤ t)
    (ht : t.Prime ∨ (t + 1).Prime) (q : Fin (d + 1) → V → E) (A : Finset (Fin (d + 1) → V))
    {ε : ℝ} (hε : 0 ≤ ε) (hA : ε * (Fintype.card V : ℝ) ^ (d + 1) ≤ #A)
    (hlarge : 2 * t * (boxConstant d t : ℝ) ≤ ε ^ t ^ d * Fintype.card V) :
    ε ^ t ^ (d + 1) * (Fintype.card V : ℝ) ^ ((d + 1) * (d + 1)) ≤
      boxConstant (d + 1) t * (t.descFactorial (d + 1) ^ (d + 1) * ((d + 1).factorial *
        {s : Finset A | #s = d + 1 ∧
          (⋂ w ∈ s, convexHull ℝ (Set.range fun i => q i (w.1 i))).Nonempty}.ncard)) := by
  classical
  have ht0 : 0 < t := by omega
  have hB := boxConstant_pos (d + 1) t
  have hn : 0 < Fintype.card V := by
    by_contra h
    rw [not_lt, Nat.le_zero] at h
    rw [h, Nat.cast_zero, mul_zero] at hlarge
    have h1 := boxConstant_pos d t
    have : (0 : ℝ) < 2 * t * (boxConstant d t : ℝ) := by positivity
    linarith
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  let U : A → Set E := fun w => convexHull ℝ (Set.range fun i => q i (w.1 i))
  let G : Finset (Finset A) := {s | #s = d + 1 ∧ (⋂ w ∈ s, U w).Nonempty}
  have hG : {s : Finset A | #s = d + 1 ∧
      (⋂ w ∈ s, convexHull ℝ (Set.range fun i => q i (w.1 i))).Nonempty}.ncard = #G := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp [G, U]
  rw [hG]
  -- the arrays of `d + 1` disjoint transversals with a common point
  let W : Finset (Fin (d + 1) × Fin (d + 1) → V) :=
    {u | ∃ f : Fin (d + 1) → A, univ.image f ∈ G ∧ ∀ c j, u (c, j) = (f j).1 c}
  have hW : #W ≤ (d + 1).factorial * #G := by
    have h := card_filter_image_mem (ι := Fin (d + 1)) (F := G) fun s hs => by
      simpa using (mem_filter.1 hs).2.1
    rw [Fintype.card_fin] at h
    rw [← h]
    refine (card_le_card fun u hu => ?_).trans
      (card_image_le (f := fun (f : Fin (d + 1) → A) (x : Fin (d + 1) × Fin (d + 1)) =>
        (f x.2).1 x.1))
    obtain ⟨f, hf, hu⟩ := (mem_filter.1 hu).2
    exact mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hf⟩, funext fun x => (hu x.1 x.2).symm⟩
  let e : (Fin (d + 1) → (Fin (d + 1) ↪ Fin t)) →
      (Fin (d + 1) × Fin (d + 1) ↪ Fin (d + 1) × Fin t) := fun π =>
    ⟨fun x => (x.1, π x.1 x.2), fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨c, j⟩ := x
      obtain ⟨c', j'⟩ := y
      obtain rfl : c = c' := h1
      exact Prod.ext rfl ((π c).injective h2)⟩
  have hsub : {v ∈ boxArrays A t | ∀ i, Function.Injective (v i)} ⊆
      (univ : Finset (Fin (d + 1) → (Fin (d + 1) ↪ Fin t))).biUnion fun π =>
        {v | (fun x => v (e π x).1 (e π x).2) ∈ W} := by
    intro v hv
    obtain ⟨hv, hvi⟩ := mem_filter.1 hv
    obtain ⟨π, hπ⟩ := exists_rainbow_embeddings hd hdt ht fun c a => q c (v c a)
    refine mem_biUnion.2 ⟨π, mem_univ _, mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _,
      fun j => ⟨fun c => v c (π c j), mem_boxArrays.1 hv fun c => π c j⟩, ?_, fun c j => rfl⟩⟩⟩
    refine mem_filter.2 ⟨mem_univ _, ?_, hπ.mono fun y hy => ?_⟩
    · rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro i j hij
      exact (π 0).injective (hvi 0 (congrFun (congrArg Subtype.val hij) 0))
    · refine Set.mem_iInter₂.2 fun w hw => ?_
      obtain ⟨j, -, rfl⟩ := mem_image.1 hw
      exact Set.mem_iInter.1 hy j
  have hT : #{v ∈ boxArrays A t | ∀ i, Function.Injective (v i)} ≤
      t.descFactorial (d + 1) ^ (d + 1) * ((d + 1).factorial * #G *
        Fintype.card V ^ ((d + 1) * t - (d + 1) * (d + 1))) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ ((d + 1).factorial * #G *
      Fintype.card V ^ ((d + 1) * t - (d + 1) * (d + 1))) fun π _ => ?_).trans_eq ?_
    · have h := card_filter_array_le (e π) W
      simp only [Fintype.card_prod, Fintype.card_fin] at h
      exact h.trans (Nat.mul_le_mul_right _ hW)
    · rw [smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin]
  have h1 := pow_div_le_card_injective_boxArrays ht0 A hε (by simpa using hA)
    (by simpa using hlarge)
  rw [Fintype.card_fin] at h1
  have hT' : (#{v ∈ boxArrays A t | ∀ i, Function.Injective (v i)} : ℝ) ≤
      (t.descFactorial (d + 1) : ℝ) ^ (d + 1) * ((d + 1).factorial * #G *
        (Fintype.card V : ℝ) ^ ((d + 1) * t - (d + 1) * (d + 1))) := by exact_mod_cast hT
  have h2 := h1.trans (by convert hT')
  have h3 : (Fintype.card V : ℝ) ^ ((d + 1) * t) = (Fintype.card V : ℝ) ^ ((d + 1) * (d + 1)) *
      (Fintype.card V : ℝ) ^ ((d + 1) * t - (d + 1) * (d + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.mul_le_mul_left _ hdt)]
  rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ ((d + 1) * t - (d + 1) * (d + 1)) := by positivity
  rw [← mul_le_mul_iff_left₀ hpos]
  linarith

/-- **The second selection lemma, partite form**, with explicit constants. Let `q 0, …, q d` be
families of `n` points each in a real vector space of dimension `d`, in arbitrary position, and let
`A` be a set of at least `ε n ^ (d + 1)` tuples of indices. Let `t ≥ d + 1` be a number such that
`t` or `t + 1` is prime. Then some point lies in the convex hulls of the points `q 0 (v 0), …, q d
(v d)` for at least `ε ^ s n ^ (d + 1) / selectionConstant d t` of the tuples `v ∈ A`, where `s = t
^ (d + 1) - d`. -/
theorem exists_div_mul_le_ncard_tuples [FiniteDimensional ℝ E] (hd : finrank ℝ E = d)
    (hdt : d + 1 ≤ t) (ht : t.Prime ∨ (t + 1).Prime) (q : Fin (d + 1) → V → E)
    (A : Finset (Fin (d + 1) → V)) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ε * (Fintype.card V : ℝ) ^ (d + 1) ≤ #A) :
    ∃ a : E, ε ^ (t ^ (d + 1) - d) / selectionConstant d t * (Fintype.card V : ℝ) ^ (d + 1) ≤
      {v | v ∈ A ∧ a ∈ convexHull ℝ (Set.range fun i => q i (v i))}.ncard := by
  classical
  have hC : (1 : ℝ) ≤ selectionConstant d t := by exact_mod_cast selectionConstant_pos hdt
  have hC0 : (0 : ℝ) < selectionConstant d t := by linarith
  have hs : d + 1 ≤ t ^ (d + 1) :=
    hdt.trans (Nat.le_self_pow (Nat.succ_ne_zero d) t)
  -- the trivial cases
  rcases (Fintype.card V).eq_zero_or_pos with hn | hn
  · exact ⟨0, by rw [hn, Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), mul_zero]; positivity⟩
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have h1 : ε = 0 := by
      refine le_antisymm (le_of_mul_le_mul_right (a := (Fintype.card V : ℝ) ^ (d + 1)) ?_
        (by positivity)) hε
      simpa using hA
    refine ⟨0, ?_⟩
    rw [h1, zero_pow (by omega), zero_div, zero_mul]
    positivity
  have hN : (0 : ℝ) < #A := by exact_mod_cast hAne.card_pos
  -- it is enough to consider the density `δ` of `A`
  set δ : ℝ := #A / (Fintype.card V : ℝ) ^ (d + 1) with hδ
  have hδA : δ * (Fintype.card V : ℝ) ^ (d + 1) = #A := div_mul_cancel₀ _ (by positivity)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    have := card_le_univ A
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have hεδ : ε ≤ δ := by rwa [hδ, le_div_iff₀ (by positivity)]
  suffices h : ∃ a : E, δ ^ (t ^ (d + 1) - d) / selectionConstant d t *
      (Fintype.card V : ℝ) ^ (d + 1) ≤
      {v | v ∈ A ∧ a ∈ convexHull ℝ (Set.range fun i => q i (v i))}.ncard by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, le_trans (by gcongr) ha⟩
  have hfin : ∀ P : (Fin (d + 1) → V) → Prop, {v | v ∈ A ∧ P v}.Finite := fun P =>
    Set.toFinite _
  rcases d.eq_zero_or_pos with rfl | hd0
  · -- dimension `0`
    have : Subsingleton E := finrank_zero_iff.1 hd
    refine ⟨0, ?_⟩
    have h1 : {v | v ∈ A ∧ (0 : E) ∈ convexHull ℝ (Set.range fun i => q i (v i))} = ↑A := by
      ext v
      simp only [Set.mem_ofPred_eq, mem_coe, and_iff_left_iff_imp]
      intro _
      rw [Subsingleton.elim (0 : E) (q 0 (v 0))]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    rw [h1, Set.ncard_coe_finset, ← hδA]
    gcongr
    refine (div_le_self (by positivity) hC).trans ?_
    exact pow_le_of_le_one hδ0.le hδ1 (by omega)
  rcases le_total (δ ^ t ^ d * Fintype.card V) (2 * t * (boxConstant d t : ℝ)) with hsmall | hlarge
  · -- small density: one of the points belongs to many tuples
    obtain ⟨x, -, hx⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := A)
      (t := (univ : Finset V)) (f := fun v => v 0) (b := (#A : ℝ) / Fintype.card V)
      (fun _ _ => mem_univ _) (card_pos.1 (by rwa [card_univ]))
      (by rw [card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne'])
    refine ⟨q 0 x, le_trans ?_ (hx.trans (Nat.cast_le.2 ?_))⟩
    · have h1 : t ^ d + (d + 1) ≤ t ^ (d + 1) := by
        have h2 : d + 1 ≤ t ^ d := hdt.trans (Nat.le_self_pow hd0.ne' t)
        have h3 : 2 * t ^ d ≤ t ^ (d + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      have h2 : δ ^ (t ^ (d + 1) - d) ≤ δ * δ ^ t ^ d := by
        rw [← pow_succ']
        exact pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
      have h3 : (2 * t * (boxConstant d t : ℝ)) ≤ selectionConstant d t := by
        exact_mod_cast two_mul_boxConstant_le hdt
      rw [div_mul_eq_mul_div, div_le_iff₀ hC0, ← hδA]
      calc δ ^ (t ^ (d + 1) - d) * (Fintype.card V : ℝ) ^ (d + 1)
          ≤ δ * δ ^ t ^ d * (Fintype.card V : ℝ) ^ (d + 1) := by gcongr
        _ = δ * (Fintype.card V : ℝ) ^ d * (δ ^ t ^ d * Fintype.card V) := by ring
        _ ≤ δ * (Fintype.card V : ℝ) ^ d * selectionConstant d t := by
            gcongr
            exact hsmall.trans h3
        _ = _ := by
            field_simp
            ring
    · rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun v hv => ?_) (hfin _)
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
      exact ⟨h1, subset_convexHull ℝ _ ⟨0, congrArg (q 0) h2⟩⟩
  · -- the main case
    have h1 := pow_mul_le_card_intersecting hd hdt ht q A hδ0.le hδA.le hlarge
    let U : A → Set E := fun w => convexHull ℝ (Set.range fun i => q i (w.1 i))
    set g := {s : Finset A | #s = d + 1 ∧ (⋂ w ∈ s, U w).Nonempty}.ncard with hg
    change _ ≤ (boxConstant (d + 1) t : ℝ) * (_ * (_ * (g : ℝ))) at h1
    have hg0 : 0 < g := by
      by_contra h
      rw [not_lt, Nat.le_zero] at h
      rw [h] at h1
      have : 0 < δ ^ t ^ (d + 1) * (Fintype.card V : ℝ) ^ ((d + 1) * (d + 1)) := by positivity
      simp only [Nat.cast_zero, mul_zero] at h1
      linarith
    have hg0' : (0 : ℝ) < g := by exact_mod_cast hg0
    have hNd : d + 1 ≤ #A := by
      obtain ⟨s, hs, -⟩ := Set.nonempty_of_ncard_ne_zero hg0.ne'
      have := card_le_univ s
      rwa [hs, Fintype.card_coe] at this
    have hch : (0 : ℝ) < (#A).choose (d + 1) := by exact_mod_cast Nat.choose_pos hNd
    obtain ⟨x, hx⟩ := Leray.exists_div_mul_le_ncard_of_convex (U := U)
      (fun w => convex_convexHull ℝ _) (by rwa [hd, Fintype.card_coe])
      (a := g / (#A).choose (d + 1)) (by positivity) (by
        rw [hd, Fintype.card_coe, div_mul_cancel₀ _ hch.ne'])
    rw [hd, Fintype.card_coe] at hx
    refine ⟨x, le_trans ?_ (hx.trans (Nat.cast_le.2 ?_))⟩
    · have h2 : ((#A).choose (d + 1) : ℝ) ≤ (#A : ℝ) ^ (d + 1) / (d + 1).factorial :=
        Nat.choose_le_pow_div (d + 1) #A
      have hD : 0 < t.descFactorial (d + 1) := Nat.descFactorial_pos.2 hdt
      have hB := boxConstant_pos (d + 1) t
      calc δ ^ (t ^ (d + 1) - d) / selectionConstant d t * (Fintype.card V : ℝ) ^ (d + 1)
          = #A * (δ ^ t ^ (d + 1) * (Fintype.card V : ℝ) ^ ((d + 1) * (d + 1))) /
              (selectionConstant d t * (#A : ℝ) ^ (d + 1)) := by
            have h3 : δ ^ t ^ (d + 1) = δ ^ (t ^ (d + 1) - d) * δ ^ d := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [h3, ← hδA]
            field_simp
            ring
        _ ≤ #A * (boxConstant (d + 1) t * (t.descFactorial (d + 1) ^ (d + 1) *
              ((d + 1).factorial * (g : ℝ)))) / (selectionConstant d t * (#A : ℝ) ^ (d + 1)) := by
            gcongr
        _ = g / ((#A : ℝ) ^ (d + 1) / (d + 1).factorial) / (d + 1) * #A := by
            unfold selectionConstant
            push_cast
            field_simp
        _ ≤ _ := by gcongr
    · rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun v => v ∈ A))]
      refine Set.ncard_le_ncard ?_ (hfin _)
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩

end Tuples

/-- **The second selection lemma**, with explicit constants. Let `p` be a family of `n` points in a
real vector space of dimension `d`, in arbitrary position, and let `F` be a family of at least `α
C(n, d + 1)` sets of `d + 1` indices. Let `t ≥ d + 1` be a number such that `t` or `t + 1` is prime.
Then some point lies in the convex hulls of at least `c α ^ s C(n, d + 1)` of the sets in `F`, where
`s = t ^ (d + 1) - d` and `c = 1 / (selectionConstant d t (d + 1) ^ ((d + 1) s))`. -/
theorem exists_div_mul_le_ncard_mem_convexHull {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype V] {d t : ℕ} (hd : finrank ℝ E = d) (hdt : d + 1 ≤ t)
    (ht : t.Prime ∨ (t + 1).Prime) (p : V → E) {F : Finset (Finset V)} (hF : ∀ S ∈ F, #S = d + 1)
    {α : ℝ} (hα : 0 ≤ α) (h : α * (Fintype.card V).choose (d + 1) ≤ #F) :
    ∃ a : E, (α / (d + 1) ^ (d + 1)) ^ (t ^ (d + 1) - d) / selectionConstant d t *
        (Fintype.card V).choose (d + 1) ≤
      {S | S ∈ F ∧ a ∈ convexHull ℝ (p '' (S : Set V))}.ncard := by
  classical
  have hC := selectionConstant_pos hdt
  rcases lt_or_ge (Fintype.card V) (d + 1) with hn | hn
  · refine ⟨0, ?_⟩
    rw [Nat.choose_eq_zero_of_lt hn]
    simp
  have h1 := div_mul_pow_le_card_filter_image_mem hF hα hn h
  push_cast at h1
  obtain ⟨a, ha⟩ := exists_div_mul_le_ncard_tuples hd hdt ht (fun _ => p)
    {w : Fin (d + 1) → V | univ.image w ∈ F} (by positivity) h1
  refine ⟨a, ?_⟩
  let F' : Finset (Finset V) := {S ∈ F | a ∈ convexHull ℝ (p '' (S : Set V))}
  have h2 : {S | S ∈ F ∧ a ∈ convexHull ℝ (p '' (S : Set V))}.ncard = #F' := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext S
    simp [F']
  have h3 : {v | v ∈ ({w | univ.image w ∈ F} : Finset (Fin (d + 1) → V)) ∧
      a ∈ convexHull ℝ (Set.range fun i => p (v i))}.ncard = (d + 1).factorial * #F' := by
    have h4 := card_filter_image_mem (ι := Fin (d + 1)) (F := F') fun S hS => by
      simpa using hF S (mem_filter.1 hS).1
    rw [Fintype.card_fin] at h4
    rw [← h4, ← Set.ncard_coe_finset]
    congr 1
    ext v
    have h5 : p '' Set.range v = Set.range fun i => p (v i) := (Set.range_comp p v).symm
    simp [F', h5]
  rw [h2]
  rw [h3, Nat.cast_mul] at ha
  have hf : (0 : ℝ) < (d + 1).factorial := by positivity
  rw [← mul_le_mul_iff_right₀ hf]
  refine le_trans ?_ ha
  have h6 : ((d + 1).factorial : ℝ) * (Fintype.card V).choose (d + 1) ≤
      (Fintype.card V : ℝ) ^ (d + 1) := by
    have := Nat.descFactorial_le_pow (Fintype.card V) (d + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  calc _ = (α / (d + 1) ^ (d + 1)) ^ (t ^ (d + 1) - d) / selectionConstant d t *
        ((d + 1).factorial * (Fintype.card V).choose (d + 1)) := by ring
    _ ≤ _ := by gcongr

/-- For every `d` there is a number `t ≥ d + 1` with `t ≤ 2 d + 1` such that `t` or `t + 1` is
prime. -/
theorem exists_prime_or_succ_prime (d : ℕ) :
    ∃ t, d + 1 ≤ t ∧ t ≤ 2 * d + 1 ∧ (t.Prime ∨ (t + 1).Prime) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · exact ⟨1, le_rfl, le_rfl, .inr Nat.prime_two⟩
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul d hd.ne'
    exact ⟨p, h1, by omega, .inl hp⟩

/-- **The second selection lemma**: for every `d` there are `c > 0` and `s ≤ (2 d + 1) ^ (d + 1)`
such that the following holds for every family of `n` points in a real vector space of dimension
`d` and every family `F` of at least `α C(n, d + 1)` sets of `d + 1` of the points, `α ≥ 0`: some
point lies in the convex hulls of at least `c α ^ s C(n, d + 1)` members of `F`. -/
theorem exists_second_selection (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℕ, 0 < s ∧ s ≤ (2 * d + 1) ^ (d + 1) ∧
      ∀ {E V : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype V],
        finrank ℝ E = d → ∀ (p : V → E) (F : Finset (Finset V)), (∀ S ∈ F, #S = d + 1) →
        ∀ α : ℝ, 0 ≤ α → α * (Fintype.card V).choose (d + 1) ≤ #F →
        ∃ a : E, c * α ^ s * (Fintype.card V).choose (d + 1) ≤
          {S | S ∈ F ∧ a ∈ convexHull ℝ (p '' (S : Set V))}.ncard := by
  obtain ⟨t, h1, h2, ht⟩ := exists_prime_or_succ_prime d
  have hC := selectionConstant_pos h1
  have hs : d + 1 ≤ t ^ (d + 1) := h1.trans (Nat.le_self_pow (Nat.succ_ne_zero d) t)
  refine ⟨1 / (selectionConstant d t * ((d + 1 : ℝ) ^ (d + 1)) ^ (t ^ (d + 1) - d)), by positivity,
    t ^ (d + 1) - d, by omega, (Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 _), ?_⟩
  intro E V _ _ _ _ hd p F hF α hα h
  obtain ⟨a, ha⟩ := exists_div_mul_le_ncard_mem_convexHull hd h1 ht p hF hα h
  refine ⟨a, le_trans (le_of_eq ?_) ha⟩
  rw [div_pow]
  field_simp

end TopComb

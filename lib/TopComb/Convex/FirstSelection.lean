module

public import TopComb.Convex.VeryColorfulCaratheodory
public import PaperLib.Geometry.Convex.Tverberg
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# A point in many simplices

Let `X` be a set of `n` points in a real vector space of dimension `d`. A simplex of `X` is a
`(d + 1)`-element subset of `X`; it covers `x` if `x` lies in its convex hull.

* `exists_mul_choose_le_card_filter_mem_convexHull`: some point is covered by at least
  `n / (d + 1) * C(⌊(n - 1) / (d + 1)⌋, d)` simplices of `X`.
* `exists_choose_sub_le_card_filter_mem_convexHull`: hence some point is covered by at least
  `(d + 1)⁻ᵈ (C(n, d + 1) - (d² / d!) nᵈ)` simplices, a positive fraction of all simplices up to an
  error of order `nᵈ`. This is the theorem of I. Bárány, *A generalization of Carathéodory's
  theorem* (1982), also called the first selection lemma.

Bárány's proof: Tverberg's theorem gives a point `x` in the convex hulls of `r` disjoint parts of
`X`, where `r - 1 = ⌊(n - 1) / (d + 1)⌋`. For `d` of the parts and a point `v` of `X` outside them,
the colorful Carathéodory theorem with a prescribed point gives a simplex with vertex `v` and one
vertex in each of the `d` parts that covers `x`. There are `n * C(r - 1, d)` such choices, and a
simplex arises from at most `d + 1` of them.
-/

noncomputable section

open Module Finset

namespace TopComb

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **A point in many simplices**, exact form: for a set `X` of `n` points in a real vector space of
dimension `d` there is a point `x` for which the number `N` of `(d + 1)`-element subsets of `X` with
`x` in their convex hull satisfies `n * C(⌊(n - 1) / (d + 1)⌋, d) ≤ (d + 1) * N`. -/
theorem exists_mul_choose_le_card_filter_mem_convexHull (X : Finset V) :
    ∃ x : V, X.card * ((X.card - 1) / (finrank ℝ V + 1)).choose (finrank ℝ V) ≤
      (finrank ℝ V + 1) * Nat.card {S : Finset V //
        S ⊆ X ∧ S.card = finrank ℝ V + 1 ∧ x ∈ convexHull ℝ (S : Set V)} := by
  classical
  set d := finrank ℝ V with hd
  rcases Nat.eq_zero_or_pos X.card with hX | hX
  · exact ⟨0, by simp [hX]⟩
  set q := (X.card - 1) / (d + 1) with hq
  have hqX : q * (d + 1) + 1 ≤ X.card := by
    have : q * (d + 1) ≤ X.card - 1 := Nat.div_mul_le_self (X.card - 1) (d + 1)
    omega
  obtain ⟨P, hPd, -, hPu, x, hx⟩ := Convex.tverberg_partition (E := V) (r := q + 1) (I := X)
    (Nat.le_add_left 1 q) (by rw [Fintype.card_coe, Nat.add_sub_cancel]; exact hqX)
    (fun v => (v : V))
  rw [Set.mem_iInter] at hx
  refine ⟨x, ?_⟩
  -- the parts as finsets
  let Q : Fin (q + 1) → Finset X := fun k => Finset.univ.filter fun v => v ∈ P k
  have hQ : ∀ k v, v ∈ Q k ↔ v ∈ P k := fun k v => by simp [Q]
  have hdisj : ∀ {k k'} {v : X}, v ∈ P k → v ∈ P k' → k = k' := by
    intro k k' v h h'
    by_contra hne
    exact Set.disjoint_left.1 (hPd hne) h h'
  have hpart : ∀ v : X, ∃ k, v ∈ P k := fun v => Set.mem_iUnion.1 (hPu ▸ Set.mem_univ v)
  choose π hπ using hpart
  have hπu : ∀ {v : X} {k}, v ∈ P k → π v = k := fun h => hdisj (hπ _) h
  -- pairs of a point `v` and `d` parts not containing it
  let I : Finset (Σ _ : X, Finset (Fin (q + 1))) :=
    Finset.univ.sigma fun v => (Finset.univ.erase (π v)).powersetCard d
  have hI : I.card = X.card * q.choose d := by
    rw [Finset.card_sigma]
    simp only [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Finset.sum_const, smul_eq_mul,
      Fintype.card_coe]
  -- the simplex of such a pair
  have hsimp : ∀ e ∈ I, ∃ T : Finset X, e.1 ∉ T ∧ T.card = d ∧ T.image π = e.2 ∧
      x ∈ convexHull ℝ ((fun v : X => (v : V)) '' (insert e.1 T : Finset X)) := by
    rintro ⟨v, D⟩ he
    obtain ⟨hDsub, hDcard⟩ := Finset.mem_powersetCard.1 (Finset.mem_sigma.1 he).2
    obtain ⟨z, hz, hxz⟩ := exists_mem_convexHull_insert_range (V := V) (ι := D)
      (by rw [Fintype.card_coe, hDcard]) (fun k => (fun v : X => (v : V)) '' P k.1)
      (fun k => hx k.1) (v : V)
    choose y hy hyz using hz
    have hπy : ∀ k, π (y k) = k.1 := fun k => hπu (hy k)
    have hyinj : Function.Injective y := fun k k' h => Subtype.ext (by
      rw [← hπy k, ← hπy k', h])
    refine ⟨Finset.univ.image y, ?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      have h1 := hDsub k.2
      rw [← hπy k, hk] at h1
      exact Finset.notMem_erase _ _ h1
    · rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ, Fintype.card_coe, hDcard]
    · ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, hπy]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨k, h⟩, rfl⟩⟩
    · refine convexHull_mono ?_ hxz
      rintro _ (rfl | ⟨k, rfl⟩)
      · exact ⟨v, by simp, rfl⟩
      · exact ⟨y k, by simp, hyz k⟩
  choose! T hT1 hT2 hT3 hT4 using hsimp
  let N : Finset (Finset X) := Finset.univ.filter fun S =>
    S.card = d + 1 ∧ x ∈ convexHull ℝ ((fun v : X => (v : V)) '' (S : Set X))
  -- every simplex arises from at most `d + 1` pairs
  have hcount : I.card ≤ (d + 1) * N.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun e => insert e.1 (T e))
      (fun e he => ?_) _ fun S hS => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hT4 e he⟩
      rw [Finset.card_insert_of_notMem (hT1 e he), hT2 e he]
    · rw [← (Finset.mem_filter.1 hS).2.1]
      refine Finset.card_le_card_of_injOn (fun e => e.1) (fun e he => ?_) ?_
      · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 he
        exact Finset.mem_insert_self _ _
      · intro e he e' he' hee
        obtain ⟨he, h⟩ := Finset.mem_filter.1 he
        obtain ⟨he', h'⟩ := Finset.mem_filter.1 he'
        have hTT : T e = T e' := by
          rw [← Finset.erase_insert (hT1 e he), ← Finset.erase_insert (hT1 e' he'), h, h',
            show e.1 = e'.1 from hee]
        exact Sigma.ext hee (heq_of_eq (by rw [← hT3 e he, ← hT3 e' he', hTT]))
  rw [hI] at hcount
  refine hcount.trans (Nat.mul_le_mul_left _ ?_)
  have hfin : Finite {S : Finset V //
      S ⊆ X ∧ S.card = d + 1 ∧ x ∈ convexHull ℝ (S : Set V)} :=
    Finite.of_injective (β := X.powerset) (fun S => ⟨S.1, Finset.mem_powerset.2 S.2.1⟩)
      fun S S' h => Subtype.ext (congrArg (fun a : X.powerset => a.1) h)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun S => ⟨S.1.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩)
    fun S S' h => Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  · intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hv
    exact u.2
  · rw [Finset.card_map]
    exact (Finset.mem_filter.1 S.2).2.1
  · rw [Finset.coe_map]
    exact (Finset.mem_filter.1 S.2).2.2

/-- **The first selection lemma** (I. Bárány, *A generalization of Carathéodory's theorem*, 1982):
for a set `X` of `n` points in a real vector space of dimension `d` there is a point `x` that lies
in the convex hulls of at least `(d + 1)⁻ᵈ (C(n, d + 1) - (d² / d!) nᵈ)` of the `(d + 1)`-element
subsets of `X`. -/
theorem exists_choose_sub_le_card_filter_mem_convexHull (X : Finset V) :
    ∃ x : V, ((X.card.choose (finrank ℝ V + 1) : ℝ) -
        (finrank ℝ V : ℝ) ^ 2 / (finrank ℝ V).factorial * (X.card : ℝ) ^ finrank ℝ V) /
          ((finrank ℝ V : ℝ) + 1) ^ finrank ℝ V ≤
      Nat.card {S : Finset V //
        S ⊆ X ∧ S.card = finrank ℝ V + 1 ∧ x ∈ convexHull ℝ (S : Set V)} := by
  classical
  obtain ⟨x, hx⟩ := exists_mul_choose_le_card_filter_mem_convexHull X
  refine ⟨x, ?_⟩
  set N := Nat.card {S : Finset V //
    S ⊆ X ∧ S.card = finrank ℝ V + 1 ∧ x ∈ convexHull ℝ (S : Set V)}
  generalize finrank ℝ V = d at *
  generalize X.card = n at *
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_le_iff₀ (pow_pos hd1 d)]
  have hchoose : (n.choose (d + 1) : ℝ) ≤ (n : ℝ) ^ (d + 1) / ((d + 1) * d.factorial) := by
    have := Nat.choose_le_pow_div (α := ℝ) (d + 1) n
    rwa [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at this
  have hN : (0 : ℝ) ≤ N * ((d : ℝ) + 1) ^ d := by positivity
  rcases le_or_gt (n : ℝ) ((d : ℝ) * (d + 1)) with hn | hn
  · -- the left-hand side is not positive
    refine le_trans ?_ hN
    rw [sub_nonpos]
    refine hchoose.trans ?_
    rw [pow_succ, mul_comm ((n : ℝ) ^ d), mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hfac]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : (n : ℝ) = 0 := le_antisymm (by simpa using hn) (Nat.cast_nonneg n)
      simp [this]
    · have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h2 : (n : ℝ) ≤ (d : ℝ) ^ 2 * (d + 1) := hn.trans (by nlinarith)
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ d * d.factorial := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  · set q := (n - 1) / (d + 1) with hq
    have hnpos : 0 < n := by
      have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
      exact_mod_cast this
    have hqn : (n : ℝ) ≤ (d + 1) * (q + 1) := by
      have h := Nat.lt_div_mul_add (a := n - 1) (b := d + 1) (by omega)
      have h' : n ≤ (d + 1) * (q + 1) := by
        rw [← hq] at h
        nlinarith [Nat.sub_add_cancel hnpos]
      exact_mod_cast h'
    have hdq : d ≤ q + 1 := by
      have : (d : ℝ) * (d + 1) < (d + 1) * (q + 1) := hn.trans_le hqn
      have : (d : ℝ) < q + 1 := by nlinarith
      exact_mod_cast this.le
    -- a lower bound for the binomial coefficient
    have hq1 : ((n : ℝ) - d * (d + 1)) ^ d ≤ (d + 1) ^ d * (d.factorial * q.choose d) := by
      have h1 : ((q + 1 - d : ℕ) : ℝ) ^ d ≤ d.factorial * q.choose d := by
        have := Nat.pow_sub_le_descFactorial q d
        rw [Nat.descFactorial_eq_factorial_mul_choose] at this
        exact_mod_cast this
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ d
      rw [Nat.cast_sub hdq]
      push_cast
      nlinarith
    have hx' : (n : ℝ) * q.choose d ≤ (d + 1) * N := by exact_mod_cast hx
    have h4 : (n : ℝ) * ((n : ℝ) - d * (d + 1)) ^ d ≤
        N * (d + 1) ^ d * ((d + 1) * d.factorial) := by
      calc (n : ℝ) * ((n : ℝ) - d * (d + 1)) ^ d
          ≤ n * ((d + 1) ^ d * (d.factorial * q.choose d)) :=
            mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg n)
        _ = (d + 1) ^ d * d.factorial * (n * q.choose d) := by ring
        _ ≤ (d + 1) ^ d * d.factorial * ((d + 1) * N) :=
            mul_le_mul_of_nonneg_left hx' (by positivity)
        _ = _ := by ring
    -- Bernoulli's inequality
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have h5 : (n : ℝ) ^ (d + 1) - d ^ 2 * (d + 1) * n ^ d ≤
        n * ((n : ℝ) - d * (d + 1)) ^ d := by
      have hb := one_add_mul_le_pow (a := -((d : ℝ) * (d + 1) / n)) (by
        have : (d : ℝ) * (d + 1) / n ≤ 1 := (div_le_one hnR).2 hn.le
        linarith) d
      have h6 : ((n : ℝ) - d * (d + 1)) ^ d = n ^ d * (1 + -((d : ℝ) * (d + 1) / n)) ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring
      rw [h6]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hnR.le)
      field_simp
      ring
    have h7 := h5.trans h4
    refine (sub_le_sub_right hchoose _).trans ?_
    rw [← sub_nonneg]
    have e : (N : ℝ) * (d + 1) ^ d - ((n : ℝ) ^ (d + 1) / ((d + 1) * d.factorial) -
        d ^ 2 / d.factorial * n ^ d) =
        (N * (d + 1) ^ d * ((d + 1) * d.factorial) -
          ((n : ℝ) ^ (d + 1) - d ^ 2 * (d + 1) * n ^ d)) / ((d + 1) * d.factorial) := by
      field_simp
    rw [e]
    exact div_nonneg (sub_nonneg.2 h7) (by positivity)

end TopComb

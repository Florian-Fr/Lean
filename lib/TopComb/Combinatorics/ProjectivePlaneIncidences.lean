module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.NumberTheory.Bertrand
public import TopComb.Combinatorics.KovariSosTuran

/-!
# Incidences in finite projective planes and graphs without `K_{2,2}`

A projective plane of order `q` has `n = q² + q + 1` points, `n` lines and `(q + 1) n` incidences,
and two points have only one common line. So the bound of T. Kővári, V. T. Sós and P. Turán for
graphs without `K_{2,2}` is of the right order.

* `TopComb.rectangleFree_projectivePlane`: the incidence relation contains no `K_{2,2}`.
* `TopComb.card_incidences_projectivePlane`: the number `(q + 1) n` of incidences;
  `TopComb.rpow_le_card_incidences_projectivePlane`: it is between `n^(3/2)` and `n^(3/2) + n`.
* `TopComb.exists_projectivePlane_order_eq`: there is a projective plane of every order that is a
  prime power.
* `TopComb.RectangleFree.card_le_zarankiewicz`: relations without rectangles as bipartite graphs.
* `TopComb.rpow_le_mul_zarankiewicz_two_two`: there are bipartite graphs without `K_{2,2}` with `n`
  vertices in each class and at least `n^(3/2) / 125` edges.
* `TopComb.rpow_le_mul_extremalNumber_two_two`: there are graphs without `K_{2,2}` with `n ≥ 2`
  vertices and at least `n^(3/2) / 750` edges.

The last two results take a projective plane whose order is a prime number between `t` and `2 t`
for a suitable `t`. The constants are not the best ones.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.5, pp. 65–66.
-/

@[expose] public section

open Finset Configuration

namespace TopComb

/-! ### Projective planes -/

section ProjectivePlane

variable (𝓟 𝓛 : Type*) [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛]

/-- The incidence relation of a projective plane contains no `K_{2,2}`. -/
theorem rectangleFree_projectivePlane (A : Finset 𝓟) (B : Finset 𝓛) :
    RectangleFree (fun (p : 𝓟) (l : 𝓛) => p ∈ l) A B 2 2 :=
  RectangleFree.of_forall_eq_or_eq fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
    Nondegenerate.eq_or_eq h1 h3 h2 h4

variable [Fintype 𝓟] [Fintype 𝓛]

open scoped Classical in
/-- **The number of incidences** of a projective plane of order `q` with `n` points is
`(q + 1) n`. -/
theorem card_incidences_projectivePlane :
    #{x : 𝓟 × 𝓛 | x.1 ∈ x.2} = (ProjectivePlane.order 𝓟 𝓛 + 1) * Fintype.card 𝓟 := by
  rw [← univ_product_univ,
    RectangleFree.card_filter_product_eq_sum fun (p : 𝓟) (l : 𝓛) => p ∈ l,
    ProjectivePlane.card_points_eq_card_lines 𝓟 𝓛, mul_comm, ← smul_eq_mul, ← card_univ,
    ← sum_const]
  refine sum_congr rfl fun l _ => ?_
  rw [← ProjectivePlane.pointCount_eq 𝓟 l, pointCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

open scoped Classical in
/-- The number of incidences of a projective plane with `n` points is between `n^(3/2)` and
`n^(3/2) + n`. -/
theorem rpow_le_card_incidences_projectivePlane :
    (Fintype.card 𝓟 : ℝ) ^ (3 / 2 : ℝ) ≤ #{x : 𝓟 × 𝓛 | x.1 ∈ x.2} ∧
      (#{x : 𝓟 × 𝓛 | x.1 ∈ x.2} : ℝ) ≤ (Fintype.card 𝓟 : ℝ) ^ (3 / 2 : ℝ) + Fintype.card 𝓟 := by
  rw [card_incidences_projectivePlane]
  have h := ProjectivePlane.card_points 𝓟 𝓛
  set q := ProjectivePlane.order 𝓟 𝓛
  set n := Fintype.card 𝓟
  have hn : (n : ℝ) = q ^ 2 + q + 1 := by exact_mod_cast h
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : (n : ℝ) ^ (3 / 2 : ℝ) = √n * n := by
    have : (n : ℝ) ≠ 0 := by rw [hn]; positivity
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one this, ← Real.sqrt_eq_rpow]
  have h1 : √n ≤ q + 1 := by
    rw [Real.sqrt_le_left (by positivity), hn]
    nlinarith
  have h2 : (q : ℝ) ≤ √n := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hn]
    linarith
  rw [e]
  push_cast
  constructor <;> nlinarith

end ProjectivePlane

/-- **Projective planes over finite fields**: for every prime power `q` there is a projective plane
of order `q`. -/
theorem exists_projectivePlane_order_eq {q : ℕ} (hq : IsPrimePow q) :
    ∃ (𝓟 𝓛 : Type) (_ : Membership 𝓟 𝓛) (_ : ProjectivePlane 𝓟 𝓛) (_ : Fintype 𝓟) (_ : Fintype 𝓛),
      ProjectivePlane.order 𝓟 𝓛 = q ∧ Fintype.card 𝓟 = q ^ 2 + q + 1 ∧
      Fintype.card 𝓛 = q ^ 2 + q + 1 := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let K := GaloisField p k
  have hK : Nat.card K = p ^ k := GaloisField.card p k hk.ne'
  have : Fintype K := Fintype.ofFinite K
  let 𝓟 := Projectivization K (Fin 3 → K)
  have : Finite 𝓟 := inferInstanceAs (Finite (Projectivization K (Fin 3 → K)))
  let i : Fintype 𝓟 := Fintype.ofFinite 𝓟
  let m : Membership 𝓟 𝓟 := Configuration.ofField.instMembershipProjectivizationForallFinOfNatNat
  let j : ProjectivePlane 𝓟 𝓟 := inferInstance
  have h1 : Fintype.card 𝓟 = (p ^ k) ^ 2 + p ^ k + 1 := by
    rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank K (Fin 3 → K) (n := 3)
      (by simp), hK]
    simp [Finset.sum_range_succ]
    ring
  have h2 := ProjectivePlane.card_points 𝓟 𝓟
  refine ⟨𝓟, 𝓟, m, j, i, i, ?_, h1, h1⟩
  rw [h1] at h2
  rcases lt_trichotomy (ProjectivePlane.order 𝓟 𝓟) (p ^ k) with h | h | h
  · nlinarith
  · exact h
  · nlinarith

/-! ### Graphs without `K_{2,2}` -/

open SimpleGraph

section Bipartite

variable {V W : Type*}

/-- The bipartite graph with the classes `V` and `W` given by a relation. -/
private def graphOf (R : V → W → Prop) : SimpleGraph (V ⊕ W) :=
  fromRel fun x y => ∃ v w, x = .inl v ∧ y = .inr w ∧ R v w

private theorem graphOf_adj {R : V → W → Prop} {v : V} {w : W} :
    (graphOf R).Adj (.inl v) (.inr w) ↔ R v w := by
  simp [graphOf, fromRel_adj]

private theorem graphOf_le (R : V → W → Prop) : graphOf R ≤ completeBipartiteGraph V W := by
  intro x y h
  rw [graphOf, fromRel_adj] at h
  rcases h with ⟨-, ⟨v, w, rfl, rfl, -⟩ | ⟨v, w, rfl, rfl, -⟩⟩ <;> simp

private theorem exists_eq_map_inl {S T : Finset (V ⊕ W)} {R : V → W → Prop}
    (h : (graphOf R).IsCompleteBetween S T) {v : V} (hv : .inl v ∈ S) (hT : T.Nonempty) :
    (∃ S' : Finset V, S = S'.map .inl) ∧ ∃ T' : Finset W, T = T'.map .inr := by
  have hT' (y) (hy : y ∈ T) : ∃ w, y = .inr w := by
    have := graphOf_le R (h (mem_coe.2 hv) (mem_coe.2 hy))
    rcases y with y | y
    · simp at this
    · exact ⟨y, rfl⟩
  obtain ⟨y, hy⟩ := hT
  obtain ⟨w, rfl⟩ := hT' y hy
  have hS' (x) (hx : x ∈ S) : ∃ v, x = .inl v := by
    have := graphOf_le R (h (mem_coe.2 hx) (mem_coe.2 hy))
    rcases x with x | x
    · exact ⟨x, rfl⟩
    · simp at this
  refine ⟨⟨S.toLeft, ?_⟩, ⟨T.toRight, ?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := hS' x hx
      exact mem_map_of_mem _ (mem_toLeft.2 hx)
    · intro hx
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      exact mem_toLeft.1 hv
  · ext x
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := hT' x hx
      exact mem_map_of_mem _ (mem_toRight.2 hx)
    · intro hx
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      exact mem_toRight.1 hv

variable [Fintype V] [Fintype W]

private theorem free_graphOf {R : V → W → Prop} {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h : RectangleFree R univ univ r s) (h' : RectangleFree R univ univ s r) :
    (completeBipartiteGraph (Fin r) (Fin s)).Free (graphOf R) := by
  intro hcon
  obtain ⟨S, T, hS, hT, hST⟩ := completeBipartiteGraph_isContained_iff.1 hcon
  rw [Fintype.card_fin] at hS hT
  have hS0 : S.Nonempty := card_pos.1 (hS ▸ hr)
  have hT0 : T.Nonempty := card_pos.1 (hT ▸ hs)
  obtain ⟨x, hx⟩ := hS0
  obtain ⟨y, hy⟩ := hT0
  rcases x with v | w
  · obtain ⟨⟨S', rfl⟩, ⟨T', rfl⟩⟩ := exists_eq_map_inl hST hx ⟨y, hy⟩
    rw [card_map] at hS hT
    exact h S' (subset_univ _) T' (subset_univ _) hS hT fun v hv w hw => graphOf_adj.1
      (hST (mem_coe.2 (mem_map_of_mem _ hv)) (mem_coe.2 (mem_map_of_mem _ hw)))
  · have hTS : (graphOf R).IsCompleteBetween T S := fun a ha b hb => (hST hb ha).symm
    rcases y with v | w'
    · obtain ⟨⟨T', rfl⟩, ⟨S', rfl⟩⟩ := exists_eq_map_inl hTS hy ⟨_, hx⟩
      rw [card_map] at hS hT
      exact h' T' (subset_univ _) S' (subset_univ _) hT hS fun v hv w hw => graphOf_adj.1
        (hTS (mem_coe.2 (mem_map_of_mem _ hv)) (mem_coe.2 (mem_map_of_mem _ hw)))
    · simpa using graphOf_le R (hST (mem_coe.2 hx) (mem_coe.2 hy))

end Bipartite

/-- **Relations without rectangles as bipartite graphs**: a relation between a set of at most `m`
elements and a set of at most `n` elements that contains neither a complete `r × s` rectangle nor a
complete `s × r` rectangle has at most `zarankiewicz m n r s` related pairs. -/
theorem RectangleFree.card_le_zarankiewicz {α β : Type*} {R : α → β → Prop}
    [∀ a b, Decidable (R a b)] {A : Finset α} {B : Finset β} {m n r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) (h : RectangleFree R A B r s) (h' : RectangleFree R A B s r) (hA : #A ≤ m)
    (hB : #B ≤ n) : #{q ∈ A ×ˢ B | R q.1 q.2} ≤ zarankiewicz m n r s := by
  classical
  let f : A → Fin m := fun a => Fin.castLE hA (A.equivFin a)
  let g : B → Fin n := fun b => Fin.castLE hB (B.equivFin b)
  have hf : f.Injective := (Fin.castLE_injective hA).comp A.equivFin.injective
  have hg : g.Injective := (Fin.castLE_injective hB).comp B.equivFin.injective
  let R' : Fin m → Fin n → Prop := fun i j => ∃ a b, f a = i ∧ g b = j ∧ R a b
  have key {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (h : RectangleFree R A B r s) :
      RectangleFree R' univ univ r s := by
    intro S _ T _ hS hT hST
    obtain ⟨i₀, hi₀⟩ : S.Nonempty := card_pos.1 (hS ▸ hr)
    obtain ⟨j₀, hj₀⟩ : T.Nonempty := card_pos.1 (hT ▸ hs)
    have hS' : S ⊆ univ.image f := fun i hi => by
      obtain ⟨a, b, rfl, -, -⟩ := hST i hi j₀ hj₀
      exact mem_image_of_mem f (mem_univ a)
    have hT' : T ⊆ univ.image g := fun j hj => by
      obtain ⟨a, b, -, rfl, -⟩ := hST i₀ hi₀ j hj
      exact mem_image_of_mem g (mem_univ b)
    obtain ⟨S₁, -, rfl⟩ := subset_image_iff.1 hS'
    obtain ⟨T₁, -, rfl⟩ := subset_image_iff.1 hT'
    rw [card_image_of_injective _ hf] at hS
    rw [card_image_of_injective _ hg] at hT
    refine h (S₁.map (.subtype _)) (fun x hx => ?_) (T₁.map (.subtype _)) (fun x hx => ?_)
      (by rwa [card_map]) (by rwa [card_map]) fun a ha b hb => ?_
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      exact a.2
    · obtain ⟨b, -, rfl⟩ := mem_map.1 hx
      exact b.2
    · obtain ⟨a, ha₁, rfl⟩ := mem_map.1 ha
      obtain ⟨b, hb₁, rfl⟩ := mem_map.1 hb
      obtain ⟨a', b', ha', hb', hab⟩ :=
        hST (f a) (mem_image_of_mem f ha₁) (g b) (mem_image_of_mem g hb₁)
      rw [hf ha', hg hb'] at hab
      exact hab
  have h1 : #(graphOf R').edgeFinset ≤ zarankiewicz m n r s :=
    (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n) (Fintype.card_fin r)
      (Fintype.card_fin s) _).1 le_rfl (graphOf_le R')
      (free_graphOf hr hs (key hr hs h) (key hs hr h'))
  refine le_trans ?_ h1
  rw [card_edgeFinset_eq_card_filter (graphOf_le R')]
  refine card_le_card_of_forall_subsingleton
    (fun (q : α × β) (q' : Fin m × Fin n) => ∃ (h1 : q.1 ∈ A) (h2 : q.2 ∈ B),
      f ⟨q.1, h1⟩ = q'.1 ∧ g ⟨q.2, h2⟩ = q'.2) (fun q hq => ?_) fun q' _ q₁ hq₁ q₂ hq₂ => ?_
  · obtain ⟨hq, hR⟩ := mem_filter.1 hq
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    exact ⟨(f ⟨q.1, h1⟩, g ⟨q.2, h2⟩), mem_filter.2 ⟨by simp,
      graphOf_adj.2 ⟨⟨q.1, h1⟩, ⟨q.2, h2⟩, rfl, rfl, hR⟩⟩, h1, h2, rfl, rfl⟩
  · obtain ⟨-, a1, b1, c1, d1⟩ := hq₁
    obtain ⟨-, a2, b2, c2, d2⟩ := hq₂
    exact Prod.ext (congrArg Subtype.val (hf (c1.trans c2.symm)))
      (congrArg Subtype.val (hg (d1.trans d2.symm)))

/-- **Bipartite graphs without `K_{2,2}` from projective planes**: if both classes have at least
`k` vertices, then there can be `k^(3/2) / 125` edges. -/
theorem rpow_le_mul_zarankiewicz_two_two {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    (k : ℝ) ^ (3 / 2 : ℝ) ≤ 125 * zarankiewicz m n 2 2 := by
  classical
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  suffices h : ∃ t : ℕ, k ≤ 25 * t ^ 2 ∧ t ^ 3 ≤ zarankiewicz m n 2 2 by
    obtain ⟨t, h1, h2⟩ := h
    have h1' : √k ≤ 5 * t := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (k : ℝ) ≤ 25 * t ^ 2 := by exact_mod_cast h1
      linarith
    have h2' : (t : ℝ) ^ 3 ≤ zarankiewicz m n 2 2 := by exact_mod_cast h2
    calc (k : ℝ) ^ (3 / 2 : ℝ) = √k ^ 3 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
          norm_num
      _ ≤ (5 * t) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1' 3
      _ = 125 * (t : ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2' (by norm_num)
  rcases lt_or_ge k 7 with h7 | h7
  · refine ⟨1, by omega, ?_⟩
    have h1 : RectangleFree (fun _ _ : Unit => True) {()} {()} 2 2 := by
      intro S _ T _ hS
      have := card_le_univ S
      simp [hS] at this
    simpa using h1.card_le_zarankiewicz one_le_two one_le_two h1 (hk.trans_le hm)
      (hk.trans_le hn)
  · have hex : ∃ t, k < 4 * (t + 1) ^ 2 + 2 * (t + 1) + 1 := ⟨k, by nlinarith⟩
    set t := Nat.find hex with ht
    have h1 := Nat.find_spec hex
    rw [← ht] at h1
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0] at h1
      omega
    have h2 : 4 * t ^ 2 + 2 * t + 1 ≤ k := by
      have := Nat.find_min hex (m := t - 1) (by omega)
      rwa [not_lt, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ht0)] at this
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 ht0
    refine ⟨t, by nlinarith, ?_⟩
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul t ht0
    obtain ⟨𝓟, 𝓛, _, _, _, _, ho, hP, hL⟩ :=
      exists_projectivePlane_order_eq hp.prime.isPrimePow
    have h3 : p ^ 2 + p + 1 ≤ k := by nlinarith
    have h4 := (rectangleFree_projectivePlane 𝓟 𝓛 univ univ).card_le_zarankiewicz one_le_two
      one_le_two (rectangleFree_projectivePlane 𝓟 𝓛 univ univ)
      (hP.trans_le (h3.trans hm)) (hL.trans_le (h3.trans hn))
    rw [univ_product_univ, card_incidences_projectivePlane, ho, hP] at h4
    refine le_trans ?_ h4
    calc t ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp1.le 3
      _ ≤ (p + 1) * (p ^ 2 + p + 1) := by ring_nf; omega

/-- **Graphs without `K_{2,2}` from projective planes**: there are graphs with `n ≥ 2` vertices and
at least `n^(3/2) / 750` edges that do not contain `K_{2,2}`. -/
theorem rpow_le_mul_extremalNumber_two_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (3 / 2 : ℝ) ≤
      750 * extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  have h1 := rpow_le_mul_zarankiewicz_two_two (le_refl (n / 2)) (by omega : n / 2 ≤ n - n / 2)
  have h2 : zarankiewicz (n / 2) (n - n / 2) 2 2 ≤
      extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) := by
    have := zarankiewicz_le_extremalNumber (m := n / 2) (n := n - n / 2) (Fintype.card_fin 2)
      (Fintype.card_fin 2)
    rwa [Nat.add_sub_cancel' (Nat.div_le_self n 2)] at this
  have h2' : (zarankiewicz (n / 2) (n - n / 2) 2 2 : ℝ) ≤
      extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) := by exact_mod_cast h2
  have h3 : (n : ℝ) ≤ 3 * (n / 2 : ℕ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  have h4 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
    have h : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (h.trans_le (by norm_num))
  calc (n : ℝ) ^ (3 / 2 : ℝ) ≤ (3 * (n / 2 : ℕ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) h3 (by norm_num)
    _ = 3 ^ (3 / 2 : ℝ) * ((n / 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 6 * (125 * zarankiewicz (n / 2) (n - n / 2) 2 2) :=
        mul_le_mul h4 h1 (by positivity) (by norm_num)
    _ ≤ _ := by linarith

end TopComb

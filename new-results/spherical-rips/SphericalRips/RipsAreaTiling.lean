import SphericalRips.RipsAreaRhombus
import SphericalRips.RipsKatzCount

/-!
# The polar triangles tile the sphere: discrete Gauss–Bonnet (area clause of `HasKatzAreaTiling`)

Manuscript, §`sec:s2stat`, "An area bound": "Triangulate each `F_i` from `-a x_i` and project
radially to the sphere. The `4q - 4` spherical triangles obtained tile `S²`", so their areas
`E_a(Δ)` (`triArea a Δ`) sum to `4π`. This is the third clause of the named proposition
`HasPolarTiling` (module `RipsSpecPolar`), i.e. the area clause of `HasKatzAreaTiling`
(module `RipsSepMW4`). We prove it from Katz's tiling lemma `KatzTiling` (module
`RipsKatzCount`) with no surface measure, by **discrete Gauss–Bonnet**:

* each area is an angle excess: `E_a(Δ) = Δ + 2β - π` with `2β = gapOf a (rhombInner a t)`,
  `t = a² + (1 - a²) cos Δ` the inner product of the base vertices (`triArea_eq_excess`);
* the apex angles at `-x` sum to `2π` at every `x` (`PolarRep.gap_sum`), and there are
  `4q - 4` triangles (Katz's count, `IsStressedSet.sum_card_tightNbrs_eq`);
* the doubled base angles sum to `2π q` as well: the rhombus `-x, y, -x', y'` formed by the
  triangles of the two facets through an edge `[y, y']` has angle `2β = gapOf a ⟪x, x'⟫` at
  `y` (`rhomb_inner`), and the involution `(x, y, y') ↦ (y, x, x')` on the set `rhombTriples`
  of ordered rhombus triples (`sum_rhombTriples_swap`) exchanges these angles with the apex
  angles of the triangles at `-y`. The triples are exactly the ordered consecutive pairs of all
  polar representations (`sum_rhombTriples`, via `PolarRep.mem_cons_iff`).

Hence `∑ E_a = 2π q + 2π q - π (4q - 4) = 4π`.

Main results (all given `KatzTiling`, which is proved as `katzTiling`; see `RipsKatzProofUncond`):
* `IsStressedSet.sum_triArea`: the area identity, for every positively stressed set on `S²`
  at `a < 1/2` and every choice of polar representations;
* `hasKatzAreaTiling_of_katzTiling : KatzTiling → HasKatzAreaTiling`;
* `hasPolarTiling_of_katzTiling : KatzTiling → HasPolarTiling`;
* `hasPolarPartition_of_katzTiling : KatzTiling → HasPolarPartition`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

/-- `(x, y, y')` is an ordered **rhombus triple**: `y ≠ y'` are tight neighbours of `x` with a
second common tight neighbour `x' ∈ S \ {x}`. -/
def IsRhombTriple (S : Finset (Eu 3)) (a : ℝ) (w : Eu 3 × Eu 3 × Eu 3) : Prop :=
  w.2.1 ∈ tightNbrs S a w.1 ∧ w.2.2 ∈ tightNbrs S a w.1 ∧ w.2.1 ≠ w.2.2 ∧
    ∃ p' ∈ S, p' ≠ w.1 ∧ ⟪w.2.1, p'⟫ = -a ∧ ⟪w.2.2, p'⟫ = -a

open Classical in
/-- The finite set of rhombus triples of `S`. -/
def rhombTriples (S : Finset (Eu 3)) (a : ℝ) : Finset (Eu 3 × Eu 3 × Eu 3) :=
  (S ×ˢ (S ×ˢ S)).filter (IsRhombTriple S a)

theorem mem_rhombTriples {p y y' : Eu 3} :
    (p, y, y') ∈ rhombTriples S a ↔ p ∈ S ∧ y ∈ S ∧ y' ∈ S ∧ IsRhombTriple S a (p, y, y') := by
  simp only [rhombTriples, mem_filter, mem_product, and_assoc]

/-- **The rhombus triples are the ordered consecutive pairs of the polar representations**, so
a sum over them is a sum over all gaps, each counted twice (`PolarRep.sum_cons`). -/
theorem sum_rhombTriples (hS : IsStressedSet S a) (ha0 : 0 < a) (ha1 : a < 1)
    (hpol : polarBody S a ⊆ convexHull ℝ (S : Set (Eu 3))) (R : (x : S) → PolarRep S a x)
    (hk : ∀ x, 3 ≤ (R x).k) (f : Eu 3 × Eu 3 → ℝ) :
    ∑ w ∈ rhombTriples S a, f w.2 = ∑ x : S, ∑ q ∈ (R x).cons, f q := by
  classical
  rw [rhombTriples, sum_filter, sum_product, ← sum_coe_sort S]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  congr 1
  ext ⟨y, y'⟩
  rw [mem_filter, mem_product, (R x).mem_cons_iff hS ha0 ha1 x.2 hpol (hk x)]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨⟨(mem_tightNbrs.mp h.1).1, (mem_tightNbrs.mp h.2.1).1⟩, h⟩

/-- **The rhombus involution** `(x, y, y') ↦ (y, x, x')`, `x'` the second common tight
neighbour of `y, y'`, exchanges the doubled base angle `gapOf a (rhombInner a ⟪y, y'⟫)` at `y`
of the triangle `(-x, y, y')` with the apex angle `gapOf a ⟪x, x'⟫` at `-y`. -/
theorem sum_rhombTriples_swap (hS : IsStressedSet S a) (ha0 : 0 < a) (F : ℝ → ℝ) :
    ∑ w ∈ rhombTriples S a, F (rhombInner a ⟪w.2.1, w.2.2⟫) =
      ∑ w ∈ rhombTriples S a, F ⟪w.2.1, w.2.2⟫ := by
  classical
  have hunit := hS.2.1
  have self_ne : ∀ {y z : Eu 3}, y ∈ S → ⟪y, z⟫ = -a → z ≠ y := by
    intro y z hy h e
    rw [e, real_inner_self_eq_norm_sq, hunit y hy] at h
    linarith
  set oth : Eu 3 × Eu 3 × Eu 3 → Eu 3 := fun w =>
    if h : ∃ p' ∈ S, p' ≠ w.1 ∧ ⟪w.2.1, p'⟫ = -a ∧ ⟪w.2.2, p'⟫ = -a then h.choose else w.1
  have hoth : ∀ w, (∃ p' ∈ S, p' ≠ w.1 ∧ ⟪w.2.1, p'⟫ = -a ∧ ⟪w.2.2, p'⟫ = -a) →
      oth w ∈ S ∧ oth w ≠ w.1 ∧ ⟪w.2.1, oth w⟫ = -a ∧ ⟪w.2.2, oth w⟫ = -a := by
    intro w h
    simp only [oth, h, ↓reduceDIte]
    exact h.choose_spec
  set ψ : Eu 3 × Eu 3 × Eu 3 → Eu 3 × Eu 3 × Eu 3 := fun w => (w.2.1, w.1, oth w)
  have hψ : ∀ w ∈ rhombTriples S a, ψ w ∈ rhombTriples S a := by
    rintro ⟨p, y, y'⟩ hw
    obtain ⟨hp, hy, hy', hy1, hy'1, hyy, hex⟩ := mem_rhombTriples.mp hw
    obtain ⟨ho, hop, hyo, hy'o⟩ := hoth _ hex
    simp only at ho hop hyo hy'o
    obtain ⟨-, hyp, hpy⟩ := mem_tightNbrs.mp hy1
    obtain ⟨-, hy'p, hpy'⟩ := mem_tightNbrs.mp hy'1
    refine mem_rhombTriples.mpr ⟨hy, hp, ho, ?_, ?_, Ne.symm hop, y', hy', Ne.symm hyy, ?_, ?_⟩
    · exact mem_tightNbrs.mpr ⟨hp, Ne.symm hyp, by rw [real_inner_comm]; exact hpy⟩
    · exact mem_tightNbrs.mpr ⟨ho, self_ne hy hyo, hyo⟩
    · exact hpy'
    · rw [real_inner_comm]; exact hy'o
  have hψψ : ∀ w ∈ rhombTriples S a, ψ (ψ w) = w := by
    rintro ⟨p, y, y'⟩ hw
    obtain ⟨hp, hy, hy', hy1, hy'1, hyy, hex⟩ := mem_rhombTriples.mp hw
    obtain ⟨ho, hop, hyo, hy'o⟩ := hoth _ hex
    simp only at ho hop hyo hy'o
    have hw' := hψ _ hw
    obtain ⟨-, -, -, -, -, -, hex'⟩ := mem_rhombTriples.mp hw'
    obtain ⟨hz, hzy, hpz, hoz⟩ := hoth _ hex'
    simp only [ψ] at hz hzy hpz hoz ⊢
    set z := oth (y, p, oth (p, y, y'))
    set o := oth (p, y, y')
    -- `y, y', z` are common tight neighbours of `p ≠ o`, so `z = y'`
    have hcard := card_inter_tightNbrs_le_two hunit ha0.ne' (Ne.symm hop)
    have mem : ∀ u ∈ S, ⟪p, u⟫ = -a → ⟪o, u⟫ = -a →
        u ∈ tightNbrs S a p ∩ tightNbrs S a o := by
      intro u hu h1 h2
      exact mem_inter.mpr ⟨mem_tightNbrs.mpr ⟨hu, self_ne hp h1, h1⟩,
        mem_tightNbrs.mpr ⟨hu, self_ne ho h2, h2⟩⟩
    have hpy := (mem_tightNbrs.mp hy1).2.2
    have hpy' := (mem_tightNbrs.mp hy'1).2.2
    have hzy' : z = y' := by
      by_contra hne
      have : 2 < (tightNbrs S a p ∩ tightNbrs S a o).card := by
        rw [two_lt_card_iff]
        exact ⟨y, y', z, mem y hy hpy (by rw [real_inner_comm]; exact hyo),
          mem y' hy' hpy' (by rw [real_inner_comm]; exact hy'o), mem z hz hpz hoz,
          hyy, Ne.symm hzy, Ne.symm hne⟩
      omega
    rw [hzy']
  refine sum_nbij' ψ ψ hψ hψ hψψ hψψ fun w hw => ?_
  obtain ⟨p, y, y'⟩ := w
  obtain ⟨hp, hy, hy', hy1, hy'1, hyy, hex⟩ := mem_rhombTriples.mp hw
  obtain ⟨ho, hop, hyo, hy'o⟩ := hoth _ hex
  simp only [ψ] at ho hop hyo hy'o ⊢
  congr 1
  exact (rhomb_inner (hunit p hp) (hunit _ ho) (hunit y hy) (hunit y' hy') ha0.ne' hyy
    (Ne.symm hop) (by rw [real_inner_comm]; exact (mem_tightNbrs.mp hy1).2.2)
    (by rw [real_inner_comm]; exact (mem_tightNbrs.mp hy'1).2.2) hyo hy'o).symm

/-- **Discrete Gauss–Bonnet for the polar tiling**: given Katz's tiling lemma, for every
positively stressed set `S` on `S²` at pair bound `-a` with `a < 1/2` and every choice of polar
representations, the areas of all polar triangles sum to `4π`. -/
theorem IsStressedSet.sum_triArea (hK : KatzTiling) (hS : IsStressedSet S a) (ha : a < 1 / 2)
    (R : (x : S) → PolarRep S a x) : ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π := by
  classical
  have ha0 := hS.alpha_pos
  have ha1 : a < 1 := by linarith
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hpol : polarBody S a ⊆ convexHull ℝ (S : Set (Eu 3)) :=
    (polarBody_eq_convexHull hK hS ha).subset
  have hk : ∀ x : S, 3 ≤ (R x).k := fun x => by
    rw [(R x).k_eq ha2]; exact hS.three_le_card_tightNbrs ha x.2
  have hk0 : ∀ x : S, 0 < (R x).k := fun x => by have := hk x; omega
  have hg0 : ∀ x i, 0 ≤ (R x).gap i := fun x i => ((R x).gap_pos i).le
  have hgπ : ∀ x i, (R x).gap i ≤ π := fun x i => (R x).gap_le_pi hS x.2 ha0 ha1 i
  have hin : ∀ x (i : Fin (R x).k), ⟪(R x).pt i, (R x).pt ((i : ℕ) + 1)⟫ =
      a ^ 2 + (1 - a ^ 2) * cos ((R x).gap i) := fun x i => (R x).inner_pt_succ ha2.le i
  have hin' : ∀ x (i : Fin (R x).k), ⟪(R x).pt ((i : ℕ) + 1), (R x).pt i⟫ =
      a ^ 2 + (1 - a ^ 2) * cos ((R x).gap i) := fun x i => by
    rw [real_inner_comm]; exact hin x i
  -- the apex angles
  have hA : ∀ x : S, ∑ q ∈ (R x).cons, gapOf a ⟪q.1, q.2⟫ = 4 * π := by
    intro x
    rw [(R x).sum_cons ha2 (hk x)]
    simp only [hin, hin', gapOf_inner ha2 (hg0 _ _) (hgπ _ _)]
    rw [sum_add_distrib, (R x).gap_sum (hk0 x)]
    ring
  -- the doubled base angles
  have hB : ∀ x : S, ∑ q ∈ (R x).cons, gapOf a (rhombInner a ⟪q.1, q.2⟫) =
      2 * ∑ i, triArea a ((R x).gap i) - 4 * π + 2 * π * (R x).k := by
    intro x
    rw [(R x).sum_cons ha2 (hk x)]
    simp only [hin, hin']
    have e : ∀ i, gapOf a (rhombInner a (a ^ 2 + (1 - a ^ 2) * cos ((R x).gap i))) =
        triArea a ((R x).gap i) - (R x).gap i + π := fun i => by
      rw [triArea_eq_excess ha0 ha1 (hg0 x i) (hgπ x i)]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, (R x).gap_sum (hk0 x), sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e1 := sum_rhombTriples hS ha0 ha1 hpol R hk (fun q => gapOf a ⟪q.1, q.2⟫)
  have e2 := sum_rhombTriples hS ha0 ha1 hpol R hk (fun q => gapOf a (rhombInner a ⟪q.1, q.2⟫))
  have e3 := sum_rhombTriples_swap hS ha0 (gapOf a)
  rw [e2, e1, sum_congr rfl fun x _ => hB x, sum_congr rfl fun x _ => hA x] at e3
  -- Katz's count
  have hkS : ∑ x : S, ((R x).k : ℝ) = 4 * S.card - 4 := by
    have h := hS.sum_card_tightNbrs_eq hK ha
    have h4 : 4 ≤ 4 * S.card := by
      obtain ⟨y, hy⟩ := hS.1
      have := card_pos.2 ⟨y, hy⟩
      omega
    have : ∑ x : S, (R x).k = 4 * S.card - 4 := by
      rw [← h, ← sum_coe_sort S]
      exact sum_congr rfl fun x _ => (R x).k_eq ha2
    rw [← Nat.cast_sum, this, Nat.cast_sub h4]
    push_cast; ring
  have h2 : ∑ x : S, 2 * π * ((R x).k : ℝ) = 2 * π * (4 * S.card - 4) := by
    rw [← mul_sum, hkS]
  have h3 : ∑ _x : S, π = S.card * π := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h2, h3] at e3
  linear_combination e3 / 2

/-- **The area clause of `HasKatzAreaTiling`** (the third clause of `HasPolarTiling`), given
`KatzTiling`. -/
theorem katzArea_clause (hK : KatzTiling) : ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a →
    a < 1 / 2 → IsStressedSet S a →
      ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π :=
  fun _ _ _ ha hS R => hS.sum_triArea hK ha R

/-- **`HasKatzAreaTiling` holds given Katz's tiling lemma** (Katz's count and the area clause). -/
theorem hasKatzAreaTiling_of_katzTiling (hK : KatzTiling) : HasKatzAreaTiling :=
  (hasKatzAreaTiling_iff hK).2 (katzArea_clause hK)

/-- **`HasPolarTiling` holds given Katz's tiling lemma** (its (MW4) clause is a theorem,
`hasPolarTiling_clause_mw4`). -/
theorem hasPolarTiling_of_katzTiling (hK : KatzTiling) : HasPolarTiling :=
  hasPolarTiling_of_katzArea (hasKatzAreaTiling_of_katzTiling hK)

/-- **`HasPolarPartition` holds given Katz's tiling lemma.** -/
theorem hasPolarPartition_of_katzTiling (hK : KatzTiling) : HasPolarPartition :=
  hasPolarPartition_of_katzArea (hasKatzAreaTiling_of_katzTiling hK)

end SphericalRips

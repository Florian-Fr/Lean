module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Functions on a plane that are additive on lines

Let `O` be a discrete valuation ring with the uniformizer `π` and a residue field `k` of
characteristic `2`, and let `ω(a, b) = a₁ b₂ - b₁ a₂` be the determinant on `O²`. For every additive
map `χ : k → ℚ/ℤ` and every `m` there is a function `φ : O² → ℚ/ℤ` such that

`φ(a + b) = φ(a) + φ(b) + χ(t mod π)` whenever `ω(a, b) = π^m t`.

In particular `φ` is additive on every line. So for every finite family of triples of vectors with
the sum zero, such that the sum of the vectors on any line is zero, the sum of the residues of the
numbers `ω / π^m` is zero. For the sides of the triangles of a dissection this is a relation between
the areas of the triangles.

The function is constructed by induction on `m`. For `m = 0` it is the quadratic form `χ(x y)`. For
`m ≥ 1` the vectors that are not divisible by `π` are distributed over the lattices
`{b | π^m ∣ ω(a, b)}`, and on each of them the function is the sum of a quadratic form and of an
extension of an additive function.

## Main results

* `TopComb.lineAdditivePlaneDet`: the determinant `ω`.
* `TopComb.exists_lineAdditive`: the function `φ`.
* `TopComb.sum_residue_eq_zero`: the relation for families of triples.

## References

* D. Krachun, *A proof of Stein's equidissection conjecture*, arXiv:2611.20240.
* D. Rudenko, *A property of trivalent graphs related to equidissections*, arXiv:1411.0285.
-/

@[expose] public section

open IsLocalRing Finset

namespace TopComb

section Det

variable {R : Type*} [CommRing R]

/-- The determinant `a₁ b₂ - b₁ a₂` of two vectors in the plane `R²`. -/
def lineAdditivePlaneDet (a b : R × R) : R := a.1 * b.2 - b.1 * a.2

@[simp] theorem planeDet_self (a : R × R) : lineAdditivePlaneDet a a = 0 := sub_self _

theorem planeDet_swap (a b : R × R) : lineAdditivePlaneDet b a = -lineAdditivePlaneDet a b := by
  simp only [lineAdditivePlaneDet]; ring

theorem planeDet_add_right (a b c : R × R) : lineAdditivePlaneDet a (b + c) = lineAdditivePlaneDet a b + lineAdditivePlaneDet a c := by
  simp only [lineAdditivePlaneDet, Prod.fst_add, Prod.snd_add]; ring

theorem planeDet_add_left (a b c : R × R) : lineAdditivePlaneDet (a + b) c = lineAdditivePlaneDet a c + lineAdditivePlaneDet b c := by
  simp only [lineAdditivePlaneDet, Prod.fst_add, Prod.snd_add]; ring

theorem planeDet_smul_right (r : R) (a b : R × R) : lineAdditivePlaneDet a (r • b) = r * lineAdditivePlaneDet a b := by
  simp only [lineAdditivePlaneDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem planeDet_smul_left (r : R) (a b : R × R) : lineAdditivePlaneDet (r • a) b = r * lineAdditivePlaneDet a b := by
  simp only [lineAdditivePlaneDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] theorem planeDet_zero_right (a : R × R) : lineAdditivePlaneDet a 0 = 0 := by simp [lineAdditivePlaneDet]

@[simp] theorem planeDet_neg_right (a b : R × R) : lineAdditivePlaneDet a (-b) = -lineAdditivePlaneDet a b := by
  simp only [lineAdditivePlaneDet, Prod.fst_neg, Prod.snd_neg]; ring

theorem planeDet_sum_right {ι : Type*} (s : Finset ι) (a : R × R) (v : ι → R × R) :
    lineAdditivePlaneDet a (∑ i ∈ s, v i) = ∑ i ∈ s, lineAdditivePlaneDet a (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, planeDet_add_right, ih]

/-- The determinant of two vectors in terms of their coordinates with respect to `a`, `u`. -/
theorem planeDet_mul_planeDet (a u z w : R × R) : lineAdditivePlaneDet a u * lineAdditivePlaneDet z w =
    lineAdditivePlaneDet z u * lineAdditivePlaneDet a w - lineAdditivePlaneDet w u * lineAdditivePlaneDet a z := by
  simp only [lineAdditivePlaneDet]; ring

/-- Two vectors that are parallel to a nonzero vector are parallel. -/
theorem planeDet_eq_zero_trans [IsDomain R] {a b c : R × R} (hb : b ≠ 0) (hab : lineAdditivePlaneDet a b = 0)
    (hbc : lineAdditivePlaneDet b c = 0) : lineAdditivePlaneDet a c = 0 := by
  have h1 : b.1 * lineAdditivePlaneDet a c = 0 := by
    have : b.1 * lineAdditivePlaneDet a c = a.1 * lineAdditivePlaneDet b c + c.1 * lineAdditivePlaneDet a b := by
      simp only [lineAdditivePlaneDet]; ring
    rw [this, hab, hbc, mul_zero, mul_zero, add_zero]
  have h2 : b.2 * lineAdditivePlaneDet a c = 0 := by
    have : b.2 * lineAdditivePlaneDet a c = a.2 * lineAdditivePlaneDet b c + c.2 * lineAdditivePlaneDet a b := by
      simp only [lineAdditivePlaneDet]; ring
    rw [this, hab, hbc, mul_zero, mul_zero, add_zero]
  by_contra h
  exact hb (Prod.ext ((mul_eq_zero.1 h1).resolve_right h) ((mul_eq_zero.1 h2).resolve_right h))

end Det

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {π : O} {χ : ResidueField O →+ AddCircle (1 : ℚ)}

/-- A vector that is not divisible by the uniformizer has the determinant `1` with some vector. -/
theorem exists_planeDet_eq_one (hπ : Irreducible π) {a : O × O} (ha : ∀ v, a ≠ π • v) :
    ∃ u, lineAdditivePlaneDet a u = 1 := by
  have key {x : O} (hx : ¬ IsUnit x) : ∃ y, x = π * y := by
    have : x ∈ maximalIdeal O := hx
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at this
    exact this
  by_cases h1 : IsUnit a.1
  · obtain ⟨y, hy⟩ := h1.exists_right_inv
    exact ⟨(0, y), by simp [lineAdditivePlaneDet, hy]⟩
  by_cases h2 : IsUnit a.2
  · obtain ⟨y, hy⟩ := h2.exists_left_inv
    exact ⟨(-y, 0), by simp [lineAdditivePlaneDet, hy]⟩
  obtain ⟨x, hx⟩ := key h1
  obtain ⟨y, hy⟩ := key h2
  exact absurd (Prod.ext hx hy) (ha (x, y))

theorem residue_uniformizer (hπ : Irreducible π) : residue O π = 0 := by
  rw [residue_eq_zero_iff, hπ.maximalIdeal_eq]
  exact Ideal.mem_span_singleton_self π

/-- The lattice of the vectors `b` such that `ω(a, b)` is divisible by `r`. -/
def detLattice (r : O) (a : O × O) : Submodule O (O × O) where
  carrier := {b | r ∣ lineAdditivePlaneDet a b}
  add_mem' h1 h2 := by
    rw [Set.mem_ofPred_eq, planeDet_add_right]
    exact dvd_add h1 h2
  zero_mem' := by simp
  smul_mem' c b h := by
    rw [Set.mem_ofPred_eq, planeDet_smul_right]
    exact h.mul_left c

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem mem_detLattice {r : O} {a b : O × O} : b ∈ detLattice r a ↔ r ∣ lineAdditivePlaneDet a b := Iff.rfl

/-- The determinant of two vectors of the lattice of a primitive vector is divisible by `r`. -/
theorem dvd_planeDet_of_mem (hπ : Irreducible π) {r : O} {a : O × O} (ha : ∀ v, a ≠ π • v)
    {z w : O × O} (hz : z ∈ detLattice r a) (hw : w ∈ detLattice r a) : r ∣ lineAdditivePlaneDet z w := by
  obtain ⟨u, hu⟩ := exists_planeDet_eq_one hπ ha
  rw [← one_mul (lineAdditivePlaneDet z w), ← hu, planeDet_mul_planeDet]
  exact dvd_sub (hw.mul_left _) (hz.mul_left _)

/-- Every primitive vector of the lattice of a primitive vector defines the same lattice. -/
theorem detLattice_eq (hπ : Irreducible π) {r : O} {a c : O × O} (ha : ∀ v, a ≠ π • v)
    (hc : ∀ v, c ≠ π • v) (hac : c ∈ detLattice r a) : detLattice r c = detLattice r a := by
  have hca : a ∈ detLattice r c := by
    rw [mem_detLattice, planeDet_swap]
    exact (dvd_neg).2 hac
  exact le_antisymm (fun z hz => dvd_planeDet_of_mem hπ hc hca hz)
    fun z hz => dvd_planeDet_of_mem hπ ha hac hz

/-- **The function on one lattice.** -/
theorem exists_lineAdditive_on_lattice (hπ : Irreducible π) (h2 : (2 : ResidueField O) = 0) {m : ℕ}
    {ψ : O × O → AddCircle (1 : ℚ)} (hψ : ∀ a b t, lineAdditivePlaneDet (π • a) (π • b) = π ^ m * t →
      ψ (a + b) = ψ a + ψ b + χ (residue O t)) {a : O × O} (ha : ∀ v, a ≠ π • v) :
    ∃ φ : O × O → AddCircle (1 : ℚ), (∀ v, π • v ∈ detLattice (π ^ m) a → φ (π • v) = ψ v) ∧
      ∀ z ∈ detLattice (π ^ m) a, ∀ w ∈ detLattice (π ^ m) a, ∀ t, lineAdditivePlaneDet z w = π ^ m * t →
        φ (z + w) = φ z + φ w + χ (residue O t) := by
  classical
  obtain ⟨u, hu⟩ := exists_planeDet_eq_one hπ ha
  have hπm : π ^ m ≠ 0 := pow_ne_zero _ hπ.ne_zero
  set L := detLattice (π ^ m) a with hL
  -- the second coordinate
  choose! y hy using fun (z : O × O) (hz : z ∈ L) => hz
  have hyadd {z w : O × O} (hz : z ∈ L) (hw : w ∈ L) : y (z + w) = y z + y w := by
    refine mul_left_cancel₀ hπm ?_
    rw [← hy _ (L.add_mem hz hw), mul_add, ← hy z hz, ← hy w hw, planeDet_add_right]
  have hdet {z w : O × O} (hz : z ∈ L) (hw : w ∈ L) {t : O} (ht : lineAdditivePlaneDet z w = π ^ m * t) :
      t = lineAdditivePlaneDet z u * y w - lineAdditivePlaneDet w u * y z := by
    refine mul_left_cancel₀ hπm ?_
    rw [← ht, ← one_mul (lineAdditivePlaneDet z w), ← hu, planeDet_mul_planeDet, hy z hz, hy w hw]
    ring
  -- the additive function on the vectors divisible by `π`
  let M : Submodule O (O × O) := L.comap (LinearMap.lsmul O (O × O) π)
  have hM {v : O × O} : v ∈ M ↔ π • v ∈ L := Iff.rfl
  let f : M →ₗ[O] L := (LinearMap.lsmul O (O × O) π).restrict fun v hv => hv
  have hf : Function.Injective f := fun v w h => by
    have h1 : π • v.1 = π • w.1 := congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ hπ.ne_zero h1)
  let ψ' : CharacterModule M := AddMonoidHom.mk' (fun v => ψ v.1) fun v w => by
    obtain ⟨t, ht⟩ := dvd_planeDet_of_mem hπ ha v.2 w.2
    have h1 := hdet v.2 w.2 ht
    have h3 : residue O t = 0 := by
      have h4 (z : O × O) : lineAdditivePlaneDet ((LinearMap.lsmul O (O × O) π) z) u = π * lineAdditivePlaneDet z u :=
        planeDet_smul_left _ _ _
      rw [h1, h4, h4]
      simp [residue_uniformizer hπ]
    have h5 := hψ v.1 w.1 t ht
    rw [h3, map_zero, add_zero] at h5
    exact h5
  obtain ⟨θ, hθ⟩ := CharacterModule.dual_surjective_of_injective f hf ψ'
  refine ⟨fun z => if hz : z ∈ L then χ (residue O (lineAdditivePlaneDet z u * y z)) + θ ⟨z, hz⟩ else 0,
    fun v hv => ?_, fun z hz w hw t ht => ?_⟩
  · have h1 : θ ⟨π • v, hv⟩ = ψ v := DFunLike.congr_fun hθ (⟨v, hv⟩ : M)
    simp only [hv, dite_true, h1, planeDet_smul_left]
    simp [residue_uniformizer hπ]
  · have h1 : θ ⟨z + w, L.add_mem hz hw⟩ = θ ⟨z, hz⟩ + θ ⟨w, hw⟩ := map_add θ ⟨z, hz⟩ ⟨w, hw⟩
    simp only [hz, hw, L.add_mem hz hw, dite_true, h1, hyadd hz hw, planeDet_add_left]
    have h3 : residue O ((lineAdditivePlaneDet z u + lineAdditivePlaneDet w u) * (y z + y w)) =
        residue O (lineAdditivePlaneDet z u * y z) + residue O (lineAdditivePlaneDet w u * y w) + residue O t := by
      rw [hdet hz hw ht]
      simp only [map_mul, map_add, map_sub]
      linear_combination (residue O (lineAdditivePlaneDet w u) * residue O (y z)) * h2
    rw [h3, map_add, map_add]
    abel

/-- **The inductive step.** -/
theorem exists_lineAdditive_step (hπ : Irreducible π) (h2 : (2 : ResidueField O) = 0) {m : ℕ}
    {ψ : O × O → AddCircle (1 : ℚ)} (hψ : ∀ a b t, lineAdditivePlaneDet (π • a) (π • b) = π ^ m * t →
      ψ (a + b) = ψ a + ψ b + χ (residue O t)) :
    ∃ φ : O × O → AddCircle (1 : ℚ), ∀ a b t, lineAdditivePlaneDet a b = π ^ m * t →
      φ (a + b) = φ a + φ b + χ (residue O t) := by
  classical
  let good (L : Submodule O (O × O)) (φ : O × O → AddCircle (1 : ℚ)) : Prop :=
    (∀ v, π • v ∈ L → φ (π • v) = ψ v) ∧ ∀ z ∈ L, ∀ w ∈ L, ∀ t, lineAdditivePlaneDet z w = π ^ m * t →
      φ (z + w) = φ z + φ w + χ (residue O t)
  have hgood {a : O × O} (ha : ∀ v, a ≠ π • v) : ∃ φ, good (detLattice (π ^ m) a) φ :=
    exists_lineAdditive_on_lattice hπ h2 hψ ha
  let F (L : Submodule O (O × O)) : O × O → AddCircle (1 : ℚ) :=
    if h : ∃ φ, good L φ then h.choose else 0
  have hF {a : O × O} (ha : ∀ v, a ≠ π • v) :
      good (detLattice (π ^ m) a) (F (detLattice (π ^ m) a)) := by
    have h := hgood ha
    simp only [F, h, dite_true]
    exact h.choose_spec
  let φ : O × O → AddCircle (1 : ℚ) := fun a =>
    if h : ∃ v, a = π • v then ψ h.choose else F (detLattice (π ^ m) a) a
  have hφ1 (v : O × O) : φ (π • v) = ψ v := by
    have h : ∃ w, π • v = π • w := ⟨v, rfl⟩
    have h1 : h.choose = v := (smul_right_injective _ hπ.ne_zero h.choose_spec).symm
    exact (dite_eq_left h).trans (congrArg ψ h1)
  have hφ2 {a c : O × O} (ha : ∀ v, a ≠ π • v) (hc : c ∈ detLattice (π ^ m) a) :
      φ c = F (detLattice (π ^ m) a) c := by
    by_cases h : ∃ v, c = π • v
    · obtain ⟨v, rfl⟩ := h
      rw [hφ1, (hF ha).1 v hc]
    · rw [← detLattice_eq hπ ha (fun v hv => h ⟨v, hv⟩) hc]
      exact dite_eq_right h
  have key {a b : O × O} {t : O} (ha : ∀ v, a ≠ π • v) (ht : lineAdditivePlaneDet a b = π ^ m * t) :
      φ (a + b) = φ a + φ b + χ (residue O t) := by
    have h1 : a ∈ detLattice (π ^ m) a := by simp [mem_detLattice]
    have h3 : b ∈ detLattice (π ^ m) a := ⟨t, ht⟩
    rw [hφ2 ha h1, hφ2 ha h3, hφ2 ha (add_mem h1 h3)]
    exact (hF ha).2 a h1 b h3 t ht
  refine ⟨φ, fun a b t ht => ?_⟩
  by_cases ha : ∃ v, a = π • v
  · by_cases hb : ∃ v, b = π • v
    · obtain ⟨v, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      rw [← smul_add, hφ1, hφ1, hφ1]
      exact hψ v w t ht
    · have h1 : lineAdditivePlaneDet b a = π ^ m * (-t) := by rw [planeDet_swap, ht, mul_neg]
      have h3 : residue O (-t) = residue O t := by
        rw [map_neg, neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
      rw [add_comm, key (fun v hv => hb ⟨v, hv⟩) h1, h3, add_comm (φ b)]
  · exact key (fun v hv => ha ⟨v, hv⟩) ht

/-- **Functions that are additive on lines.** Let `O` be a discrete valuation ring with the
uniformizer `π` and a residue field of characteristic `2`. For every `m` and every additive map `χ`
from the residue field to `ℚ/ℤ` there is a function `φ : O² → ℚ/ℤ` such that
`φ(a + b) = φ(a) + φ(b) + χ(t mod π)` whenever `ω(a, b) = π^m t`. -/
theorem exists_lineAdditive (hπ : Irreducible π) (h2 : (2 : ResidueField O) = 0)
    (χ : ResidueField O →+ AddCircle (1 : ℚ)) (m : ℕ) :
    ∃ φ : O × O → AddCircle (1 : ℚ), ∀ a b t, lineAdditivePlaneDet a b = π ^ m * t →
      φ (a + b) = φ a + φ b + χ (residue O t) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun a => χ (residue O (a.1 * a.2)), fun a b t ht => ?_⟩
    rw [pow_zero, one_mul] at ht
    have h1 : residue O ((a + b).1 * (a + b).2) =
        residue O (a.1 * a.2) + residue O (b.1 * b.2) + residue O t := by
      rw [← ht]
      simp only [lineAdditivePlaneDet, Prod.fst_add, Prod.snd_add, map_mul, map_add, map_sub]
      linear_combination (residue O b.1 * residue O a.2) * h2
    exact (congrArg χ h1).trans (by rw [map_add, map_add])
  | one =>
    refine exists_lineAdditive_step hπ h2 (ψ := 0) fun a b t ht => ?_
    have h1 : t = π * lineAdditivePlaneDet a b := by
      refine mul_left_cancel₀ hπ.ne_zero ?_
      rw [pow_one] at ht
      rw [← ht, planeDet_smul_left, planeDet_smul_right]
    rw [h1, map_mul, residue_uniformizer hπ]
    simp
  | more m ih _ =>
    obtain ⟨ψ, hψ⟩ := ih
    refine exists_lineAdditive_step hπ h2 (ψ := ψ) fun a b t ht => hψ a b t ?_
    refine mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) ?_
    rw [← mul_assoc, ← pow_add, add_comm 2 m, ← ht, planeDet_smul_left, planeDet_smul_right]
    ring

/-- A function that is additive on lines vanishes on families of vectors whose sums on all lines are
zero. -/
theorem sum_eq_zero_of_forall_line {R T ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup T]
    {φ : R × R → T} (hφ : ∀ a b, lineAdditivePlaneDet a b = 0 → φ (a + b) = φ a + φ b) [DecidableEq R]
    (s : Finset ι) (v : ι → R × R)
    (hv : ∀ d ≠ 0, ∑ i ∈ s with lineAdditivePlaneDet d (v i) = 0, v i = 0) : ∑ i ∈ s, φ (v i) = 0 := by
  classical
  have h0 : φ 0 = 0 := by simpa using hφ 0 0 (by simp)
  -- on a line
  have hline (d : R × R) (hd : d ≠ 0) (t : Finset ι) (ht : ∀ i ∈ t, lineAdditivePlaneDet d (v i) = 0) :
      φ (∑ i ∈ t, v i) = ∑ i ∈ t, φ (v i) := by
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert i t hi ih =>
      have h1 : lineAdditivePlaneDet d (∑ j ∈ t, v j) = 0 := by
        rw [planeDet_sum_right]
        exact sum_eq_zero fun j hj => ht j (mem_insert_of_mem hj)
      rw [sum_insert hi, sum_insert hi, ← ih fun j hj => ht j (mem_insert_of_mem hj)]
      refine hφ _ _ (planeDet_eq_zero_trans hd ?_ h1)
      rw [planeDet_swap, ht i (mem_insert_self _ _), neg_zero]
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : ∃ i ∈ s, v i ≠ 0
    · obtain ⟨i, hi, hvi⟩ := h
      rw [← sum_filter_add_sum_filter_not s fun j => lineAdditivePlaneDet (v i) (v j) = 0,
        ← hline (v i) hvi _ fun j hj => (mem_filter.1 hj).2, hv _ hvi, h0, zero_add]
      refine ih _ (filter_ssubset.2 ⟨i, hi, by simp⟩) fun d hd => ?_
      rw [filter_filter]
      by_cases hdi : lineAdditivePlaneDet d (v i) = 0
      · refine sum_eq_zero fun j hj => absurd ?_ (mem_filter.1 hj).2.1
        exact planeDet_eq_zero_trans hd (by rw [planeDet_swap, hdi, neg_zero]) (mem_filter.1 hj).2.2
      · rw [← hv d hd]
        refine sum_subset (fun j hj => ?_) fun j hj hj' => ?_
        · exact mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.2⟩
        · by_contra hvj
          have h1 : lineAdditivePlaneDet (v i) (v j) = 0 := by
            by_contra h2
            exact hj' (mem_filter.2 ⟨(mem_filter.1 hj).1, h2, (mem_filter.1 hj).2⟩)
          refine hdi (planeDet_eq_zero_trans hvj (mem_filter.1 hj).2 ?_)
          rw [planeDet_swap, h1, neg_zero]
    · push Not at h
      exact sum_eq_zero fun i hi => by rw [h i hi, h0]

/-- **The relation between determinants.** Let `O` be a discrete valuation ring with the uniformizer
`π` and a residue field of characteristic `2`. Let `v i 0`, `v i 1`, `v i 2` be a finite family of
triples of vectors in `O²` with the sum zero, and let `ω(v i 0, v i 1) = π^m t i`. If for every line
through the origin the sum of all vectors `v i j` on this line is zero, then the sum of the residues
of the numbers `t i` is zero. -/
theorem sum_residue_eq_zero {ι : Type*} [Fintype ι] [DecidableEq O] (hπ : Irreducible π)
    (h2 : (2 : ResidueField O) = 0) {v : ι → Fin 3 → O × O} (hv : ∀ i, ∑ j, v i j = 0) {m : ℕ}
    {t : ι → O} (ht : ∀ i, lineAdditivePlaneDet (v i 0) (v i 1) = π ^ m * t i)
    (hline : ∀ d ≠ 0, ∑ p : ι × Fin 3 with lineAdditivePlaneDet d (v p.1 p.2) = 0, v p.1 p.2 = 0) :
    ∑ i, residue O (t i) = 0 := by
  classical
  by_contra hne
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let χ : ResidueField O →+ AddCircle (1 : ℚ) := c
  have hχ : χ (∑ i, residue O (t i)) ≠ 0 := hc
  obtain ⟨φ, hφ⟩ := exists_lineAdditive hπ h2 χ m
  have hφ0 (a b : O × O) (h : lineAdditivePlaneDet a b = 0) : φ (a + b) = φ a + φ b := by
    have h1 := hφ a b 0 (by rw [h, mul_zero])
    rwa [map_zero, map_zero, add_zero] at h1
  have h0 : φ 0 = 0 := by simpa using hφ0 0 0 (by simp)
  have hneg (a : O × O) : φ (-a) = -φ a := by
    have h1 := hφ0 a (-a) (by simp)
    rw [add_neg_cancel, h0] at h1
    exact (neg_eq_of_add_eq_zero_right h1.symm).symm
  have htri (i : ι) : ∑ j, φ (v i j) = -χ (residue O (t i)) := by
    have h1 := hv i
    rw [Fin.sum_univ_three] at h1 ⊢
    rw [← neg_eq_of_add_eq_zero_right h1, hneg, hφ _ _ _ (ht i)]
    abel
  have h3 := sum_eq_zero_of_forall_line hφ0 univ (fun p : ι × Fin 3 => v p.1 p.2) hline
  rw [Fintype.sum_prod_type, sum_congr rfl fun i _ => htri i, sum_neg_distrib, neg_eq_zero,
    ← map_sum] at h3
  exact hχ h3

end TopComb

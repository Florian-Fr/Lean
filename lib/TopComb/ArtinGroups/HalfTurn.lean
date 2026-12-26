module

public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
public import TauCeti.GroupTheory.Coxeter.Restriction
public import TopComb.ArtinGroups.PositiveLift

/-!
# The half turn in an Artin group of finite type

Let `(W, S)` be a finite Coxeter system with the longest element `w₀`. The *half turn* `Δ` of the
Artin group is the positive lift of `w₀`; for the braid groups it is the half twist of all strands.
The conjugation with `Δ` permutes the generators in the same way as the conjugation with `w₀`
permutes the simple reflections, so `Δ²` is central. Every element of the Artin group is the product
of a power of `Δ⁻²` and a positive element.

The module also describes the divisibility of the positive elements by the generators, which is used
for the normal form and for the center: every positive element `x` has a greatest divisor on the
left of the form `posLift w`, its *head*. The half turn is the least common multiple of the
generators.

## Main definitions

* `positiveElements M`: the submonoid of the products of generators;
* `halfTurn cs`: the element `Δ`;
* `oppIndex cs`: the permutation of the generators given by the conjugation with `Δ`.

## Main results

* `gen_mul_halfTurn`: `σ_i Δ = Δ σ_{i'}` for `i' = oppIndex cs i`;
* `halfTurn_sq_mem_center`: **`Δ²` is central**;
* `exists_halfTurn_sq_pow_mul`: every element is `Δ^(-2k) p` with a positive element `p`;
* `exists_head`: the head of a positive element;
* `halfTurn_inv_mul_mem_of_forall`: a positive element that is divisible by all generators is
  divisible by `Δ`.

## References

* F. A. Garside, *The braid group and other groups*, Quart. J. Math. Oxford 20 (1969), 235–254.
* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open TauCeti

namespace TopComb.ArtinGroups

open Gallery CategoryTheory

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ### Positive elements -/

variable (M) in
/-- **The positive elements** of an Artin group: the products of generators. -/
def positiveElements : Submonoid (ArtinGroup M) :=
  Submonoid.closure (Set.range (ArtinGroup.gen M))

theorem gen_mem_positiveElements (i : B) : ArtinGroup.gen M i ∈ positiveElements M :=
  Submonoid.subset_closure ⟨i, rfl⟩

theorem prod_gen_mem_positiveElements (ω : List B) :
    (ω.map (ArtinGroup.gen M)).prod ∈ positiveElements M :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact gen_mem_positiveElements i

theorem mem_positiveElements_iff {a : ArtinGroup M} :
    a ∈ positiveElements M ↔ ∃ ω : List B, (ω.map (ArtinGroup.gen M)).prod = a := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨[i], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨ω, rfl⟩ := hx
      obtain ⟨ω', rfl⟩ := hy
      exact ⟨ω ++ ω', by simp⟩
  · rintro ⟨ω, rfl⟩
    exact prod_gen_mem_positiveElements ω

/-- The exponent sum of a positive element is not negative, and it is zero only for `1`. -/
theorem exists_exponentSum_eq {a : ArtinGroup M} (ha : a ∈ positiveElements M) :
    ∃ n : ℕ, ArtinGroup.exponentSum M a = Multiplicative.ofAdd (n : ℤ) ∧ (n = 0 → a = 1) := by
  obtain ⟨ω, rfl⟩ := mem_positiveElements_iff.1 ha
  refine ⟨ω.length, exponentSum_prod_gen ω, fun h => ?_⟩
  rw [List.length_eq_zero_iff.1 h]
  rfl

/-- **The positive elements and their inverses** meet only in `1`. -/
theorem eq_one_of_mem_of_inv_mem {a : ArtinGroup M} (ha : a ∈ positiveElements M)
    (ha' : a⁻¹ ∈ positiveElements M) : a = 1 := by
  obtain ⟨n, h1, h2⟩ := exists_exponentSum_eq ha
  obtain ⟨m, h3, -⟩ := exists_exponentSum_eq ha'
  rw [map_inv, h1, ← ofAdd_neg] at h3
  have h4 := Multiplicative.ofAdd.injective h3
  exact h2 (by omega)

variable (cs : CoxeterSystem M W)

theorem posLift_mem_positiveElements (w : W) : posLift cs w ∈ positiveElements M := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [posLift_wordProd cs hω]
  exact prod_gen_mem_positiveElements ω

section Finite

variable [Finite W]

/-! ### The longest element and the half turn -/

/-- The longest element of a finite Coxeter group. -/
noncomputable def longest : W := (Coxeter.exists_isLongest cs).choose

theorem isLongest_longest : cs.IsLongest (longest cs) := (Coxeter.exists_isLongest cs).choose_spec

theorem length_longest_mul_mul (w : W) :
    cs.length (longest cs * w * longest cs) = cs.length w := by
  have h1 := (isLongest_longest cs).length_mul_add_length (longest cs * w)
  have h2 := (isLongest_longest cs).length_mul_left_add_length w
  omega

theorem exists_longest_mul_mul (i : B) :
    ∃ j, longest cs * cs.simple i * longest cs = cs.simple j :=
  cs.length_eq_one_iff.1 (by rw [length_longest_mul_mul, cs.length_simple])

/-- **The opposition involution**: the permutation `i ↦ i'` of the generators with
`w₀ s_i w₀ = s_{i'}`. -/
noncomputable def oppIndex : Equiv.Perm B :=
  have h : Function.Involutive fun i => (exists_longest_mul_mul cs i).choose := fun i => by
    refine cs.simple_injective ?_
    rw [← (exists_longest_mul_mul cs _).choose_spec, ← (exists_longest_mul_mul cs i).choose_spec,
      mul_assoc, (isLongest_longest cs).mul_mul_cancel_right,
      (isLongest_longest cs).mul_mul_cancel_left]
  h.toPerm

theorem simple_oppIndex (i : B) :
    cs.simple (oppIndex cs i) = longest cs * cs.simple i * longest cs :=
  (exists_longest_mul_mul cs i).choose_spec.symm

@[simp] theorem oppIndex_oppIndex (i : B) : oppIndex cs (oppIndex cs i) = i :=
  cs.simple_injective (by
    rw [simple_oppIndex, simple_oppIndex, mul_assoc, (isLongest_longest cs).mul_mul_cancel_right,
      (isLongest_longest cs).mul_mul_cancel_left])

/-- **The half turn** `Δ` of an Artin group of finite type: the positive lift of the longest
element of the Coxeter group. -/
noncomputable def halfTurn : ArtinGroup M := posLift cs (longest cs)

theorem halfTurn_mem_positiveElements : halfTurn cs ∈ positiveElements M :=
  posLift_mem_positiveElements cs _

@[simp] theorem toCoxeterGroup_halfTurn : ArtinGroup.toCoxeterGroup cs (halfTurn cs) = longest cs :=
  toCoxeterGroup_posLift cs _

theorem exponentSum_halfTurn :
    ArtinGroup.exponentSum M (halfTurn cs) = Multiplicative.ofAdd (cs.length (longest cs) : ℤ) :=
  exponentSum_posLift cs _

/-- The half turn is divisible on the left by every positive lift. -/
theorem posLift_mul_posLift_eq_halfTurn (w : W) :
    posLift cs w * posLift cs (w⁻¹ * longest cs) = halfTurn cs := by
  have h1 := (isLongest_longest cs).length_mul_add_length w⁻¹
  rw [← posLift_mul, mul_inv_cancel_left, halfTurn]
  rw [cs.length_inv] at h1
  rw [mul_inv_cancel_left]
  omega

/-- The half turn is divisible on the right by every positive lift. -/
theorem posLift_mul_posLift_eq_halfTurn' (w : W) :
    posLift cs (longest cs * w⁻¹) * posLift cs w = halfTurn cs := by
  have h1 := (isLongest_longest cs).length_mul_left_add_length w⁻¹
  rw [← posLift_mul, inv_mul_cancel_right, halfTurn]
  rw [cs.length_inv] at h1
  rw [inv_mul_cancel_right]
  omega

/-- **The conjugation with the half turn** on the positive lifts is the conjugation with `w₀`. -/
theorem posLift_mul_halfTurn (w : W) :
    posLift cs w * halfTurn cs = halfTurn cs * posLift cs (longest cs * w * longest cs) := by
  have h1 := posLift_mul_posLift_eq_halfTurn' cs (longest cs * w * longest cs)
  have h2 : longest cs * (longest cs * w * longest cs)⁻¹ = w⁻¹ * longest cs := by
    rw [mul_inv_rev, mul_inv_rev, (isLongest_longest cs).inv_eq,
      (isLongest_longest cs).mul_mul_cancel_left]
  rw [h2] at h1
  conv_lhs => rw [← h1, ← mul_assoc, posLift_mul_posLift_eq_halfTurn]

/-- The half turn permutes the generators: `σ_i Δ = Δ σ_{i'}`. -/
theorem gen_mul_halfTurn (i : B) :
    ArtinGroup.gen M i * halfTurn cs = halfTurn cs * ArtinGroup.gen M (oppIndex cs i) := by
  rw [← posLift_simple cs, posLift_mul_halfTurn, ← simple_oppIndex, posLift_simple]

theorem halfTurn_mul_gen (i : B) :
    halfTurn cs * ArtinGroup.gen M i = ArtinGroup.gen M (oppIndex cs i) * halfTurn cs := by
  rw [gen_mul_halfTurn, oppIndex_oppIndex]

/-- **The square of the half turn is central.** -/
theorem halfTurn_sq_mem_center : halfTurn cs ^ 2 ∈ Subgroup.center (ArtinGroup M) := by
  rw [Subgroup.mem_center_iff]
  intro a
  induction a using ArtinGroup.gen_induction_on with
  | gen i =>
    rw [sq, ← mul_assoc, gen_mul_halfTurn, mul_assoc, gen_mul_halfTurn, oppIndex_oppIndex,
      mul_assoc]
  | one => simp
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | inv a ha => exact (Commute.inv_left (show Commute a _ from ha)).eq

/-- The half turn has infinite order if there is a generator. -/
theorem halfTurn_zpow_eq_one_iff [Nonempty B] {k : ℤ} : halfTurn cs ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  have h1 := congrArg (ArtinGroup.exponentSum M) h
  rw [map_zpow, exponentSum_halfTurn, ← ofAdd_zsmul, map_one] at h1
  have h2 : k * (cs.length (longest cs) : ℤ) = 0 := Multiplicative.ofAdd.injective h1
  refine (mul_eq_zero.1 h2).resolve_right fun h3 => ?_
  have h4 := (isLongest_longest cs).length_le (cs.simple (Classical.arbitrary B))
  rw [cs.length_simple] at h4
  omega

/-- A positive element times `Δ` is `Δ` times a positive element. -/
theorem halfTurn_inv_mul_mul_mem {a : ArtinGroup M} (ha : a ∈ positiveElements M) :
    (halfTurn cs)⁻¹ * a * halfTurn cs ∈ positiveElements M := by
  induction ha using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [mul_assoc, gen_mul_halfTurn, inv_mul_cancel_left]
    exact gen_mem_positiveElements _
  | one => simp
  | mul x y _ _ hx hy =>
    have h1 : (halfTurn cs)⁻¹ * (x * y) * halfTurn cs =
      ((halfTurn cs)⁻¹ * x * halfTurn cs) * ((halfTurn cs)⁻¹ * y * halfTurn cs) := by group
    rw [h1]
    exact mul_mem hx hy

/-- The positive word `c` with `σ_i c = Δ²`, as an element of the Artin group. -/
theorem exists_gen_mul_eq_halfTurn_sq (i : B) :
    ∃ c ∈ positiveElements M, ArtinGroup.gen M i * c = halfTurn cs ^ 2 := by
  refine ⟨posLift cs ((cs.simple i)⁻¹ * longest cs) * halfTurn cs,
    mul_mem (posLift_mem_positiveElements cs _) (halfTurn_mem_positiveElements cs), ?_⟩
  rw [← posLift_simple cs, ← mul_assoc, posLift_mul_posLift_eq_halfTurn, sq]

/-- **Every element of an Artin group of finite type is the product of a power of the central
element `Δ⁻²` and a positive element** (F. A. Garside, E. Brieskorn and K. Saito, P. Deligne). -/
theorem exists_halfTurn_sq_pow_mul (a : ArtinGroup M) :
    ∃ k : ℕ, (halfTurn cs ^ 2) ^ k * a ∈ positiveElements M := by
  have hc := fun k => Subgroup.mem_center_iff.1
    (Subgroup.pow_mem _ (halfTurn_sq_mem_center cs) k)
  induction a using ArtinGroup.gen_induction_on with
  | gen i => exact ⟨0, by simpa using gen_mem_positiveElements i⟩
  | one => exact ⟨0, by simp⟩
  | mul a b ha hb =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨k + m, ?_⟩
    rw [pow_add, mul_assoc, ← mul_assoc _ a, ← hc m a, mul_assoc a, ← mul_assoc]
    exact mul_mem hk hm
  | inv a ha =>
    clear ha
    -- the inverses of positive elements
    have key : ∀ p ∈ positiveElements M, ∃ k : ℕ,
        (halfTurn cs ^ 2) ^ k * p⁻¹ ∈ positiveElements M := by
      intro p hp
      induction hp using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨c, h1, h2⟩ := exists_gen_mul_eq_halfTurn_sq cs i
        refine ⟨1, ?_⟩
        rw [← hc 1, pow_one, ← h2, inv_mul_cancel_left]
        exact h1
      | one => exact ⟨0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨k, hk⟩ := hx
        obtain ⟨m, hm⟩ := hy
        refine ⟨m + k, ?_⟩
        rw [mul_inv_rev, pow_add, mul_assoc, ← mul_assoc _ y⁻¹, ← hc k y⁻¹, mul_assoc y⁻¹,
          ← mul_assoc]
        exact mul_mem hm hk
    obtain ⟨v, w, h⟩ := Chambers.exists_eq_inv_mul_prod_gen cs a
    obtain ⟨k, hk⟩ := key _ (prod_gen_mem_positiveElements w)
    refine ⟨k, ?_⟩
    rw [h, mul_inv_rev, inv_inv, ← mul_assoc]
    exact mul_mem hk (prod_gen_mem_positiveElements v)

/-! ### Divisibility by positive lifts -/

theorem artinEquiv_le_iff_mem {a b : ArtinGroup M} :
    Chambers.artinEquiv cs a ≤ Chambers.artinEquiv cs b ↔ a⁻¹ * b ∈ positiveElements M := by
  rw [Chambers.artinEquiv_le_iff, mem_positiveElements_iff]
  exact exists_congr fun ω => eq_inv_mul_iff_mul_eq.symm

omit [Finite W] in
/-- The positive lift of `w` is the class of the minimal galleries from `1` to `w`. -/
theorem artinEquiv_posLift (w : W) : Chambers.artinEquiv cs (posLift cs w) =
    Chambers.posEmb (BasedAt.minimal (⟨⟨w⟩⟩ : BasedAt (⟨1⟩ : Chambers cs))) := by
  rw [← Equiv.eq_symm_apply]
  change _ = Chambers.toArtin cs (gmk (geod _ _))
  rw [toArtin_gmk_geod, inv_one, one_mul]

omit [Finite W] in
/-- A positive element as the class of a positive gallery. -/
theorem exists_artinEquiv_eq {a : ArtinGroup M} (ha : a ∈ positiveElements M) :
    ∃ f : PosFrom (⟨1⟩ : Chambers cs), Chambers.artinEquiv cs a = Chambers.posEmb f := by
  obtain ⟨ω, rfl⟩ := mem_positiveElements_iff.1 ha
  refine ⟨Chambers.posAct ⟨⟨1⟩, 𝟙 _⟩ ω, ?_⟩
  rw [Chambers.posEmb_posAct]
  refine congrArg (Chambers.act · _) (GalFrom.ext rfl (heq_of_eq ?_))
  exact (gmk_id _).symm

theorem posEmb_le_posEmb {f g : PosFrom (⟨1⟩ : Chambers cs)} :
    Chambers.posEmb f ≤ Chambers.posEmb g ↔ f ≤ g := by
  refine exists_congr fun (u : pt f.target ⟶ pt g.target) => ?_
  exact ⟨fun h => gmk_injective ((gmk_comp f.hom u).trans h),
    fun h => (gmk_comp f.hom u).symm.trans (congrArg gmk h)⟩

/-- **The head** of a positive element `x`: there is an element `w` of the Coxeter group such that
the positive lifts that divide `x` on the left are the ones of the beginnings of `w`. -/
theorem exists_head {x : ArtinGroup M} (hx : x ∈ positiveElements M) :
    ∃ w : W, ∀ u : W, (posLift cs u)⁻¹ * x ∈ positiveElements M ↔
      cs.length u + cs.length (u⁻¹ * w) = cs.length w := by
  obtain ⟨f, hf⟩ := exists_artinEquiv_eq cs hx
  obtain ⟨⟨⟨w⟩⟩, hw⟩ := BasedAt.exists_minimal_eq (f := f ⊓ BasedAt.minimal ⊤) inf_le_right
  refine ⟨w, fun u => ?_⟩
  rw [← artinEquiv_le_iff_mem cs, artinEquiv_posLift, hf, posEmb_le_posEmb]
  have h1 : BasedAt.minimal (⟨⟨u⟩⟩ : BasedAt (⟨1⟩ : Chambers cs)) ≤ f ↔
      (⟨⟨u⟩⟩ : BasedAt (⟨1⟩ : Chambers cs)) ≤ ⟨⟨w⟩⟩ := by
    rw [← BasedAt.minimal_le_minimal, hw, le_inf_iff]
    exact (and_iff_left (BasedAt.minimal_le_minimal.2 le_top)).symm
  rw [h1, BasedAt.le_iff_btw, Gallery.Btw, Chambers.d_mk, Chambers.d_mk, Chambers.d_mk, inv_one,
    one_mul, one_mul]

omit [Finite W] in
/-- The generators that divide a positive element are the left descents of its head. -/
theorem gen_inv_mul_mem_iff {x : ArtinGroup M} {w : W}
    (hw : ∀ u : W, (posLift cs u)⁻¹ * x ∈ positiveElements M ↔
      cs.length u + cs.length (u⁻¹ * w) = cs.length w) (i : B) :
    (ArtinGroup.gen M i)⁻¹ * x ∈ positiveElements M ↔ cs.IsLeftDescent w i := by
  rw [← posLift_simple cs, hw, cs.isLeftDescent_iff, cs.length_simple, cs.inv_simple, add_comm]

/-- An element all of whose products with a simple reflection on the left are shorter is the longest
element. -/
theorem eq_longest_of_forall_isLeftDescent {w : W} (hw : ∀ i, cs.IsLeftDescent w i) :
    w = longest cs := by
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one (w := longest cs * w⁻¹) fun h1 =>
    hne (mul_inv_eq_one.1 h1).symm
  have h1 := cs.isRightDescent_iff.1 hi
  have h2 := cs.isLeftDescent_iff.1 (hw i)
  have h3 := (isLongest_longest cs).length_mul_left_add_length w⁻¹
  have h4 := (isLongest_longest cs).length_mul_left_add_length (w⁻¹ * cs.simple i)
  have h5 : cs.length (w⁻¹ * cs.simple i) = cs.length (cs.simple i * w) := by
    rw [← cs.length_inv, mul_inv_rev, inv_inv, cs.inv_simple]
  rw [mul_assoc] at h1
  rw [cs.length_inv] at h3
  omega

/-- **The half turn is the least common multiple of the generators**: a positive element that is
divisible on the left by all generators is divisible by `Δ`. -/
theorem halfTurn_inv_mul_mem_of_forall {x : ArtinGroup M} (hx : x ∈ positiveElements M)
    (h : ∀ i, (ArtinGroup.gen M i)⁻¹ * x ∈ positiveElements M) :
    (halfTurn cs)⁻¹ * x ∈ positiveElements M := by
  obtain ⟨w, hw⟩ := exists_head cs hx
  have h1 := eq_longest_of_forall_isLeftDescent cs fun i => (gen_inv_mul_mem_iff cs hw i).1 (h i)
  rw [halfTurn, hw, h1, inv_mul_cancel, cs.length_one, add_zero]

end Finite

end TopComb.ArtinGroups

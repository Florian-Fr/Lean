module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The deficiency of a free abelian group

For every finite presentation `⟨S | R⟩` of `ℤⁿ`,
`C(n, 2) + |S| ≤ |R| + n`, so the deficiency `|S| − |R|` of a finite presentation of `ℤⁿ` is at
most `n − C(n, 2)`; the presentation by the commutators `[gᵢ, gⱼ]`, `i < j`, shows that this is the
deficiency of `ℤⁿ`. This is the case `G = ℤⁿ` of Epstein's inequality
`def G ≤ rk H₁(G) − s(H₂(G))` (D. B. A. Epstein, *Finite presentations of groups and
3-manifolds*, 1961), used in §3 of arXiv:2109.11952.

The proof avoids group homology. Let `F` be the free group on `S`, `N` the normal closure of `R`
and `π : F → ℤⁿ` the quotient map. The free nilpotent group of class two on `n` letters,
`H = ℚⁿ × ℚ^{C(n,2)}` with `(x, a)(y, b) = (x + y, a + b + (xᵢ yⱼ)_{i<j})` (`Heis`), receives a
homomorphism `θ : F → H` lifting `π`. On `N` the second coordinate of `θ` is additive and
invariant under conjugation, and so is the abelianization `F → ℚ^S`. Hence the vectors
`Φ(x) = (ab x, (θ x).2)`, `x ∈ N`, span the same `ℚ`-space `W` as `Φ(R)`, of dimension at most
`|R|`. On the other hand `W` contains every unit vector of `ℚ^{C(n,2)}` (images of commutators of
lifts of basis vectors) and projects onto the kernel of `ℚ^S → ℚⁿ`, of dimension `|S| − n`.

## Main results

* `TopComb.choose_two_add_card_le_card_add`: `C(n, 2) + |S| ≤ |R| + n` for every finite
  presentation of `ℤⁿ`.
* `TopComb.deficiency_multiplicative_fin_int`: the deficiency of `ℤⁿ` is `n − C(n, 2)`.
-/

@[expose] public section

namespace TopComb

open Module

/-- The index set of the second coordinate of `Heis n`: pairs `i < j` in `Fin n`. -/
abbrev LtPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem card_ltPair (n : ℕ) : Fintype.card (LtPair n) = n.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using Fintype.card_product_filter_lt (α := Fin n)

/-- The bilinear cocycle `β(x, y)_{ij} = xᵢ yⱼ`, `i < j`, of the free class-two nilpotent group. -/
def heisCocycle {n : ℕ} (x y : Fin n → ℚ) : LtPair n → ℚ := fun p => x p.1.1 * y p.1.2

/-- The free nilpotent group of class two on `n` letters, with rational coordinates. -/
@[ext]
structure Heis (n : ℕ) where
  /-- The abelian coordinate. -/
  x : Fin n → ℚ
  /-- The central coordinate. -/
  a : LtPair n → ℚ

namespace Heis

variable {n : ℕ}

instance : Mul (Heis n) := ⟨fun g h => ⟨g.x + h.x, g.a + h.a + heisCocycle g.x h.x⟩⟩
instance : One (Heis n) := ⟨⟨0, 0⟩⟩
instance : Inv (Heis n) := ⟨fun g => ⟨-g.x, -g.a + heisCocycle g.x g.x⟩⟩

@[simp] theorem mul_x (g h : Heis n) : (g * h).x = g.x + h.x := rfl
@[simp] theorem mul_a (g h : Heis n) : (g * h).a = g.a + h.a + heisCocycle g.x h.x := rfl
@[simp] theorem one_x : (1 : Heis n).x = 0 := rfl
@[simp] theorem one_a : (1 : Heis n).a = 0 := rfl
@[simp] theorem inv_x (g : Heis n) : g⁻¹.x = -g.x := rfl
@[simp] theorem inv_a (g : Heis n) : g⁻¹.a = -g.a + heisCocycle g.x g.x := rfl

instance : Group (Heis n) where
  mul_assoc f g h := by
    ext p
    · simp only [mul_x, Pi.add_apply]; ring
    · simp only [mul_a, heisCocycle, Pi.add_apply, mul_x]; ring
  one_mul g := by
    ext p
    · simp
    · simp [heisCocycle]
  mul_one g := by
    ext p
    · simp
    · simp [heisCocycle]
  inv_mul_cancel g := by
    ext p
    · simp
    · simp only [mul_a, inv_a, inv_x, heisCocycle, Pi.add_apply, Pi.neg_apply, one_a,
        Pi.zero_apply]
      ring

/-- Elements with vanishing abelian coordinate are central. -/
theorem conj_eq_of_x_eq_zero (f g : Heis n) (hg : g.x = 0) : f * g * f⁻¹ = g := by
  ext p
  · simp [hg]
  · simp only [mul_a, inv_a, mul_x, inv_x, hg, heisCocycle, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply, add_zero]
    ring

/-- The commutator of two elements lies in the center, with central coordinate
`β(x, y) − β(y, x)`. -/
theorem comm_a (g h : Heis n) :
    (g * h * g⁻¹ * h⁻¹).a = heisCocycle g.x h.x - heisCocycle h.x g.x := by
  funext p
  simp only [mul_a, inv_a, mul_x, inv_x, heisCocycle, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

theorem comm_x (g h : Heis n) : (g * h * g⁻¹ * h⁻¹).x = 0 := by
  funext p
  simp only [mul_x, inv_x, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  ring

/-- The abelian coordinate as a homomorphism. -/
def xHom : Heis n →* Multiplicative (Fin n → ℚ) where
  toFun g := Multiplicative.ofAdd g.x
  map_one' := rfl
  map_mul' g h := by simp only [mul_x, ofAdd_add]

end Heis

section Bound

variable {α : Type*} {n : ℕ}
  (R : Finset (FreeGroup α))
  (φ : PresentedGroup (R : Set (FreeGroup α)) ≃* Multiplicative (Fin n → ℤ))

/-- The quotient map `F → ℤⁿ` of a presentation of `ℤⁿ`. -/
def presMap : FreeGroup α →* Multiplicative (Fin n → ℤ) :=
  φ.toMonoidHom.comp (PresentedGroup.mk (R : Set (FreeGroup α)))

theorem presMap_surjective : Function.Surjective (presMap R φ) := by
  intro z
  obtain ⟨y, rfl⟩ := φ.surjective z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨x, rfl⟩

theorem presMap_eq_one_iff (x : FreeGroup α) :
    presMap R φ x = 1 ↔ x ∈ Subgroup.normalClosure (R : Set (FreeGroup α)) := by
  simp only [presMap, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    map_eq_one_iff _ φ.injective]
  exact QuotientGroup.eq_one_iff x

/-- The rational vector of `π(x) ∈ ℤⁿ`. -/
def presVec (x : FreeGroup α) : Fin n → ℚ :=
  fun i => ((Multiplicative.toAdd (presMap R φ x) i : ℤ) : ℚ)

theorem presVec_one : presVec R φ 1 = 0 := by
  funext i; simp [presVec]

theorem presVec_mul (x y : FreeGroup α) :
    presVec R φ (x * y) = presVec R φ x + presVec R φ y := by
  funext i; simp [presVec]

theorem presVec_inv (x : FreeGroup α) : presVec R φ x⁻¹ = -presVec R φ x := by
  funext i; simp [presVec]

/-- The lift `θ : F → H` of `π`. -/
def heisLift : FreeGroup α →* Heis n :=
  FreeGroup.lift fun s => ⟨presVec R φ (FreeGroup.of s), 0⟩

theorem heisLift_x (x : FreeGroup α) : (heisLift R φ x).x = presVec R φ x := by
  induction x using FreeGroup.induction_on with
  | one => simp [presVec_one]
  | of s => simp [heisLift]
  | inv_of s h => rw [map_inv, Heis.inv_x, h, presVec_inv]
  | mul x y hx hy => rw [map_mul, Heis.mul_x, hx, hy, presVec_mul]

theorem presVec_eq_zero_of_mem {x : FreeGroup α}
    (hx : x ∈ Subgroup.normalClosure (R : Set (FreeGroup α))) : presVec R φ x = 0 := by
  rw [← presMap_eq_one_iff R φ] at hx
  funext i
  simp [presVec, hx]

variable [DecidableEq α]

/-- The abelianization `F → ℚ^S`. -/
def abVec : FreeGroup α →* Multiplicative (α → ℚ) :=
  FreeGroup.lift fun s => Multiplicative.ofAdd (Pi.single s 1)

/-- The map `Φ = (ab, θ.2)`, additive on the normal closure of the relators. -/
def relVec (x : FreeGroup α) : (α → ℚ) × (LtPair n → ℚ) :=
  (Multiplicative.toAdd (abVec x), (heisLift R φ x).a)

theorem relVec_mul {x y : FreeGroup α} (hx : presVec R φ x = 0) :
    relVec R φ (x * y) = relVec R φ x + relVec R φ y := by
  have hx' : (heisLift R φ x).x = 0 := by rw [heisLift_x, hx]
  refine Prod.ext ?_ ?_
  · simp [relVec]
  · funext p
    simp [relVec, hx', heisCocycle]

theorem relVec_inv {x : FreeGroup α} (hx : presVec R φ x = 0) :
    relVec R φ x⁻¹ = -relVec R φ x := by
  have hx' : (heisLift R φ x).x = 0 := by rw [heisLift_x, hx]
  refine Prod.ext ?_ ?_
  · simp [relVec]
  · funext p
    simp [relVec, hx', heisCocycle]

theorem relVec_conj (f : FreeGroup α) {x : FreeGroup α} (hx : presVec R φ x = 0) :
    relVec R φ (f * x * f⁻¹) = relVec R φ x := by
  have hx' : (heisLift R φ x).x = 0 := by rw [heisLift_x, hx]
  refine Prod.ext ?_ ?_
  · simp [relVec]
  · simp only [relVec, map_mul, map_inv, Heis.conj_eq_of_x_eq_zero _ _ hx']

omit [DecidableEq α] in
/-- The unit vector at `p = (i, j)` is `β(eᵢ, eⱼ) − β(eⱼ, eᵢ)`. -/
theorem single_eq_heisCocycle_sub (p q : LtPair n) :
    (Pi.single p (1 : ℚ) : LtPair n → ℚ) q =
      heisCocycle (Pi.single p.1.1 1) (Pi.single p.1.2 1) q -
      heisCocycle (Pi.single p.1.2 1) (Pi.single p.1.1 1) q := by
  have h0 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
    lt_asymm q.2 (by rw [a, b]; exact p.2)
  simp only [heisCocycle]
  by_cases hqp : q = p
  · subst hqp
    have : q.1.1 ≠ q.1.2 := ne_of_lt q.2
    simp [this]
  · have h1 : (Pi.single p.1.1 (1 : ℚ) : Fin n → ℚ) q.1.1 *
        (Pi.single p.1.2 (1 : ℚ) : Fin n → ℚ) q.1.2 = 0 := by
      by_cases ha : q.1.1 = p.1.1
      · have hb : q.1.2 ≠ p.1.2 := fun hb => hqp (Subtype.ext (Prod.ext ha hb))
        simp [Pi.single_apply, hb]
      · simp [Pi.single_apply, ha]
    have h2 : (Pi.single p.1.2 (1 : ℚ) : Fin n → ℚ) q.1.1 *
        (Pi.single p.1.1 (1 : ℚ) : Fin n → ℚ) q.1.2 = 0 := by
      by_cases ha : q.1.1 = p.1.2
      · have hb : q.1.2 ≠ p.1.1 := fun hb => h0 ⟨ha, hb⟩
        simp [Pi.single_apply, hb]
      · simp [Pi.single_apply, ha]
    rw [h1, h2, sub_zero]
    simp [hqp]

/-- The span `W` of `Φ(R)`. -/
noncomputable def relSpan : Submodule ℚ ((α → ℚ) × (LtPair n → ℚ)) :=
  Submodule.span ℚ (relVec R φ '' (R : Set (FreeGroup α)))

theorem relVec_mem_relSpan {x : FreeGroup α}
    (hx : x ∈ Subgroup.normalClosure (R : Set (FreeGroup α))) :
    relVec R φ x ∈ relSpan R φ := by
  have hN : ∀ y ∈ Subgroup.closure (Group.conjugatesOfSet (R : Set (FreeGroup α))),
      presVec R φ y = 0 := fun y hy => presVec_eq_zero_of_mem R φ hy
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, hr, hry⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨c, rfl⟩ := isConj_iff.mp hry
    rw [relVec_conj R φ c (presVec_eq_zero_of_mem R φ (Subgroup.subset_normalClosure hr))]
    exact Submodule.subset_span ⟨r, hr, rfl⟩
  | one =>
    have : relVec R φ 1 = 0 := by
      refine Prod.ext ?_ ?_ <;> simp [relVec]
    rw [this]
    exact Submodule.zero_mem _
  | mul y z hy hz ihy ihz =>
    rw [relVec_mul R φ (hN y hy)]
    exact Submodule.add_mem _ ihy ihz
  | inv y hy ihy =>
    rw [relVec_inv R φ (hN y hy)]
    exact Submodule.neg_mem _ ihy

theorem finrank_relSpan_le : finrank ℚ (relSpan R φ) ≤ R.card := by
  classical
  have h : relVec R φ '' (R : Set (FreeGroup α)) = ((R.image (relVec R φ) : Finset _) : Set _) := by
    simp
  rw [relSpan, h]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- The word `∏ᵢ fᵢ^{zᵢ}`. -/
def prodPow (f : Fin n → FreeGroup α) (z : Fin n → ℤ) : FreeGroup α :=
  (List.ofFn fun i => f i ^ z i).prod

omit [DecidableEq α] in
theorem presMap_prodPow (f : Fin n → FreeGroup α)
    (hf : ∀ i, presMap R φ (f i) = Multiplicative.ofAdd (Pi.single i 1)) (z : Fin n → ℤ) :
    presMap R φ (prodPow f z) = Multiplicative.ofAdd z := by
  rw [prodPow, map_list_prod, List.map_ofFn, List.prod_ofFn]
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  simp only [Function.comp_apply, map_zpow, hf, toAdd_zpow, toAdd_ofAdd]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem abVec_prodPow (f : Fin n → FreeGroup α) (z : Fin n → ℤ) :
    Multiplicative.toAdd (abVec (prodPow f z)) =
      ∑ i, (z i : ℚ) • Multiplicative.toAdd (abVec (f i)) := by
  rw [prodPow, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
  simp only [Function.comp_apply, map_zpow, toAdd_zpow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ]

/-- The linear map `M : ℚ^S → ℚⁿ` induced by a presentation of `ℤⁿ`: it is onto, and the span `W`
of the images of the relators contains `ker M × ℚ^{C(n, 2)}`. -/
theorem exists_presLin [Fintype α] (R : Finset (FreeGroup α))
    (φ : PresentedGroup (R : Set (FreeGroup α)) ≃* Multiplicative (Fin n → ℤ)) :
    ∃ M : (α → ℚ) →ₗ[ℚ] (Fin n → ℚ),
      (∀ g, M (Multiplicative.toAdd (abVec g)) = presVec R φ g) ∧ LinearMap.range M = ⊤ ∧
      (LinearMap.ker M).prod ⊤ ≤ relSpan R φ := by
  classical
  -- lifts of the basis vectors
  choose f hf using fun i : Fin n => presMap_surjective R φ (Multiplicative.ofAdd (Pi.single i 1))
  have hfv : ∀ i, presVec R φ (f i) = Pi.single i 1 := by
    intro i; funext j
    simp only [presVec, hf, toAdd_ofAdd]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  -- the central unit vectors lie in `W`
  have hcentral : ∀ p : LtPair n, ((0 : α → ℚ), (Pi.single p (1 : ℚ))) ∈ relSpan R φ := by
    intro p
    have hxN : f p.1.1 * f p.1.2 * (f p.1.1)⁻¹ * (f p.1.2)⁻¹ ∈
        Subgroup.normalClosure (R : Set (FreeGroup α)) := by
      rw [← presMap_eq_one_iff R φ]
      simp only [map_mul, map_inv]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm]
    convert relVec_mem_relSpan R φ hxN using 1
    refine Prod.ext ?_ ?_
    · simp only [relVec, map_mul, map_inv, toAdd_mul, toAdd_inv]
      abel
    · simp only [relVec]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, Heis.comm_a, heisLift_x, heisLift_x, hfv,
        hfv]
      funext q
      exact single_eq_heisCocycle_sub p q
  have hcentral' : ∀ c : LtPair n → ℚ, ((0 : α → ℚ), c) ∈ relSpan R φ := by
    intro c
    have : ((0 : α → ℚ), c) = ∑ p, c p • ((0 : α → ℚ), (Pi.single p (1 : ℚ))) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_sum, Prod.smul_snd]
        funext q
        simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hcentral p)
  -- the linear map `M : ℚ^S → ℚⁿ` induced by `π`
  let M : (α → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    ∑ s : α, (LinearMap.proj s : (α → ℚ) →ₗ[ℚ] ℚ).smulRight (presVec R φ (FreeGroup.of s))
  have hM : ∀ v, M v = ∑ s, v s • presVec R φ (FreeGroup.of s) := by
    intro v; simp [M, LinearMap.sum_apply]
  have hMab : ∀ g, M (Multiplicative.toAdd (abVec g)) = presVec R φ g := by
    intro g
    induction g using FreeGroup.induction_on with
    | one => simp [presVec_one]
    | of s =>
      rw [hM]
      simp [abVec, Pi.single_apply]
    | inv_of s h => rw [map_inv, toAdd_inv, map_neg, h, presVec_inv]
    | mul x y hx hy => rw [map_mul, toAdd_mul, map_add, hx, hy, presVec_mul]
  have hMtop : LinearMap.range M = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    rw [pi_eq_sum_univ y]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine ⟨_, (hMab (f i)).trans ((hfv i).trans ?_)⟩
    funext j
    simp [Pi.single_apply, eq_comm]
  -- the kernel of `M`, times the central part, lies in `W`
  have hker : (LinearMap.ker M).prod ⊤ ≤ relSpan R φ := by
    rintro ⟨v, c⟩ ⟨hv, -⟩
    have hv : M v = 0 := hv
    let z : α → Fin n → ℤ := fun s => Multiplicative.toAdd (presMap R φ (FreeGroup.of s))
    let u : α → FreeGroup α := fun s => FreeGroup.of s * (prodPow f (z s))⁻¹
    have huN : ∀ s, u s ∈ Subgroup.normalClosure (R : Set (FreeGroup α)) := by
      intro s
      rw [← presMap_eq_one_iff R φ]
      simp only [u, map_mul, map_inv, presMap_prodPow R φ f hf, z, ofAdd_toAdd, mul_inv_cancel]
    have hsum : ∑ s, v s • relVec R φ (u s) ∈ relSpan R φ :=
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (relVec_mem_relSpan R φ (huN s))
    have hfst : (∑ s, v s • relVec R φ (u s)).1 = v := by
      have hu : ∀ s, (relVec R φ (u s)).1 = Pi.single s 1 -
          ∑ i, ((z s i : ℤ) : ℚ) • Multiplicative.toAdd (abVec (f i)) := by
        intro s
        simp only [relVec, u, map_mul, map_inv, toAdd_mul, toAdd_inv, abVec_prodPow]
        simp [abVec, sub_eq_add_neg]
      simp only [Prod.fst_sum, Prod.smul_fst, hu, smul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ s, v s • (Pi.single s (1 : ℚ) : α → ℚ) = v := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      have h2 : ∑ s, v s • ∑ i, ((z s i : ℤ) : ℚ) • Multiplicative.toAdd (abVec (f i)) = 0 := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have : ∀ i, ∑ s, (v s * (z s i : ℚ)) = M v i := by
          intro i; rw [hM]; simp [Finset.sum_apply, presVec, z]
        simp only [← Finset.sum_smul, this, hv, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      rw [h1, h2, sub_zero]
    have hmem : (v, (∑ s, v s • relVec R φ (u s)).2) ∈ relSpan R φ := by
      convert hsum using 1
      exact Prod.ext hfst.symm rfl
    have : (v, c) = (v, (∑ s, v s • relVec R φ (u s)).2) +
        ((0 : α → ℚ), c - (∑ s, v s • relVec R φ (u s)).2) := by
      simp
    rw [this]
    exact Submodule.add_mem _ hmem (hcentral' _)
  exact ⟨M, hMab, hMtop, hker⟩

/-- **Epstein's bound for `ℤⁿ`.** A finite presentation `⟨S | R⟩` of `ℤⁿ` has
`C(n, 2) + |S| ≤ |R| + n`; equivalently, its deficiency `|S| − |R|` is at most `n − C(n, 2)`.
Used before Proposition 3.5 of arXiv:2109.11952. -/
theorem choose_two_add_card_le_card_add [Fintype α] (R : Finset (FreeGroup α))
    (φ : PresentedGroup (R : Set (FreeGroup α)) ≃* Multiplicative (Fin n → ℤ)) :
    n.choose 2 + Fintype.card α ≤ R.card + n := by
  classical
  obtain ⟨M, -, hMtop, hker⟩ := exists_presLin R φ
  -- dimension count
  have hrank := LinearMap.finrank_range_add_finrank_ker M
  rw [hMtop, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hrank
  have hprod : finrank ℚ ((LinearMap.ker M).prod (⊤ : Submodule ℚ (LtPair n → ℚ))) =
      finrank ℚ (LinearMap.ker M) + n.choose 2 := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top,
      Module.finrank_fintype_fun_eq_card, card_ltPair]
  have h1 := Submodule.finrank_mono hker
  have h2 := finrank_relSpan_le R φ
  omega

/-- A finite presentation `⟨S | R⟩` of `ℤⁿ` has at least `n` generators. -/
theorem le_card [Fintype α] (R : Finset (FreeGroup α))
    (φ : PresentedGroup (R : Set (FreeGroup α)) ≃* Multiplicative (Fin n → ℤ)) :
    n ≤ Fintype.card α := by
  classical
  obtain ⟨M, -, hMtop, -⟩ := exists_presLin R φ
  have := LinearMap.finrank_range_le M
  rwa [hMtop, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at this

end Bound

section Standard

/-- A group generated by `n` pairwise commuting elements, with a homomorphism to `ℤⁿ` taking them
to the standard basis, is isomorphic to `ℤⁿ` through that homomorphism. -/
theorem bijective_of_commute_of_closure_eq_top {G : Type*} [Group G] {n : ℕ} (g : Fin n → G)
    (hcomm : ∀ i j, Commute (g i) (g j)) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (ψ : G →* Multiplicative (Fin n → ℤ))
    (hψ : ∀ i, ψ (g i) = Multiplicative.ofAdd (Pi.single i 1)) : Function.Bijective ψ := by
  -- `G` is commutative
  have hc1 : ∀ x : G, ∀ j, Commute x (g j) := by
    intro x j
    have hx : x ∈ Subgroup.closure (Set.range g) := hgen ▸ Subgroup.mem_top x
    have hle : Subgroup.closure (Set.range g) ≤ Subgroup.centralizer {g j} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact hcomm i j
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle hx)
  have hc : ∀ x y : G, x * y = y * x := by
    intro x y
    have hy : y ∈ Subgroup.closure (Set.range g) := hgen ▸ Subgroup.mem_top y
    have hle : Subgroup.closure (Set.range g) ≤ Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact (hc1 x j).symm
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hy)).eq.symm
  let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
  let σ : Multiplicative (Fin n → ℤ) →* G :=
    { toFun := fun z => ∏ i, g i ^ (Multiplicative.toAdd z i)
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add]
        exact Finset.prod_mul_distrib }
  have hσψ : σ.comp ψ = MonoidHom.id G := by
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro _ ⟨i, rfl⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.id_apply, hψ]
    simp only [σ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hψσ : ∀ z, ψ (σ z) = z := by
    intro z
    simp only [σ, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_zpow, hψ]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun x y hxy => ?_, fun z => ⟨σ z, hψσ z⟩⟩
  have := congrArg σ hxy
  rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hσψ] at this

/-- The commutator relators `[gᵢ, gⱼ] = gᵢ gⱼ gᵢ⁻¹ gⱼ⁻¹`, `i < j`, of the standard presentation
of `ℤⁿ`. -/
def commRels (n : ℕ) : Finset (FreeGroup (Fin n)) :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image fun p =>
    FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹

theorem card_commRels_le (n : ℕ) : (commRels n).card ≤ n.choose 2 := by
  refine Finset.card_image_le.trans ?_
  simpa using (Fintype.card_product_filter_lt (α := Fin n)).le

/-- The standard presentation `⟨g₁, …, gₙ | [gᵢ, gⱼ], i < j⟩` of `ℤⁿ`. -/
noncomputable def commRelsEquiv (n : ℕ) :
    PresentedGroup (commRels n : Set (FreeGroup (Fin n))) ≃* Multiplicative (Fin n → ℤ) := by
  classical
  let f : Fin n → Multiplicative (Fin n → ℤ) := fun i => Multiplicative.ofAdd (Pi.single i 1)
  have hrel : ∀ r ∈ (commRels n : Set (FreeGroup (Fin n))), FreeGroup.lift f r = 1 := by
    intro r hr
    simp only [commRels, Finset.coe_image, Set.mem_image] at hr
    obtain ⟨p, -, rfl⟩ := hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm]
  let ψ := PresentedGroup.toGroup hrel
  have hcomm : ∀ i j : Fin n,
      Commute (PresentedGroup.of (rels := (commRels n : Set (FreeGroup (Fin n)))) i)
        (PresentedGroup.of j) := by
    have key : ∀ i j : Fin n, i < j →
        Commute (PresentedGroup.of (rels := (commRels n : Set (FreeGroup (Fin n)))) i)
          (PresentedGroup.of j) := by
      intro i j hij
      have hmem : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈
          (commRels n : Set (FreeGroup (Fin n))) := by
        simp only [commRels, Finset.coe_image, Finset.coe_filter, Set.mem_image]
        exact ⟨(i, j), by simpa using hij, rfl⟩
      have h1 := PresentedGroup.one_of_mem hmem
      simp only [map_mul, map_inv] at h1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      exact h1
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact key i j h
    · exact Commute.refl _
    · exact (key j i h).symm
  have hψ : ∀ i, ψ (PresentedGroup.of i) = Multiplicative.ofAdd (Pi.single i 1) := fun i =>
    PresentedGroup.toGroup.of hrel
  exact MulEquiv.ofBijective ψ
    (bijective_of_commute_of_closure_eq_top _ hcomm (PresentedGroup.closure_range_of _) ψ hψ)

/-- The deficiency `max (|S| − |R|)` of a group over its finite presentations `⟨S | R⟩` (generators
indexed by `Fin k`). -/
noncomputable def deficiency (G : Type*) [Group G] : ℤ :=
  sSup {d : ℤ | ∃ (k : ℕ) (R : Finset (FreeGroup (Fin k))),
    Nonempty (PresentedGroup (R : Set (FreeGroup (Fin k))) ≃* G) ∧ d = k - R.card}

/-- **The deficiency of `ℤⁿ` is `n − C(n, 2)`** (stated before Proposition 3.5 of
arXiv:2109.11952, from Epstein's inequality). -/
theorem deficiency_multiplicative_fin_int (n : ℕ) :
    deficiency (Multiplicative (Fin n → ℤ)) = n - n.choose 2 := by
  classical
  have hdef : IsGreatest {d : ℤ | ∃ (k : ℕ) (R : Finset (FreeGroup (Fin k))),
      Nonempty (PresentedGroup (R : Set (FreeGroup (Fin k))) ≃* Multiplicative (Fin n → ℤ)) ∧
        d = k - R.card} (n - n.choose 2) := by
    refine ⟨?_, ?_⟩
    · refine ⟨n, commRels n, ⟨commRelsEquiv n⟩, ?_⟩
      -- the standard presentation has exactly `C(n, 2)` relators, by the bound itself
      have h1 := card_commRels_le n
      have h2 := choose_two_add_card_le_card_add (commRels n) (commRelsEquiv n)
      simp only [Fintype.card_fin] at h2
      omega
    · rintro d ⟨k, R, ⟨φ⟩, rfl⟩
      have := choose_two_add_card_le_card_add R φ
      simp only [Fintype.card_fin] at this
      omega
  exact hdef.csSup_eq

end Standard

end TopComb

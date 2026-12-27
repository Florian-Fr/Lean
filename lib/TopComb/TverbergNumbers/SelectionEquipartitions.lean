module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Labelings with parts of equal size

Let `α` be a finite set with `q |κ|` elements. An *equipartition* is a map `π : α → κ` all of whose
fibers have `q` elements.

* `card_equipartitions_mul_le`: the number of equipartitions times `(q!) ^ |κ|` is at most
  `(q |κ|)!`;
* `factorial_mul_le`: `(q p)! ≤ q ^ (q p) (p!) ^ q`;
* `exists_equipartition_extending`: a map on a part of `α` with fibers of at most `q` elements
  extends to an equipartition;
* `card_filter_forall_fiber`: for an equipartition `π`, the number of maps `u : α → X` such that the
  image of every fiber of `π` has a property;
* `card_mul_choose_le`: a comparison of the number of maps `Fin q → X` whose image has a monotone
  property with the number of `q`-element subsets with this property.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset Classical

variable {α κ X : Type*} [Fintype α] [Fintype κ] [Fintype X] {q : ℕ}

/-- All fibers of `π` have `q` elements. -/
def IsEquipartition (q : ℕ) (π : α → κ) : Prop := ∀ i, (univ.filter fun a => π a = i).card = q

omit [Fintype κ] in
/-- An equipartition is the first projection for an identification of `α` with `κ × Fin q`. -/
theorem IsEquipartition.exists_equiv {π : α → κ} (h : IsEquipartition q π) :
    ∃ e : α ≃ κ × Fin q, ∀ a, (e a).1 = π a := by
  have hc (i : κ) : Fintype.card {a // π a = i} = q := by
    rw [Fintype.card_subtype]
    exact h i
  let e : (Σ i, {a // π a = i}) ≃ κ × Fin q :=
    (Equiv.sigmaCongrRight fun i => Fintype.equivFinOfCardEq (hc i)).trans
      (Equiv.sigmaEquivProd κ (Fin q))
  exact ⟨(Equiv.sigmaFiberEquiv π).symm.trans e, fun a => rfl⟩

theorem card_equipartitions_mul_le (hα : Fintype.card α = q * Fintype.card κ) :
    (univ.filter fun π : α → κ => IsEquipartition q π).card * q.factorial ^ Fintype.card κ ≤
      (q * Fintype.card κ).factorial := by
  have hcard : Fintype.card α = Fintype.card (κ × Fin q) := by
    rw [hα, Fintype.card_prod, Fintype.card_fin, mul_comm]
  let E := Fintype.equivOfCardEq hcard
  have hex : ∀ π ∈ univ.filter fun π : α → κ => IsEquipartition q π,
      ∃ e : α ≃ κ × Fin q, ∀ a, (e a).1 = π a := fun π hπ =>
    IsEquipartition.exists_equiv (mem_filter.mp hπ).2
  have : Nonempty (α ≃ κ × Fin q) := ⟨E⟩
  choose! e he using hex
  have hperm : (univ : Finset (κ → Equiv.Perm (Fin q))).card = q.factorial ^ Fintype.card κ := by
    rw [card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  rw [← hperm, ← hα, ← Fintype.card_equiv E, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun t => (e t.1).trans (Equiv.prodShear (Equiv.refl κ) t.2))
    (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  rintro ⟨π, σ⟩ h ⟨π', σ'⟩ h' heq
  have hπ := (mem_product.mp (mem_coe.mp h)).1
  have hπ' := (mem_product.mp (mem_coe.mp h')).1
  have h1 (a : α) : ((e π a).1, σ (e π a).1 (e π a).2) = ((e π' a).1, σ' (e π' a).1 (e π' a).2) :=
    Equiv.congr_fun heq a
  have h2 : π = π' := funext fun a => by
    rw [← he π hπ a, ← he π' hπ' a]
    exact (Prod.mk.inj (h1 a)).1
  subst h2
  refine Prod.ext rfl (funext fun i => Equiv.ext fun j => ?_)
  have h3 := congrArg Prod.snd (h1 ((e π).symm (i, j)))
  simpa using h3

theorem factorial_add_le (a q : ℕ) : (a + q).factorial ≤ a.factorial * (a + q) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc (a + (q + 1)).factorial = (a + q + 1) * (a + q).factorial := Nat.factorial_succ _
      _ ≤ (a + q + 1) * (a.factorial * (a + q) ^ q) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + q + 1) * (a.factorial * (a + q + 1) ^ q) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) q))
      _ = a.factorial * (a + (q + 1)) ^ (q + 1) := by
        rw [show a + (q + 1) = a + q + 1 from rfl, pow_succ]
        ring

theorem factorial_mul_le (q p : ℕ) :
    (q * p).factorial ≤ q ^ (q * p) * p.factorial ^ q := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc (q * (p + 1)).factorial = (q * p + q).factorial := by rw [Nat.mul_succ]
      _ ≤ (q * p).factorial * (q * p + q) ^ q := factorial_add_le _ _
      _ ≤ (q ^ (q * p) * p.factorial ^ q) * (q * p + q) ^ q := Nat.mul_le_mul_right _ ih
      _ = q ^ (q * (p + 1)) * (p + 1).factorial ^ q := by
        rw [Nat.factorial_succ, show q * p + q = q * (p + 1) by ring, mul_pow q (p + 1),
          mul_pow (p + 1), show q * (p + 1) = q * p + q by ring, pow_add]
        ring

/-- A map with fibers of at most `q` elements extends to an equipartition. -/
theorem exists_equipartition_extending {β : Type*} [Fintype β] (s : α → κ)
    (hs : ∀ i, (univ.filter fun a => s a = i).card ≤ q)
    (hcard : Fintype.card α + Fintype.card β = q * Fintype.card κ) :
    ∃ π : α ⊕ β → κ, IsEquipartition q π ∧ ∀ a, π (Sum.inl a) = s a := by
  let k (i : κ) : ℕ := q - (univ.filter fun a => s a = i).card
  have hsum : ∑ i, (univ.filter fun a => s a = i).card = Fintype.card α := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := s) fun _ _ => mem_coe.mpr (mem_univ _)).symm
  have hk : Fintype.card β = Fintype.card (Σ i, Fin (k i)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, k]
    have h : ∑ i, (q - (univ.filter fun a => s a = i).card) +
        ∑ i, (univ.filter fun a => s a = i).card = q * Fintype.card κ := by
      rw [← sum_add_distrib, sum_congr rfl fun i _ => Nat.sub_add_cancel (hs i), sum_const,
        card_univ, smul_eq_mul, mul_comm]
    omega
  let e := Fintype.equivOfCardEq hk
  refine ⟨Sum.elim s fun b => (e b).1, fun i => ?_, fun a => rfl⟩
  have h1 : (univ.filter fun x : α ⊕ β => Sum.elim s (fun b => (e b).1) x = i) =
      (univ.filter fun a => s a = i).disjSum (univ.filter fun b => (e b).1 = i) := by
    ext x
    cases x <;> simp
  have h2 : (univ.filter fun b => (e b).1 = i).card = k i := by
    rw [← Fintype.card_subtype]
    have : Fintype.card {b // (e b).1 = i} = Fintype.card (Fin (k i)) :=
      Fintype.card_congr ((e.subtypeEquiv (q := fun x => x.1 = i) fun b => Iff.rfl).trans
        (Equiv.sigmaSubtype i))
    rw [this, Fintype.card_fin]
  rw [h1, card_disjSum, h2]
  exact Nat.add_sub_cancel' (hs i)

/-- The number of maps `u : α → X` such that the images of all fibers of an equipartition have the
property `g`. -/
theorem card_filter_forall_fiber {π : α → κ} (h : IsEquipartition q π) (g : Finset X → Prop) :
    (univ.filter fun u : α → X => ∀ i, g ((univ.filter fun a => π a = i).image u)).card =
      (univ.filter fun v : Fin q → X => g (univ.image v)).card ^ Fintype.card κ := by
  obtain ⟨e, he⟩ := h.exists_equiv
  have hcard : (univ.filter fun v : Fin q → X => g (univ.image v)).card ^ Fintype.card κ =
      (Fintype.piFinset fun _ : κ => univ.filter fun v : Fin q → X => g (univ.image v)).card := by
    rw [Fintype.card_piFinset, prod_const, card_univ]
  rw [hcard]
  refine card_bij' (fun u _ i j => u (e.symm (i, j))) (fun U _ a => U (e a).1 (e a).2) ?_ ?_ ?_ ?_
  · intro u hu
    refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, ?_⟩
    convert (mem_filter.mp hu).2 i using 1
    ext x
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, by rw [← he, Equiv.apply_symm_apply], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(e a).2, ?_⟩
      rw [← ha, ← he, Prod.mk.eta, Equiv.symm_apply_apply]
  · intro U hU
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    convert (mem_filter.mp (Fintype.mem_piFinset.mp hU i)).2 using 1
    ext x
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(e a).2, by rw [← ha, ← he]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm (i, j), by rw [← he, Equiv.apply_symm_apply], by
        rw [Equiv.apply_symm_apply]⟩
  · intro u _
    funext a
    change u (e.symm ((e a).1, (e a).2)) = u a
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  · intro U _
    funext i j
    change U (e (e.symm (i, j))).1 (e (e.symm (i, j))).2 = U i j
    rw [Equiv.apply_symm_apply]

/-! ### Maps and subsets -/

/-- Two subsets with the same number of elements are exchanged by a permutation. -/
theorem exists_perm_image_eq {S S' : Finset X} (h : S.card = S'.card) :
    ∃ σ : Equiv.Perm X, S.map σ.toEmbedding = S' := by
  let e : {x // x ∈ S} ≃ {x // x ∈ S'} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact e.extendSubtype_mem x hx

/-- **Maps and subsets.** If `g` is a monotone property of subsets of `X`, then the fraction of the
maps `Fin q → X` whose image has the property `g` is at most the fraction of the `q`-element subsets
with the property `g`. -/
theorem card_mul_choose_le (hq : q ≤ Fintype.card X) {g : Finset X → Prop}
    (hg : ∀ S T, S ⊆ T → g S → g T) :
    (univ.filter fun v : Fin q → X => g (univ.image v)).card * (Fintype.card X).choose q ≤
      ((powersetCard q univ).filter g).card * Fintype.card X ^ q := by
  set Q : Finset (Finset X) := powersetCard q univ
  -- the number of sets of `Q` that contain `T`
  let c (T : Finset X) : ℝ := ((Q.filter fun S => T ⊆ S).card : ℝ)
  have hc (v : Fin q → X) : 0 < c (univ.image v) := by
    have hle : (univ.image v).card ≤ q := card_image_le.trans_eq (by simp)
    obtain ⟨S, hS, -, hScard⟩ := exists_subsuperset_card_eq (subset_univ (univ.image v)) hle
      (by rwa [card_univ])
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨S, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hScard⟩, hS⟩⟩)
  have hcperm (σ : Equiv.Perm X) (T : Finset X) : c (T.map σ.toEmbedding) = c T := by
    refine congrArg Nat.cast (Eq.symm ?_)
    refine card_bij' (fun S _ => S.map σ.toEmbedding) (fun S _ => S.map σ.symm.toEmbedding)
      ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨h1, h2⟩ := mem_filter.mp hS
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, map_subset_map.mpr h2⟩
      rw [card_map, (mem_powersetCard.mp h1).2]
    · intro S hS
      obtain ⟨h1, h2⟩ := mem_filter.mp hS
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, fun x hx => ?_⟩
      · rw [card_map, (mem_powersetCard.mp h1).2]
      · exact mem_map.mpr ⟨σ x, h2 (mem_map_of_mem _ hx), by simp⟩
    · intro S _
      ext x
      simp
    · intro S _
      ext x
      simp
  let W (S : Finset X) : ℝ := ∑ v : Fin q → X, if univ.image v ⊆ S then (c (univ.image v))⁻¹ else 0
  have hWperm (σ : Equiv.Perm X) (S : Finset X) : W (S.map σ.toEmbedding) = W S := by
    refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) σ) _ _ fun v => ?_).symm
    have h : univ.image ((Equiv.arrowCongr (Equiv.refl (Fin q)) σ) v) =
        (univ.image v).map σ.toEmbedding := by
      ext x
      simp [Equiv.eq_symm_apply]
    simp only [h, hcperm, map_subset_map]
  have hdouble (g' : Finset X → Prop) (hg' : ∀ S T, S ⊆ T → g' S → g' T) :
      ((univ.filter fun v : Fin q → X => g' (univ.image v)).card : ℝ) ≤
        ∑ S ∈ Q.filter g', W S := by
    have h1 : ((univ.filter fun v : Fin q → X => g' (univ.image v)).card : ℝ) =
        ∑ v : Fin q → X, if g' (univ.image v) then (1 : ℝ) else 0 := by simp
    rw [h1, sum_comm]
    refine sum_le_sum fun v _ => ?_
    split_ifs with hv
    · rw [← sum_filter, sum_const, filter_filter, nsmul_eq_mul]
      have h2 : (Q.filter fun S => g' S ∧ univ.image v ⊆ S) = Q.filter fun S => univ.image v ⊆ S :=
        filter_congr fun S _ => ⟨And.right, fun h => ⟨hg' _ _ h hv, h⟩⟩
      rw [h2]
      exact (mul_inv_cancel₀ (hc v).ne').ge
    · exact sum_nonneg fun S _ => by
        split_ifs
        · exact (inv_pos.mpr (hc v)).le
        · exact le_rfl
  obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (n := q) (s := (univ : Finset X))
    (by rwa [card_univ])
  have hW : ∀ S ∈ Q, W S = W S₀ := fun S hS => by
    obtain ⟨σ, rfl⟩ := exists_perm_image_eq (S := S₀) (S' := S)
      (hS₀.trans (mem_powersetCard.mp hS).2.symm)
    exact hWperm σ S₀
  have hQ : Q.card = (Fintype.card X).choose q := by rw [card_powersetCard, card_univ]
  -- the total number of maps
  have htotal : ((Fintype.card X).choose q : ℝ) * W S₀ = (Fintype.card X : ℝ) ^ q := by
    have h1 : ∑ S ∈ Q, W S = ∑ v : Fin q → X, (1 : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (hc v).ne'
    rw [sum_congr rfl hW, sum_const, hQ, nsmul_eq_mul] at h1
    rw [h1]
    simp
  have h2 := hdouble g hg
  rw [sum_congr rfl fun S hS => hW S (mem_filter.mp hS).1, sum_const, nsmul_eq_mul] at h2
  have h3 : ((univ.filter fun v : Fin q → X => g (univ.image v)).card : ℝ) *
      (Fintype.card X).choose q ≤ (Q.filter g).card * (Fintype.card X : ℝ) ^ q := by
    calc _ ≤ ((Q.filter g).card * W S₀) * (Fintype.card X).choose q := by gcongr
      _ = _ := by rw [← htotal]; ring
  exact_mod_cast h3

end TopComb.TverbergNumbers

module

public import TauCeti.Combinatorics.NoncrossingPartition.Catalan
public import TauCeti.Order.Partition.FormPerm
public import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
public import TopComb.Combinatorics.PartitionLattice
import TauCeti.Combinatorics.NoncrossingPartition.FormPerm
import TauCeti.Combinatorics.NoncrossingPartition.Geodesic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# The absolute order of the symmetric group and noncrossing partitions

The absolute length `ℓ σ` of a permutation `σ` of a finite set `α` is the number of elements of `α`
minus the number of cycles of `σ`; it is the least number of transpositions with product `σ`. The
absolute order is given by `σ ≤ τ` if `ℓ σ + ℓ (σ⁻¹ * τ) = ℓ τ`.

* `TopComb.isLeast_absoluteLength`: the characterization of the length by transpositions.
* `TopComb.AbsoluteOrder α`: the group `Equiv.Perm α` as a poset with the absolute order; the
  identity is the least element.
* `TopComb.AbsoluteOrder.sameCycle_of_le`: if `σ ≤ τ`, every cycle of `σ` is contained in a cycle of
  `τ`.
* `TopComb.AbsoluteOrder.noncrossingPartitionOrderIso`: **the interval `[1, c]` of the absolute
  order of the symmetric group, for the long cycle `c = (0 1 … n-1)`, is isomorphic to the
  lattice of the noncrossing partitions of `n` elements** (P. Biane; T. Brady). The isomorphism maps a partition to
  the product of the cycles that run through its parts in increasing order.
* `TopComb.AbsoluteOrder.nonempty_orderIso_Iic`: the same for every permutation of `n` elements with
  only one cycle.
* `TopComb.AbsoluteOrder.card_Iic_eq_catalan`: this interval has `catalan n` elements.

## References

* P. Biane, *Some properties of crossings and partitions*, Discrete Math. 175 (1997), 41–53.
* T. Brady, *A partial order on the symmetric group and new K(π, 1)'s for the braid groups*,
  Adv. Math. 161 (2001), 20–40.
* D. Armstrong, *Generalized noncrossing partitions and combinatorics of Coxeter groups*,
  arXiv:math/0611106.
-/

@[expose] public section

open Finset TauCeti Equiv Equiv.Perm

namespace TopComb

/-! ### The rank of a join of partitions -/

/-- The rank function of the partition lattice is subadditive for joins. -/
theorem partitionRank_sup_le {V : Type*} [Finite V] (r t : Setoid V) :
    partitionRank (r ⊔ t) ≤ partitionRank r + partitionRank t := by
  induction hn : partitionRank t generalizing t with
  | zero =>
    have : t = ⊥ := by
      by_contra h
      have := partitionRank_strictMono (bot_lt_iff_ne_bot.2 h)
      omega
    rw [this, sup_bot_eq]
    exact Nat.le_add_right _ _
  | succ n ih =>
    have hne : ⊥ < t := bot_lt_iff_ne_bot.2 (by
      rintro rfl
      rw [partitionRank_bot] at hn
      omega)
    obtain ⟨t', -, ht'⟩ := exists_le_covBy_of_lt hne
    obtain ⟨a, b, hab, rfl⟩ := covBy_iff_exists_mergeBlocks.1 ht'
    rw [partitionRank_mergeBlocks hab] at hn
    have h₁ := ih t' (by omega)
    have h₂ : r ⊔ mergeBlocks t' a b ≤ mergeBlocks (r ⊔ t') a b :=
      sup_le (le_sup_left.trans (le_mergeBlocks _ a b)) (mergeBlocks_le_iff.2
        ⟨le_sup_right.trans (le_mergeBlocks _ a b), mergeBlocks_rel _ a b⟩)
    refine (partitionRank_strictMono.monotone h₂).trans ?_
    by_cases h : (r ⊔ t') a b
    · have : mergeBlocks (r ⊔ t') a b ≤ r ⊔ t' := mergeBlocks_le_iff.2 ⟨le_rfl, h⟩
      have := partitionRank_strictMono.monotone this
      omega
    · rw [partitionRank_mergeBlocks h]
      omega

/-! ### The absolute length -/

section Length

variable {α β : Type*} {σ τ ρ : Perm α}

/-- **The absolute length of a permutation**: the number of elements minus the number of cycles,
where the fixed points are counted as cycles. -/
noncomputable def absoluteLength (σ : Perm α) : ℕ := Nat.card α - orbitCount σ

theorem absoluteLength_eq_partitionRank (σ : Perm α) :
    absoluteLength σ = partitionRank (SameCycle.setoid σ) := by
  rw [absoluteLength, orbitCount_def]
  rfl

@[simp] theorem absoluteLength_one : absoluteLength (1 : Perm α) = 0 := by
  rw [absoluteLength, orbitCount_one, Nat.sub_self]

@[simp] theorem absoluteLength_inv (σ : Perm α) : absoluteLength σ⁻¹ = absoluteLength σ := by
  rw [absoluteLength, orbitCount_inv, absoluteLength]

theorem absoluteLength_conj (g σ : Perm α) :
    absoluteLength (g * σ * g⁻¹) = absoluteLength σ := by
  rw [absoluteLength, orbitCount_conj, absoluteLength]

theorem absoluteLength_permCongr (e : α ≃ β) (σ : Perm α) :
    absoluteLength (e.permCongr σ) = absoluteLength σ := by
  rw [absoluteLength, orbitCount_permCongr, absoluteLength, Nat.card_congr e]

/-- A permutation maps every element to a related one if this holds for one step. -/
theorem setoid_sameCycle_le {t : Setoid α} (h : ∀ x, t x (σ x)) : SameCycle.setoid σ ≤ t := by
  have h₁ : ∀ (n : ℕ) x, t x ((σ ^ n) x) := by
    intro n
    induction n with
    | zero => exact fun x => t.refl' x
    | succ n ih =>
      intro x
      rw [pow_succ', Perm.mul_apply]
      exact t.trans' (ih x) (h _)
  rintro x y ⟨i, rfl⟩
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast]
    exact h₁ n x
  · have := h₁ n ((σ ^ (-(n : ℤ))) x)
    rw [zpow_neg, zpow_natCast, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [zpow_neg, zpow_natCast]
    exact t.symm' this

/-- The cycles of a product are contained in the join of the partitions into cycles. -/
theorem setoid_sameCycle_mul_le (σ τ : Perm α) :
    SameCycle.setoid (σ * τ) ≤ SameCycle.setoid σ ⊔ SameCycle.setoid τ := by
  refine setoid_sameCycle_le fun x => Setoid.trans' _ (y := τ x) ?_ ?_
  · exact (le_sup_right : SameCycle.setoid τ ≤ _) (show SameCycle τ x (τ x) from
      sameCycle_apply_right.2 (SameCycle.refl τ x))
  · exact (le_sup_left : SameCycle.setoid σ ≤ _) (show SameCycle σ (τ x) (σ (τ x)) from
      sameCycle_apply_right.2 (SameCycle.refl σ _))

variable [Finite α]

theorem absoluteLength_add_orbitCount (σ : Perm α) :
    absoluteLength σ + orbitCount σ = Nat.card α := Nat.sub_add_cancel σ.orbitCount_le_card

@[simp] theorem absoluteLength_eq_zero_iff : absoluteLength σ = 0 ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ absoluteLength_one⟩
  have h₁ : SameCycle.setoid σ = ⊥ := by
    by_contra h'
    have := partitionRank_strictMono (bot_lt_iff_ne_bot.2 h')
    rw [absoluteLength_eq_partitionRank] at h
    omega
  refine Equiv.ext fun x => ?_
  have h₂ : SameCycle.setoid σ x (σ x) := sameCycle_apply_right.2 (SameCycle.refl σ x)
  rw [h₁] at h₂
  exact h₂.symm

/-- The absolute length is subadditive. -/
theorem absoluteLength_mul_le (σ τ : Perm α) :
    absoluteLength (σ * τ) ≤ absoluteLength σ + absoluteLength τ := by
  have h := orbitCount_mul_add_orbitCount_le_orbitCount_add_card (σ * τ) τ⁻¹
  rw [mul_inv_cancel_right, orbitCount_inv] at h
  have h₁ := absoluteLength_add_orbitCount σ
  have h₂ := absoluteLength_add_orbitCount τ
  have h₃ := absoluteLength_add_orbitCount (σ * τ)
  omega

/-- **The absolute length is the least number of transpositions** with product `σ`. -/
theorem isLeast_absoluteLength [DecidableEq α] (σ : Perm α) :
    IsLeast {m | ∃ l : List (Perm α), (∀ τ ∈ l, τ.IsSwap) ∧ l.prod = σ ∧ l.length = m}
      (absoluteLength σ) := σ.isLeast_card_sub_orbitCount

end Length

/-! ### The absolute order -/

/-- **The symmetric group as a poset with the absolute order.** -/
def AbsoluteOrder (α : Type*) : Type _ := Perm α

namespace AbsoluteOrder

variable {α β : Type*} [Finite α] [Finite β]

/-- The element of the absolute order given by a permutation. -/
def of : Perm α ≃ AbsoluteOrder α := Equiv.refl _

/-- The permutation given by an element of the absolute order. -/
def val : AbsoluteOrder α ≃ Perm α := Equiv.refl _

omit [Finite α] in
@[simp] theorem val_of (σ : Perm α) : val (of σ) = σ := rfl

omit [Finite α] in
@[simp] theorem of_val (σ : AbsoluteOrder α) : of (val σ) = σ := rfl

instance : PartialOrder (AbsoluteOrder α) where
  le σ τ := absoluteLength (val σ) + absoluteLength ((val σ)⁻¹ * val τ) = absoluteLength (val τ)
  le_refl σ := by simp
  le_trans σ τ ρ h h' := by
    have h₁ := absoluteLength_mul_le ((val σ)⁻¹ * val τ) ((val τ)⁻¹ * val ρ)
    have h₂ := absoluteLength_mul_le (val σ) ((val σ)⁻¹ * val ρ)
    rw [mul_inv_cancel_left] at h₂
    rw [mul_assoc, mul_inv_cancel_left] at h₁
    omega
  le_antisymm σ τ h h' := by
    have h₁ : absoluteLength ((val σ)⁻¹ * val τ) = 0 := by omega
    exact val.injective (inv_mul_eq_one.1 (absoluteLength_eq_zero_iff.1 h₁))

variable {σ τ : AbsoluteOrder α}

theorem le_iff : σ ≤ τ ↔
    absoluteLength (val σ) + absoluteLength ((val σ)⁻¹ * val τ) = absoluteLength (val τ) := Iff.rfl

instance : OrderBot (AbsoluteOrder α) where
  bot := of 1
  bot_le σ := le_iff.2 (by simp)

@[simp] theorem val_bot : val (⊥ : AbsoluteOrder α) = 1 := rfl

/-- **The absolute order and the cycles**: if `σ ≤ τ`, every cycle of `σ` is contained in a cycle of
`τ`. -/
theorem sameCycle_of_le (h : σ ≤ τ) {x y : α} (hxy : (val σ).SameCycle x y) :
    (val τ).SameCycle x y := by
  have h₁ := setoid_sameCycle_mul_le (val σ) ((val σ)⁻¹ * val τ)
  rw [mul_inv_cancel_left] at h₁
  have h₂ := partitionRank_sup_le (SameCycle.setoid (val σ))
    (SameCycle.setoid ((val σ)⁻¹ * val τ))
  rw [← absoluteLength_eq_partitionRank, ← absoluteLength_eq_partitionRank, le_iff.1 h,
    absoluteLength_eq_partitionRank] at h₂
  have h₃ := eq_of_le_of_not_lt h₁ fun h' => (partitionRank_strictMono h').not_ge h₂
  have h₄ : SameCycle.setoid (val σ) ≤ SameCycle.setoid (val τ) := h₃ ▸ le_sup_left
  exact h₄ hxy

/-- A bijection of the sets gives an isomorphism of the absolute orders. -/
def permCongr (e : α ≃ β) : AbsoluteOrder α ≃o AbsoluteOrder β where
  toEquiv := e.permCongr
  map_rel_iff' {σ τ} := by
    change absoluteLength (e.permCongr (val σ)) + absoluteLength ((e.permCongr (val σ))⁻¹ *
      e.permCongr (val τ)) = absoluteLength (e.permCongr (val τ)) ↔ _
    have h : (e.permCongr (val σ))⁻¹ * e.permCongr (val τ) =
        e.permCongr ((val σ)⁻¹ * val τ) := by
      rw [inv_mul_eq_iff_eq_mul]
      ext x
      simp [Equiv.permCongr_apply]
    rw [h, absoluteLength_permCongr, absoluteLength_permCongr, absoluteLength_permCongr]
    rfl

omit [Finite α] in
/-- Let `P ≤ Q` be noncrossing partitions with the permutations `p` and `q`. Then `p⁻¹ * q` is the
permutation of the partition into the Kreweras complements of `P` in the parts of `Q`. -/
theorem exists_formPerm_eq_inv_mul [LinearOrder α] {s : Finset α} {P Q : Finpartition s}
    (hP : P.IsNoncrossing) (h : P ≤ Q) : ∃ K : Finpartition s,
      K.formPerm = P.formPerm⁻¹ * Q.formPerm ∧
        K.parts.card + P.parts.card = s.card + Q.parts.card := by
  let R : ∀ B ∈ Q.parts, Finpartition B := fun B hB => P.restrict (Q.le hB)
  refine ⟨Q.bind fun B hB => (R B hB).kreweras, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ s
    · have hB := Q.part_mem.2 hx
      have hxB := Q.mem_part_self.2 hx
      have h₁ : (Q.bind fun B hB => (R B hB).kreweras).formPerm x =
          (R _ hB).kreweras.formPerm x := by
        rw [Finpartition.formPerm_apply, Finpartition.formPerm_apply,
          Finpartition.part_bind hB hxB]
      have h₂ : (⊤ : Finpartition (Q.part x)).formPerm x = Q.formPerm x := by
        rw [Finpartition.formPerm_apply, Finpartition.formPerm_apply, Finpartition.part_top hxB]
      have hy : Q.formPerm x ∈ Q.part x := Q.formPerm_apply_mem_part hx
      have hys := Q.part_subset x hy
      have h₃ : (R _ hB).part (Q.formPerm x) = P.part (Q.formPerm x) := by
        rw [Finpartition.part_restrict _ _ hy, inter_eq_left,
          ← (Q.mem_part_iff_part_eq_part hys hx).1 hy]
        exact Finpartition.part_mono h _
      rw [h₁, (hP.restrict (Q.le hB)).formPerm_kreweras, Perm.mul_apply, Perm.mul_apply, h₂,
        Finpartition.formPerm_inv_apply, Finpartition.formPerm_inv_apply, h₃]
    · rw [Finpartition.formPerm_apply_of_notMem _ hx, Perm.mul_apply,
        Finpartition.formPerm_apply_of_notMem _ hx, eq_comm, Perm.inv_eq_iff_eq,
        Finpartition.formPerm_apply_of_notMem _ hx]
  · have h₁ : P.parts.card = ∑ B ∈ Q.parts.attach, (R B.1 B.2).parts.card := by
      conv_lhs => rw [← Finpartition.bind_restrict h]
      exact Finpartition.card_bind _
    rw [Finpartition.card_bind, h₁, ← sum_add_distrib]
    have h₂ : ∀ B ∈ Q.parts.attach,
        (R B.1 B.2).kreweras.parts.card + (R B.1 B.2).parts.card = B.1.card + 1 := fun B _ => by
      rw [add_comm]
      exact (hP.restrict (Q.le B.2)).card_parts_add_card_parts_kreweras
        (Q.nonempty_of_mem_parts B.2)
    rw [sum_congr rfl h₂, sum_add_distrib, sum_attach Q.parts fun B => B.card, Q.sum_card_parts,
      sum_const, card_attach, smul_eq_mul, mul_one]

/-- **Refinement of noncrossing partitions is the absolute order of their permutations.** -/
theorem formPerm_le_formPerm_iff [LinearOrder α] [Fintype α]
    {P Q : Finpartition (univ : Finset α)} (hP : P.IsNoncrossing) :
    of P.formPerm ≤ of Q.formPerm ↔ P ≤ Q := by
  constructor
  · intro h
    refine Finpartition.le_iff_forall_part_subset.2 fun x y hy => ?_
    have hx := P.part_nonempty.1 ⟨y, hy⟩
    exact (Finpartition.sameCycle_formPerm_iff Q hx).1
      (sameCycle_of_le h ((Finpartition.sameCycle_formPerm_iff P hx).2 hy))
  · intro h
    obtain ⟨K, hK, hc⟩ := exists_formPerm_eq_inv_mul hP h
    have h₁ (R : Finpartition (univ : Finset α)) :
        absoluteLength R.formPerm + R.parts.card = (univ : Finset α).card := by
      rw [← Finpartition.orbitCount_formPerm, absoluteLength_add_orbitCount, card_univ,
        Nat.card_eq_fintype_card]
    have h₂ := h₁ P
    have h₃ := h₁ Q
    have h₄ := h₁ K
    rw [le_iff, val_of, val_of, ← hK]
    omega

/-- **Noncrossing partitions and the absolute order.** Let `α` be a finite linear order and let `c`
be the cycle that runs through the elements of `α` in increasing order. The lattice of the
noncrossing partitions of `α` is isomorphic to the interval `[1, c]` of the absolute order of the
symmetric group. -/
noncomputable def orderIsoIicFormPerm (α : Type*) [LinearOrder α] [Fintype α] :
    TauCeti.NoncrossingPartition (univ : Finset α) ≃o
      Set.Iic (of (⊤ : Finpartition (univ : Finset α)).formPerm) :=
  RelIso.ofSurjective
    { toFun := fun P => ⟨of P.1.formPerm, (formPerm_le_formPerm_iff P.2).2 le_top⟩
      inj' := fun P Q h => Subtype.ext (Finpartition.formPerm_injective
        (congrArg (fun σ => val σ.1) h))
      map_rel_iff' := fun {P Q} => formPerm_le_formPerm_iff P.2 } (by
    rintro ⟨σ, hσ⟩
    have h₁ := le_iff.1 hσ
    rw [val_of] at h₁
    have h₂ := absoluteLength_add_orbitCount (val σ)
    have h₃ := absoluteLength_add_orbitCount
      ((val σ)⁻¹ * (⊤ : Finpartition (univ : Finset α)).formPerm)
    have h₄ := absoluteLength_add_orbitCount (⊤ : Finpartition (univ : Finset α)).formPerm
    obtain ⟨P, hP, h⟩ := Finpartition.exists_isNoncrossing_formPerm_eq (s := univ) (σ := val σ)
      (fun x hx => absurd (mem_univ x) hx) (by omega)
    exact ⟨⟨P, hP⟩, Subtype.ext (congrArg of h)⟩)

/-- **The theorem of Biane and Brady.** The lattice of the noncrossing partitions of `n` elements is
isomorphic to the interval `[1, c]` of the absolute order of the symmetric group, where `c` is the
cycle `(0 1 … n-1)`. A partition corresponds to the product of the cycles that run through its parts
in increasing order. (P. Biane, *Some properties of crossings and partitions*, 1997; T. Brady, *A
partial order on the symmetric group and new K(π, 1)'s for the braid groups*, 2001.) -/
noncomputable def noncrossingPartitionOrderIso (n : ℕ) :
    TauCeti.NoncrossingPartition (univ : Finset (Fin n)) ≃o Set.Iic (of (finRotate n)) :=
  (orderIsoIicFormPerm (Fin n)).trans (Set.orderIsoOfEq _ _ (by
    rw [Finpartition.formPerm_top_eq_finRotate]))

theorem val_noncrossingPartitionOrderIso {n : ℕ}
    (P : TauCeti.NoncrossingPartition (univ : Finset (Fin n))) :
    val (noncrossingPartitionOrderIso n P).1 = P.1.formPerm := rfl

/-- **The interval below a long cycle.** Let `α` have `n` elements and let `c` be a permutation of
`α` with only one cycle. Then the interval `[1, c]` of the absolute order is isomorphic to the
lattice of the noncrossing partitions of `n` elements. -/
theorem nonempty_orderIso_Iic {n : ℕ} (hn : Nat.card α = n) {c : Perm α}
    (hc : ∀ x y, c.SameCycle x y) :
    Nonempty (TauCeti.NoncrossingPartition (univ : Finset (Fin n)) ≃o Set.Iic (of c)) := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨f, hf⟩ : ∃ f : Fin n ≃ α, f.permCongr (finRotate n) = c := by
    let e : Fin n ≃ α := (finCongr hn.symm).trans (Finite.equivFin α).symm
    rcases n.eq_zero_or_pos with rfl | hpos
    · have := e.symm.isEmpty
      exact ⟨e, Equiv.ext fun x => isEmptyElim x⟩
    have : Nonempty α := ⟨e ⟨0, hpos⟩⟩
    have h : IsConj (e.permCongr (finRotate n)) c := by
      rw [partition_eq_of_isConj]
      have key : ∀ σ : Perm α, orbitCount σ = 1 → σ.partition.parts = {Fintype.card α} := by
        intro σ hσ
        rw [orbitCount_eq_card_parts_partition, Multiset.card_eq_one] at hσ
        obtain ⟨k, hk⟩ := hσ
        have := σ.partition.parts_sum
        rw [hk, Multiset.sum_singleton] at this
        rw [hk, this]
      refine Nat.Partition.ext ?_
      rw [key _ (orbitCount_eq_one_of_forall_sameCycle hc), key _ (by
        rw [orbitCount_permCongr, orbitCount_finRotate, ite_eq_right hpos.ne'])]
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    refine ⟨e.trans g, ?_⟩
    rw [← hg]
    ext x
    simp [Equiv.permCongr_apply]
  have hf' : permCongr f (of (finRotate n)) = of c := hf
  refine ⟨(noncrossingPartitionOrderIso n).trans
    { toEquiv := (permCongr f).toEquiv.subtypeEquiv fun σ => ?_
      map_rel_iff' := (permCongr f).le_iff_le }⟩
  change σ ≤ _ ↔ permCongr f σ ≤ _
  rw [← hf', (permCongr f).le_iff_le]

/-- **The number of elements of the interval `[1, c]`** for a permutation `c` of `n` elements with
only one cycle is the Catalan number `C n`. -/
theorem card_Iic_eq_catalan {n : ℕ} (hn : Nat.card α = n) {c : Perm α}
    (hc : ∀ x y, c.SameCycle x y) : Nat.card (Set.Iic (of c)) = catalan n := by
  obtain ⟨e⟩ := nonempty_orderIso_Iic hn hc
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
    TauCeti.NoncrossingPartition.card_fin_eq_catalan]

end AbsoluteOrder

end TopComb

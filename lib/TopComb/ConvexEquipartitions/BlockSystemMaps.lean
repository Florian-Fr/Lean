module

public import TopComb.ConvexEquipartitions.SubgroupMaps

@[expose] public section

/-!
# Equivariant maps from configuration spaces for groups with a block system

Let `H` be a subgroup of `𝔖_n` that preserves an equivalence relation `s` on the `n` points with at
least two classes, such that every element of `H` of prime order moves some point within its class.
For `d ≥ 2` there is an `H`-map from the space of `n` different points of `ℝ^d` to
`W_n^{⊕(d-1)} ∖ 0` (`exists_isSubgroupMap_injective_Wne_of_setoid`).

The reason is the following. The configuration space is contained in the space `F_s` of the tuples
whose points `x a` and `x b` are different for different equivalent `a` and `b`, a product of
configuration spaces. By the hypothesis `H` acts freely on `F_s`, and `F_s` has an equivariant model
of dimension `(d - 1)(n - e)`, where `e ≥ 2` is the number of the classes. This is less than
`(d - 1)(n - 1)`, the dimension of `W_n^{⊕(d-1)}`, so an affine map in general position has no
zeros.

In terms of the cells of the configuration space: `blockCell s p` is the restriction of the flag `p`
of total preorders to the equivalent pairs, and `blockComplex d s` consists of the images of the
chains of cells under `blockCell s`.

* `classRank`: the dimension of the stratum of `F_s` that belongs to `blockCell s p`; along a chain
  it is strictly monotone in `blockCell s p` (`blockCell_eq_of_classRank_eq`), and
  `card_le_of_mem_blockComplex` is the bound for the dimension;
* `eq_one_of_smul_blockCell`: the action is free;
* `freeCx_blockComplex`: the complex is a free `H`-complex.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456.
-/

noncomputable section

open Finset TopComb.TopObstruction

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ} (s : Setoid (Fin n))

/-! ### Flags restricted to the equivalent pairs -/

/-- Families of relations on `Fin n`, with the index set `Fin d`. -/
def RelFlag (d n : ℕ) : Type := Fin d → Fin n → Fin n → Prop

namespace RelFlag

instance : Finite (RelFlag d n) := inferInstanceAs (Finite (Fin d → Fin n → Fin n → Prop))

instance : Fintype (RelFlag d n) := Fintype.ofFinite _

instance : DecidableEq (RelFlag d n) := Classical.decEq _

/-- The permutations act on the relations. -/
instance : MulAction (Equiv.Perm (Fin n)) (RelFlag d n) where
  smul σ R := fun k a b => R k (σ⁻¹ a) (σ⁻¹ b)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_apply (σ : Equiv.Perm (Fin n)) (R : RelFlag d n) (k : Fin d) (a b : Fin n) :
    (σ • R) k a b = R k (σ⁻¹ a) (σ⁻¹ b) := rfl

end RelFlag

/-- The restriction of the preorders of a cell to the equivalent pairs of points. -/
def blockCell (p : Cell d n) : RelFlag d n := fun k a b => s a b ∧ p.R k a b

variable {s}

theorem blockCell_iff {p : Cell d n} {k : Fin d} {a b : Fin n} :
    blockCell s p k a b ↔ s a b ∧ p.R k a b := Iff.rfl

theorem blockCell_smul {σ : Equiv.Perm (Fin n)} (hσ : ∀ a b, s (σ⁻¹ a) (σ⁻¹ b) ↔ s a b)
    (p : Cell d n) : blockCell s (σ • p) = σ • blockCell s p := by
  funext k a b
  exact propext (and_congr_left' (hσ a b).symm)

/-! ### The rank -/

variable (s) in
/-- The number of the classes of the equivalent points in one block of the ordered partition of the
cell `p` with the index `k`. -/
def classCount (p : Cell d n) (k : Fin d) : ℕ := Nat.card (Quotient (blockSetoid p k ⊓ s))

variable (s) in
/-- The sum of the numbers `classCount s p k`. -/
def classRank (p : Cell d n) : ℕ := ∑ k, classCount s p k

theorem classCount_mono {p q : Cell d n} (h : p ≤ q) (k : Fin d) :
    classCount s p k ≤ classCount s q k :=
  Nat.card_le_card_of_surjective
    (Quotient.map id (inf_le_inf_right s (blockSetoid_le h k)))
    fun y => y.inductionOn fun a => ⟨Quotient.mk _ a, rfl⟩

/-- If the numbers of the classes agree, so do the classes. -/
theorem blockSetoid_inf_eq_of_classCount_eq {p q : Cell d n} (h : p ≤ q) {k : Fin d}
    (hk : classCount s p k = classCount s q k) : blockSetoid q k ⊓ s = blockSetoid p k ⊓ s := by
  have h0 := inf_le_inf_right s (blockSetoid_le h k)
  refine le_antisymm h0 fun a b hab => ?_
  have h1 : Function.Surjective (Quotient.map id h0) :=
    fun y => y.inductionOn fun a => ⟨Quotient.mk _ a, rfl⟩
  have h2 := h1.bijective_of_nat_card_le hk.ge
  exact Quotient.exact (h2.1 (Quotient.sound hab : Quotient.mk (blockSetoid p k ⊓ s) a = _))

/-- **Comparable cells of the same rank have the same restriction.** -/
theorem blockCell_eq_of_classRank_eq {p q : Cell d n} (h : p ≤ q)
    (hr : classRank s p = classRank s q) : blockCell s p = blockCell s q := by
  have h1 := (sum_eq_sum_iff_of_le fun k _ => classCount_mono (s := s) h k).1 hr
  have h2 : ∀ k a b, s a b → (blockSetoid q k a b ↔ blockSetoid p k a b) := by
    intro k a b hab
    have h3 : blockSetoid q k a b ∧ s a b ↔ blockSetoid p k a b ∧ s a b :=
      Setoid.ext_iff.1 (blockSetoid_inf_eq_of_classCount_eq h (h1 k (mem_univ k))) a b
    exact ⟨fun h4 => (h3.1 ⟨h4, hab⟩).1, fun h4 => (h3.2 ⟨h4, hab⟩).1⟩
  -- a pair that is separated in `p` is separated in `q` in the same way
  have h3 : ∀ k a b, s a b → p.Before k a b → q.Before k a b := by
    intro k a b hab hp
    refine (h k a b hp).resolve_right ?_
    rintro ⟨j, hj, h4⟩
    have h5 : blockSetoid p j a b := (blockSetoid_iff p j a b).2 fun i hi =>
      ⟨fun h6 => (hi.trans_lt hj).ne (hp.unique (Or.inl h6)).1,
        fun h6 => (hi.trans_lt hj).ne (hp.unique (Or.inr h6)).1⟩
    have h6 := (blockSetoid_iff q j a b).1 ((h2 j a b hab).2 h5) j le_rfl
    exact h4.elim h6.1 h6.2
  have h4 : ∀ k a b, s a b → (p.Before k a b ↔ q.Before k a b) := by
    intro k a b hab
    refine ⟨h3 k a b hab, fun hq => ?_⟩
    have hne : a ≠ b := by
      rintro rfl
      exact hq.1 ((q.total k a a).elim id id)
    obtain ⟨j, hj⟩ := p.exists_before hne
    obtain ⟨rfl, h5⟩ := hq.unique (hj.imp (h3 j a b hab) (h3 j b a (s.symm hab)))
    refine hj.resolve_right fun h6 => ?_
    exact h5.1 ((q.total j b a).resolve_right (h3 j b a (s.symm hab) h6).1)
  funext k a b
  refine propext (and_congr_right fun hab => ?_)
  rw [p.R_iff, q.R_iff]
  exact forall₂_congr fun j _ => not_congr (h4 j b a (s.symm hab))

/-- The rank is determined by the restriction. -/
theorem classRank_congr {p q : Cell d n} (h : blockCell s p = blockCell s q) :
    classRank s p = classRank s q := by
  refine sum_congr rfl fun k _ => ?_
  have h1 : ∀ a b, s a b → (p.R k a b ↔ q.R k a b) := fun a b hab => by
    have h2 := congrFun (congrFun (congrFun h k) a) b
    exact ⟨fun h3 => (h2 ▸ (⟨hab, h3⟩ : blockCell s p k a b) : blockCell s q k a b).2,
      fun h3 => (h2 ▸ (⟨hab, h3⟩ : blockCell s q k a b) : blockCell s p k a b).2⟩
  have h2 : blockSetoid p k ⊓ s = blockSetoid q k ⊓ s := Setoid.ext fun a b => by
    change (p.R k a b ∧ p.R k b a) ∧ s a b ↔ (q.R k a b ∧ q.R k b a) ∧ s a b
    exact and_congr_left fun hab => and_congr (h1 a b hab) (h1 b a (s.symm hab))
  rw [classCount, classCount, h2]

/-- The rank is invariant under the permutations that preserve the relation. -/
theorem classRank_smul {σ : Equiv.Perm (Fin n)} (hσ : ∀ a b, s (σ⁻¹ a) (σ⁻¹ b) ↔ s a b)
    (p : Cell d n) : classRank s (σ • p) = classRank s p := by
  refine sum_congr rfl fun k _ => (Nat.card_congr (Quotient.congr σ fun a b => ?_)).symm
  change (p.R k a b ∧ p.R k b a) ∧ s a b ↔
    (p.R k (σ.symm (σ a)) (σ.symm (σ b)) ∧ p.R k (σ.symm (σ b)) (σ.symm (σ a))) ∧ s (σ a) (σ b)
  rw [← hσ (σ a) (σ b)]
  change _ ↔ _ ∧ s (σ.symm (σ a)) (σ.symm (σ b))
  simp only [Equiv.symm_apply_apply]

theorem classCount_le (p : Cell d n) (k : Fin d) : classCount s p k ≤ n := by
  rw [classCount]
  simpa using Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := blockSetoid p k ⊓ s))

theorem card_quotient_le_classCount (p : Cell d n) (k : Fin d) :
    Nat.card (Quotient s) ≤ classCount s p k :=
  Nat.card_le_card_of_surjective (Quotient.map id (inf_le_right : blockSetoid p k ⊓ s ≤ s))
    fun y => y.inductionOn fun a => ⟨Quotient.mk _ a, rfl⟩

theorem classCount_last (p : Cell (d + 1) n) : classCount s p (Fin.last d) = n := by
  refine le_antisymm (classCount_le p _) ?_
  conv_lhs => rw [← blockCount_last p]
  exact Nat.card_le_card_of_surjective
    (Quotient.map id (inf_le_left : blockSetoid p (Fin.last d) ⊓ s ≤ _))
    fun y => y.inductionOn fun a => ⟨Quotient.mk _ a, rfl⟩

theorem classRank_mem_Icc (p : Cell (d + 1) n) :
    classRank s p ∈ Icc (d * Nat.card (Quotient s) + n) (d * n + n) := by
  rw [classRank, Fin.sum_univ_castSucc, classCount_last, mem_Icc]
  constructor
  · refine Nat.add_le_add_right ?_ n
    simpa using card_nsmul_le_sum univ (fun k : Fin d => classCount s p k.castSucc)
      (Nat.card (Quotient s)) fun k _ => card_quotient_le_classCount p _
  · refine Nat.add_le_add_right ?_ n
    simpa using sum_le_card_nsmul univ (fun k : Fin d => classCount s p k.castSucc) n
      fun k _ => classCount_le p _

/-! ### The complex -/

variable (d s) in
/-- The images of the chains of cells under `blockCell s`. -/
def blockComplex : Set (Finset (RelFlag d n)) :=
  {t | ∃ c ∈ cellComplex d n, c.image (blockCell s) = t}

/-- **The complex has at most the dimension `(d - 1)(n - e)`**, where `e` is the number of the
classes. -/
theorem card_le_of_mem_blockComplex {t : Finset (RelFlag (d + 1) n)}
    (ht : t ∈ blockComplex (d + 1) s) : t.card ≤ d * (n - Nat.card (Quotient s)) + 1 := by
  obtain ⟨c, hc, rfl⟩ := ht
  let r : RelFlag (d + 1) n → ℕ := Function.extend (blockCell s) (classRank s) 0
  have hr : ∀ p : Cell (d + 1) n, r (blockCell s p) = classRank s p := fun p =>
    Function.FactorsThrough.extend_apply (fun _ _ h => classRank_congr h) 0 p
  have h1 : (c.image (blockCell s)).card ≤
      (Icc (d * Nat.card (Quotient s) + n) (d * n + n)).card := by
    refine card_le_card_of_injOn r (fun u hu => ?_) fun u hu v hv h => ?_
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hu
      rw [hr]
      exact classRank_mem_Icc p
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hu)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hv)
      rw [hr, hr] at h
      rcases hc.2.total (mem_coe.2 hp) (mem_coe.2 hq) with h2 | h2
      · exact blockCell_eq_of_classRank_eq h2 h
      · exact (blockCell_eq_of_classRank_eq h2 h.symm).symm
  refine h1.trans ?_
  rw [Nat.card_Icc, Nat.mul_sub]
  omega

variable {H : Subgroup (Equiv.Perm (Fin n))}

/-- A group that preserves a relation reflects it. -/
theorem setoid_inv_smul_iff (hs : ∀ σ ∈ H, ∀ a b, s a b → s (σ a) (σ b)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ H) (a b : Fin n) : s (σ⁻¹ a) (σ⁻¹ b) ↔ s a b :=
  ⟨fun h => by simpa using hs σ hσ _ _ h, hs σ⁻¹ (H.inv_mem hσ) a b⟩

/-- **The action on the restricted flags is free** if every element of prime order moves some point
within its class. -/
theorem eq_one_of_smul_blockCell (hs : ∀ σ ∈ H, ∀ a b, s a b → s (σ a) (σ b))
    (hfree : ∀ σ ∈ H, (orderOf σ).Prime → ∃ a, σ a ≠ a ∧ s (σ a) a) {p : Cell d n}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ H) (h : σ • blockCell s p = blockCell s p) : σ = 1 := by
  by_contra h1
  obtain ⟨l, hl, hdvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 h1)
  obtain ⟨τ, hτH, hτ, hτl⟩ : ∃ τ ∈ H, τ • blockCell s p = blockCell s p ∧ orderOf τ = l :=
    ⟨σ ^ (orderOf σ / l), H.pow_mem hσ _,
      (MulAction.stabilizer (Equiv.Perm (Fin n)) (blockCell s p)).pow_mem h _,
      orderOf_pow_orderOf_div (orderOf_pos σ).ne' hdvd⟩
  obtain ⟨a, ha, hsa⟩ := hfree τ hτH (hτl ▸ hl)
  -- the preorders are invariant on the class of `a`
  have hR : ∀ k x y, s x y → p.R k x y → p.R k (τ x) (τ y) := by
    intro k x y hxy hk
    have h2 : (τ • blockCell s p) k (τ x) (τ y) := by
      change blockCell s p k (τ.symm (τ x)) (τ.symm (τ y))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ⟨hxy, hk⟩
    rw [hτ] at h2
    exact h2.2
  have h2 : ∀ m : ℕ, s ((τ ^ m) (τ a)) ((τ ^ m) a) := fun m =>
    hs _ (H.pow_mem hτH m) _ _ hsa
  have hup : ∀ k, p.R k a (τ a) → ∀ m : ℕ, p.R k ((τ ^ m) a) ((τ ^ m) (τ a)) := by
    intro k hk m
    induction m with
    | zero => exact hk
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact hR k _ _ (s.symm (h2 m)) ih
  have hdown : ∀ k, p.R k (τ a) a → ∀ m : ℕ, p.R k ((τ ^ m) (τ a)) ((τ ^ m) a) := by
    intro k hk m
    induction m with
    | zero => exact hk
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact hR k _ _ (h2 m) ih
  have hcomm : ∀ m : ℕ, (τ ^ m) (τ a) = (τ ^ (m + 1)) a := fun m => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  have hup' : ∀ k, p.R k a (τ a) → ∀ m : ℕ, p.R k (τ a) ((τ ^ (m + 1)) a) := by
    intro k hk m
    induction m with
    | zero => simpa using (p.total k (τ a) (τ a)).elim id id
    | succ m ih => exact p.trans k _ _ _ ih (hcomm (m + 1) ▸ hup k hk (m + 1))
  have hdown' : ∀ k, p.R k (τ a) a → ∀ m : ℕ, p.R k ((τ ^ (m + 1)) a) (τ a) := by
    intro k hk m
    induction m with
    | zero => simpa using (p.total k (τ a) (τ a)).elim id id
    | succ m ih => exact p.trans k _ _ _ (hcomm (m + 1) ▸ hdown k hk (m + 1)) ih
  have hord : (τ ^ (orderOf τ - 1 + 1)) a = a := by
    rw [Nat.sub_add_cancel (orderOf_pos τ), pow_orderOf_eq_one, Equiv.Perm.one_apply]
  refine ha (p.separates _ _ fun k => ?_)
  rcases p.total k a (τ a) with hk | hk
  · have h3 := hup' k hk (orderOf τ - 1)
    rw [hord] at h3
    exact ⟨h3, hk⟩
  · have h3 := hdown' k hk (orderOf τ - 1)
    rw [hord] at h3
    exact ⟨hk, h3⟩

/-- No face contains two different elements of one orbit. -/
theorem smul_eq_of_mem_blockComplex (hs : ∀ σ ∈ H, ∀ a b, s a b → s (σ a) (σ b))
    {t : Finset (RelFlag d n)} (ht : t ∈ blockComplex d s) {u : RelFlag d n} (hu : u ∈ t)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ H) (hσu : σ • u ∈ t) : σ • u = u := by
  obtain ⟨c, hc, rfl⟩ := ht
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
  obtain ⟨q, hq, h⟩ := mem_image.1 hσu
  have hσ' := setoid_inv_smul_iff hs hσ
  have h1 : classRank s q = classRank s p := by
    rw [← classRank_smul hσ' p]
    exact classRank_congr (h.trans (blockCell_smul hσ' p).symm)
  rw [← h]
  rcases hc.2.total (mem_coe.2 hp) (mem_coe.2 hq) with h2 | h2
  · exact (blockCell_eq_of_classRank_eq h2 h1.symm).symm
  · exact blockCell_eq_of_classRank_eq h2 h1

/-- **The images of the chains of cells form a free complex** for the group `H`. -/
theorem freeCx_blockComplex (hs : ∀ σ ∈ H, ∀ a b, s a b → s (σ a) (σ b))
    (hfree : ∀ σ ∈ H, (orderOf σ).Prime → ∃ a, σ a ≠ a ∧ s (σ a) a) :
    AKS.FreeCx H (blockComplex d s) where
  nonempty := by
    rintro _ ⟨c, hc, rfl⟩
    exact hc.1.image _
  down := by
    rintro _ ⟨c, hc, rfl⟩ t ht hne
    obtain ⟨c', hc', rfl⟩ := subset_image_iff.1 ht
    exact ⟨c', freeCx_cellComplex.down c hc c' (by exact_mod_cast hc') (image_nonempty.1 hne), rfl⟩
  inv := by
    rintro σ _ ⟨c, hc, rfl⟩
    refine ⟨AKS.fAct (σ : Equiv.Perm (Fin n)) c, freeCx_cellComplex.inv _ c hc, ?_⟩
    rw [AKS.fAct, AKS.fAct, map_eq_image, map_eq_image, image_image, image_image]
    exact image_congr fun p _ => blockCell_smul (setoid_inv_smul_iff hs σ.2) p
  free := by
    intro σ t ht h
    obtain ⟨u, hu⟩ : t.Nonempty := by
      obtain ⟨c, hc, rfl⟩ := ht
      exact hc.1.image _
    have h1 : ((σ⁻¹ : H) : Equiv.Perm (Fin n)) • u ∈ t := by
      have h2 := AKS.mem_fAct (π := σ) (c := t) (u := u)
      rw [h] at h2
      exact h2.1 hu
    have h2 := smul_eq_of_mem_blockComplex hs ht hu (σ⁻¹).2 h1
    obtain ⟨c, -, rfl⟩ := ht
    obtain ⟨p, -, rfl⟩ := mem_image.1 hu
    exact inv_eq_one.1 (Subtype.ext (eq_one_of_smul_blockCell hs hfree (σ⁻¹).2 h2))

/-! ### Affine maps in general position -/

/-- A simplexwise linear map that factors through a map of the vertices has no zero in a point if
the values at the images of the vertices of its support are linearly independent. -/
theorem linMap_comp_ne_zero {U U' V : Type*} [Fintype U] [Fintype U'] [DecidableEq U']
    [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : U → U') {y : U' → V} {q : U → ℝ}
    (hq : ∑ u, q u = 1)
    (hli : ∀ (k : ℕ) (w : Fin k → U'), k ≤ ((supp q).image φ).card → Function.Injective w →
      (∀ i, w i ∈ (supp q).image φ) → LinearIndependent ℝ fun i => y (w i)) :
    linMap (fun u => y (φ u)) q ≠ 0 := by
  let q' : U' → ℝ := fun v => ∑ u, if φ u = v then q u else 0
  have h1 : linMap (fun u => y (φ u)) q = linMap y q' := by
    simp only [linMap, q', Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  have h2 : ∑ v, q' v = 1 := by
    rw [← hq, Finset.sum_comm]
    simp
  have h3 : supp q' ⊆ (supp q).image φ := by
    intro v hv
    have hv' : ∑ u, (if φ u = v then q u else 0) ≠ 0 := (mem_supp (x := q')).1 hv
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
    obtain ⟨h4, h5⟩ := ite_ne_right_iff.1 hu
    exact mem_image.2 ⟨u, mem_supp.2 h5, h4⟩
  rw [h1]
  exact linMap_ne_zero h2 fun w hw hws => hli _ w (card_le_card h3) hw fun i => h3 (hws i)

/-- For a group with a block system as in `exists_isSubgroupMap_injective_Wne_of_setoid`, there is
an equivariant map from the complex of cells to `W_n^{⊕(d-1)} ∖ 0`. -/
theorem exists_isSubgroupMap_cellComplex_Wne_of_setoid (hd : 2 ≤ d)
    (hs : ∀ σ ∈ H, ∀ a b, s a b → s (σ a) (σ b)) (hs2 : ∃ a b, ¬s a b)
    (hfree : ∀ σ ∈ H, (orderOf σ).Prime → ∃ a, σ a ≠ a ∧ s (σ a) a) :
    ∃ f : (Cell d n → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSubgroupMap H AKS.pAct tupAct (Realization (cellComplex d n)) (Wne n (d - 1)) f := by
  classical
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨a, b, hab⟩ := hs2
  have he : 2 ≤ Nat.card (Quotient s) := by
    have : Nontrivial (Quotient s) :=
      ⟨Quotient.mk _ a, Quotient.mk _ b, fun h => hab (Quotient.exact h)⟩
    exact Finite.one_lt_card
  have hen : Nat.card (Quotient s) ≤ n := by
    simpa using Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := s))
  obtain ⟨m, hm⟩ : ∃ m, (n - 1) * c = m + 1 :=
    ⟨(n - 1) * c - 1, (Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))).symm⟩
  let B : Module.Basis (Fin (m + 1)) ℝ (Wsub n c) :=
    Module.finBasisOfFinrankEq ℝ _ (by rw [finrank_Wsub (by omega), hm])
  let ρ : H →* (Wsub n c ≃L[ℝ] Wsub n c) := (AKS.wsubRep (r := n) (d := c)).comp H.subtype
  obtain ⟨y, hy, hli, -, -⟩ := exists_generic B ρ (freeCx_blockComplex (d := c + 1) hs hfree)
    (fun t ht u hu σ hσ => smul_eq_of_mem_blockComplex hs ht hu σ.2 hσ) ∅ (by simp)
  let φ : Cell (c + 1) n → RelFlag (c + 1) n := blockCell s
  have hφ : ∀ (σ : H) (p : Cell (c + 1) n), y (φ (σ • p)) = ρ σ (y (φ p)) := fun σ p => by
    rw [← hy]
    exact congrArg y (blockCell_smul (setoid_inv_smul_iff hs σ.2) p)
  refine ⟨fun q => (linMap (fun p => y (φ p)) q : Wsub n c),
    (continuous_subtype_val.comp (continuous_linMap _)).continuousOn, fun q hq => ?_,
    fun σ hσ q _ => ?_⟩
  · refine ⟨mem_Wsub.1 (Subtype.prop _), fun h => ?_⟩
    have hmem : (supp q).image φ ∈ blockComplex (c + 1) s := ⟨_, hq.2.2, rfl⟩
    refine linMap_comp_ne_zero φ hq.2.1 (fun k w hk hw hwi => ?_) (Subtype.ext h)
    refine hli _ hmem k w (hk.trans ((card_le_of_mem_blockComplex hmem).trans ?_)) hw hwi
    rw [← hm]
    obtain ⟨x, hx⟩ : ∃ x, n - 1 = (n - Nat.card (Quotient s)) + (x + 1) :=
      ⟨Nat.card (Quotient s) - 2, by omega⟩
    have hc : 1 ≤ c * (x + 1) := Nat.mul_pos (by omega) (Nat.succ_pos x)
    rw [hx, mul_comm _ c, Nat.mul_add]
    omega
  · exact congrArg Subtype.val (linMap_pAct ρ hφ ⟨σ, hσ⟩ q)

/-- **Equivariant maps for groups with a block system.** Let `d ≥ 2`, and let `H ≤ 𝔖_n` preserve an
equivalence relation `s` on the `n` points that has at least two classes, such that every element of
`H` of prime order moves some point within its class. Then there is an `H`-map from the space of `n`
different points of `ℝ^d` to `W_n^{⊕(d-1)} ∖ 0`. Points with coordinates `Fin d → ℝ`. -/
theorem exists_isSubgroupMap_injective_Wne_of_setoid (hd : 2 ≤ d)
    (hs : ∀ σ ∈ H, ∀ a b, s a b → s (σ a) (σ b)) (hs2 : ∃ a b, ¬s a b)
    (hfree : ∀ σ ∈ H, (orderOf σ).Prime → ∃ a, σ a ≠ a ∧ s (σ a) a) :
    ∃ f : (Fin n → Fin d → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSubgroupMap H tupAct tupAct {x | Function.Injective x} (Wne n (d - 1)) f := by
  obtain ⟨f, hf⟩ := exists_isSubgroupMap_cellComplex_Wne_of_setoid hd hs hs2 hfree
  exact ⟨_, hf.comp (isSrMap_modelMap.isSubgroupMap H)⟩

/-- **Equivariant maps for groups with a block system**, to the unit sphere of `W_n^{⊕(d-1)}`, for
points of the Euclidean space `ℝ^d`. -/
theorem exists_isSubgroupMap_conf_SW_of_setoid (hd : 2 ≤ d)
    (hs : ∀ σ ∈ H, ∀ a b, s a b → s (σ a) (σ b)) (hs2 : ∃ a b, ¬s a b)
    (hfree : ∀ σ ∈ H, (orderOf σ).Prime → ∃ a, σ a ≠ a ∧ s (σ a) a) :
    ∃ f : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ,
      IsSubgroupMap H tupAct tupAct {x | Function.Injective x} (SW n (d - 1)) f := by
  obtain ⟨f, hf⟩ := exists_isSubgroupMap_injective_Wne_of_setoid hd hs hs2 hfree
  exact exists_isSubgroupMap_SW_iff.2 ⟨_, hf.comp (isSrMap_conf_coordinates.isSubgroupMap H)⟩

end TopComb.ConvexEquipartitions

end

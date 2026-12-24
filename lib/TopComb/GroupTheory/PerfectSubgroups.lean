module

public import TopComb.BurnsideRing.Idempotents
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Schreier

/-!
# Perfect subgroups of extensions of abelian groups by finite groups

Let `T` be an abelian normal subgroup of finite index `m` in a group `G`.

* `TopComb.exists_section_pow_index_eq_one`: if every element of `T` has an `m`-th root in `T`, then
  `G → G/T` has a section whose factor set has values of order dividing `m`.
* `TopComb.exists_finite_supplement`: for a multiple `N` of `m` there is a subgroup `E` with
  `E T = G`, with `t ^ N = 1` for `t ∈ E ∩ T`, and which contains all `t ∈ T` with `t ^ N = 1`.
* `TopComb.exists_perfect_subgroup_card_ge`: if `G/C(T)` is not solvable, then the orders of the
  finite perfect subgroups of `G` are not bounded, provided that `T` is divisible, has finite
  `N`-torsion for all `N`, and the commutators of the torsion elements of `T` with every element
  outside `C(T)` form an infinite set.
* `TopComb.finite_commutator_of_finiteIndex_central`: a group with a central subgroup of finite
  index has a finite commutator subgroup (I. Schur).
-/

@[expose] public section

open scoped commutatorElement Pointwise

namespace TopComb

section Section

variable {G : Type*} [Group G] (T : Subgroup G) [T.Normal] [T.FiniteIndex]

/-- **Sections with torsion factor set.** Let `T` be an abelian normal subgroup of finite index `m`
in `G` such that every element of `T` has an `m`-th root in `T`. Then `G → G/T` has a section `s`
for which the elements `s x * s y * (s (x * y))⁻¹` have order dividing `m`. -/
theorem exists_section_pow_index_eq_one (hcomm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hdiv : ∀ t ∈ T, ∃ r ∈ T, r ^ T.index = t) :
    ∃ s : G ⧸ T → G, (∀ x, (s x : G ⧸ T) = x) ∧
      ∀ x y, (s x * s y * (s (x * y))⁻¹) ^ T.index = 1 := by
  classical
  let _ : CommGroup T := { (inferInstance : Group T) with
    mul_comm := fun a b ↦ Subtype.ext (hcomm a a.2 b b.2) }
  let _ : Fintype (G ⧸ T) := T.fintypeQuotientOfFiniteIndex
  have hm : T.index = Fintype.card (G ⧸ T) := by rw [Subgroup.index, Nat.card_eq_fintype_card]
  let σ : G ⧸ T → G := Quotient.out
  have hσ : ∀ x, (σ x : G ⧸ T) = x := fun x ↦ Quotient.out_eq x
  let c : G ⧸ T → G ⧸ T → T := fun x y ↦ ⟨σ x * σ y * (σ (x * y))⁻¹, by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hσ, hσ, hσ, mul_inv_cancel]⟩
  let α : G ⧸ T → T →* T := fun x ↦ (MulAut.conjNormal (σ x)).toMonoidHom
  have hα : ∀ x t, ((α x t : T) : G) = σ x * t * (σ x)⁻¹ := fun x t ↦ rfl
  have hc : ∀ x y, ((c x y : T) : G) = σ x * σ y * (σ (x * y))⁻¹ := fun x y ↦ rfl
  have hcc : ∀ x y z, c x y * c (x * y) z = α x (c y z) * c x (y * z) := fun x y z ↦ by
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hα, hc, hc, hc, hc, mul_assoc x y z]
    group
  let b : G ⧸ T → T := fun x ↦ ∏ z, c x z
  have hb : ∀ x y, c x y ^ T.index * b (x * y) = α x (b y) * b x := fun x y ↦ by
    have h1 : ∏ z, c x (y * z) = b x := Equiv.prod_comp (Equiv.mulLeft y) (c x)
    rw [← h1, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_congr rfl fun z _ ↦ hcc x y z,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hm]
  have hroot : ∀ x, ∃ a : T, a ^ T.index = b x := fun x ↦ by
    obtain ⟨r, hr, hrb⟩ := hdiv (b x) (b x).2
    exact ⟨⟨r, hr⟩, Subtype.ext hrb⟩
  choose a ha using hroot
  have h1 : ∀ x, (((a x : T) : G) : G ⧸ T) = 1 := fun x ↦ (QuotientGroup.eq_one_iff _).2 (a x).2
  refine ⟨fun x ↦ ((a x : T) : G)⁻¹ * σ x, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, hσ, inv_one, one_mul]
  · have h2 : ((a x : T) : G)⁻¹ * σ x * (((a y : T) : G)⁻¹ * σ y) *
        (((a (x * y) : T) : G)⁻¹ * σ (x * y))⁻¹ =
          (((a x)⁻¹ * (α x (a y))⁻¹ * c x y * a (x * y) : T) : G) := by
      push_cast
      rw [hα, hc]
      group
    have h3 : ((a x)⁻¹ * (α x (a y))⁻¹ * c x y * a (x * y)) ^ T.index = 1 := by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, ← map_pow, ha, ha, ha, mul_assoc, hb]
      group
    change (((a x : T) : G)⁻¹ * σ x * (((a y : T) : G)⁻¹ * σ y) *
      (((a (x * y) : T) : G)⁻¹ * σ (x * y))⁻¹) ^ T.index = 1
    rw [h2, ← Subgroup.coe_pow, h3, Subgroup.coe_one]

/-- **Finite supplements of abelian normal subgroups.** Let `T` be an abelian normal subgroup of
finite index `m` in `G` such that every element of `T` has an `m`-th root in `T`, let `N` be a
multiple of `m`, and suppose that `T` has only finitely many elements `t` with `t ^ N = 1`. Then
there is a finite subgroup `E` of `G` which contains these elements and satisfies `E T = G`. -/
theorem exists_finite_supplement (hcomm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hdiv : ∀ t ∈ T, ∃ r ∈ T, r ^ T.index = t) {N : ℕ} (hN : T.index ∣ N)
    (hfin : {t | t ∈ T ∧ t ^ N = 1}.Finite) :
    ∃ E : Subgroup G, Finite E ∧ (∀ t ∈ T, t ^ N = 1 → t ∈ E) ∧ E ⊔ T = ⊤ := by
  obtain ⟨s, hs, hsm⟩ := exists_section_pow_index_eq_one T hcomm hdiv
  have hmem : ∀ g : G, g * (s g)⁻¹ ∈ T := fun g ↦ by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, mul_inv_cancel]
  have hconj : ∀ g t : G, t ^ N = 1 → (g * t * g⁻¹) ^ N = 1 := fun g t h ↦ by
    rw [conj_pow, h]
    group
  have hmul : ∀ a ∈ T, ∀ b ∈ T, a ^ N = 1 → b ^ N = 1 → (a * b) ^ N = 1 := fun a ha b hb h h' ↦ by
    rw [(show Commute a b from hcomm a ha b hb).mul_pow, h, h', one_mul]
  have hcT : ∀ x y, s x * s y * (s (x * y))⁻¹ ∈ T := fun x y ↦ by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hs, hs, hs, mul_inv_cancel]
  have hcN : ∀ x y, (s x * s y * (s (x * y))⁻¹) ^ N = 1 := fun x y ↦ by
    obtain ⟨k, rfl⟩ := hN
    rw [pow_mul, hsm, one_pow]
  have h1T : s 1 ∈ T := (QuotientGroup.eq_one_iff _).1 (hs 1)
  have h1N : s 1 ^ N = 1 := by
    have h := hcN 1 1
    rwa [mul_one, mul_inv_cancel_right] at h
  let E : Subgroup G :=
    { carrier := {g | (g * (s g)⁻¹) ^ N = 1}
      one_mem' := by
        change (1 * (s 1)⁻¹) ^ N = 1
        rw [one_mul, inv_pow, h1N, inv_one]
      mul_mem' := fun {g h} hg hh ↦ by
        change (g * h * (s ((g * h : G) : G ⧸ T))⁻¹) ^ N = 1
        have h1 : g * h * (s ((g * h : G) : G ⧸ T))⁻¹ =
            g * (s g)⁻¹ * (s g * (h * (s h)⁻¹) * (s g)⁻¹ *
              (s g * s h * (s ((g : G ⧸ T) * h))⁻¹)) := by
          rw [QuotientGroup.mk_mul]
          group
        rw [h1]
        have h2 : s g * (h * (s h)⁻¹) * (s g)⁻¹ ∈ T := ‹T.Normal›.conj_mem _ (hmem h) _
        exact hmul _ (hmem g) _ (T.mul_mem h2 (hcT _ _)) hg
          (hmul _ h2 _ (hcT _ _) (hconj _ _ hh) (hcN _ _))
      inv_mem' := fun {g} hg ↦ by
        change (g⁻¹ * (s ((g⁻¹ : G) : G ⧸ T))⁻¹) ^ N = 1
        have h1 : g⁻¹ * (s ((g⁻¹ : G) : G ⧸ T))⁻¹ =
            (s (g⁻¹ : G ⧸ T) * (g * (s g)⁻¹) * (s (g⁻¹ : G ⧸ T))⁻¹ *
              (s (g⁻¹ : G ⧸ T) * s g * (s ((g : G ⧸ T)⁻¹ * g))⁻¹ * s 1))⁻¹ := by
          rw [inv_mul_cancel, QuotientGroup.mk_inv]
          group
        have h2 : s (g⁻¹ : G ⧸ T) * (g * (s g)⁻¹) * (s (g⁻¹ : G ⧸ T))⁻¹ ∈ T :=
          ‹T.Normal›.conj_mem _ (hmem g) _
        rw [h1, inv_pow, inv_eq_one]
        exact hmul _ h2 _ (T.mul_mem (hcT _ _) h1T) (hconj _ _ hg)
          (hmul _ (hcT _ _) _ h1T (hcN _ _) h1N) }
  have hE : ∀ g, g ∈ E ↔ (g * (s g)⁻¹) ^ N = 1 := fun g ↦ Iff.rfl
  refine ⟨E, ?_, fun t ht htN ↦ ?_, ?_⟩
  · have : Finite (G ⧸ T) := inferInstance
    refine ((hfin.image2 (fun t x ↦ t * s x) (Set.finite_univ (α := G ⧸ T))).subset
      fun g hg ↦ ?_).to_subtype
    exact ⟨g * (s g)⁻¹, ⟨hmem g, hg⟩, g, trivial, by group⟩
  · rw [hE, (QuotientGroup.eq_one_iff t).2 ht]
    exact hmul _ ht _ (T.inv_mem h1T) htN (by rw [inv_pow, h1N, inv_one])
  · refine eq_top_iff.2 fun g _ ↦ ?_
    have h1 : s g ∈ E := by
      rw [hE, hs, mul_inv_cancel, one_pow]
    have h2 : g = g * (s g)⁻¹ * s g := by group
    rw [h2]
    exact mul_mem (Subgroup.mem_sup_right (hmem g)) (Subgroup.mem_sup_left h1)

end Section

section Perfect

variable {G : Type*} [Group G]

/-- The terms of the derived series of the whole group. -/
theorem derivedIter_top (n : ℕ) : derivedIter (⊤ : Subgroup G) n = Subgroup.derivedSeries G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivedIter_succ, ih, Subgroup.derivedSeries_succ]

/-- A finite subgroup `E` has a perfect subgroup `P` which is a term of the derived series of `E`
and lies in all terms of the derived series. -/
theorem exists_derivedIter_perfect (E : Subgroup G) [Finite E] :
    ∃ n, ⁅derivedIter E n, derivedIter E n⁆ = derivedIter E n := by
  have h : (⊤ : Subgroup E).map E.subtype = E := by
    rw [← MonoidHom.range_eq_map, E.range_subtype]
  refine ⟨Nat.card E, ?_⟩
  rw [← derivedIter_succ, ← congrArg (derivedIter · (Nat.card E + 1)) h,
    ← congrArg (derivedIter · (Nat.card E)) h]
  rw [derivedIter_map, derivedIter_map, derivedIter_stable]

/-- Let `T` be a normal subgroup of finite index in `G` for which `G/C(T)` is not solvable.
Then there is an element `q` outside the centralizer `C(T)` whose class in `G/T` lies in all terms
of the derived series of `G/T`. -/
theorem exists_mem_derivedIter_quotient (T : Subgroup G) [T.Normal] [T.FiniteIndex]
    (hsol : ¬ Group.IsSolvable (G ⧸ Subgroup.centralizer (T : Set G))) :
    ∃ q : G, q ∉ Subgroup.centralizer (T : Set G) ∧
      ∀ n, (q : G ⧸ T) ∈ derivedIter (⊤ : Subgroup (G ⧸ T)) n := by
  by_contra! hq
  have : Finite (G ⧸ T) := inferInstance
  refine hsol ((Group.isSolvable_def _).2 ⟨Nat.card (G ⧸ T), ?_⟩)
  have htop : (⊤ : Subgroup G).map (QuotientGroup.mk' (Subgroup.centralizer (T : Set G))) = ⊤ :=
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  have htop' : (⊤ : Subgroup G).map (QuotientGroup.mk' T) = ⊤ :=
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  rw [← derivedIter_top, ← htop, derivedIter_map, eq_bot_iff]
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_bot]
  refine (QuotientGroup.eq_one_iff g).2 ?_
  by_contra hgC
  obtain ⟨n, hn⟩ := hq g hgC
  have h1 : (g : G ⧸ T) ∈ derivedIter (⊤ : Subgroup (G ⧸ T)) (Nat.card (G ⧸ T)) := by
    rw [← htop', derivedIter_map]
    exact ⟨g, hg, rfl⟩
  refine hn ?_
  rcases le_total n (Nat.card (G ⧸ T)) with h | h
  · exact derivedIter_antitone _ h h1
  · rwa [derivedIter_eq_solvableResidual _ h]

/-- **Perfect subgroups of large order.** Let `T` be an abelian normal subgroup of finite index `m`
in `G` for which `G/C(T)` is not solvable. Suppose that every element of `T` has an `m`-th root in
`T`, that `T` has only finitely many elements `t` with `t ^ N = 1` for each `N > 0`, and that for
every `q` outside `C(T)` the commutators `t * q * t⁻¹ * q⁻¹` with elements `t` of finite order in
`T` form an infinite set. Then the orders of the finite perfect subgroups of `G` are not bounded. -/
theorem exists_perfect_subgroup_card_ge (T : Subgroup G) [T.Normal] [T.FiniteIndex]
    (hcomm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hdiv : ∀ t ∈ T, ∃ r ∈ T, r ^ T.index = t)
    (hfin : ∀ N, 0 < N → {t | t ∈ T ∧ t ^ N = 1}.Finite)
    (hsol : ¬ Group.IsSolvable (G ⧸ Subgroup.centralizer (T : Set G)))
    (hinf : ∀ q ∉ Subgroup.centralizer (T : Set G),
      ((fun t ↦ t * q * t⁻¹ * q⁻¹) '' {t | t ∈ T ∧ IsOfFinOrder t}).Infinite) (B : ℕ) :
    ∃ P : Subgroup G, Finite P ∧ ⁅P, P⁆ = P ∧ B ≤ Nat.card P := by
  classical
  obtain ⟨q, hqC, hq⟩ := exists_mem_derivedIter_quotient T hsol
  obtain ⟨S, hS, hSB⟩ := (hinf q hqC).exists_subset_card_eq B
  choose! f hf using fun x (hx : x ∈ S) ↦ hS (Finset.mem_coe.2 hx)
  let N := T.index * ∏ x ∈ S, orderOf (f x)
  have hN : 0 < N := Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    (Finset.prod_pos fun x hx ↦ (hf x hx).1.2.orderOf_pos)
  obtain ⟨E, hE, hTE, hET⟩ := exists_finite_supplement T hcomm hdiv (N := N) (dvd_mul_right _ _)
    (hfin N hN)
  obtain ⟨n, hn⟩ := exists_derivedIter_perfect E
  have hPE : derivedIter E n ≤ E := derivedIter_antitone E (Nat.zero_le n)
  have hEtop : E.map (QuotientGroup.mk' T) = ⊤ := by
    have h1 : (E ⊔ T).map (QuotientGroup.mk' T) = E.map (QuotientGroup.mk' T) := by
      rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]
    rw [← h1, hET]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  obtain ⟨p, hp, hpq⟩ : ∃ p ∈ derivedIter E n, (p : G ⧸ T) = q := by
    have h1 := hq n
    rw [← hEtop, derivedIter_map] at h1
    exact h1
  have hconj : ∀ e ∈ E, ∀ x ∈ derivedIter E n, e * x * e⁻¹ ∈ derivedIter E n := fun e he x hx ↦ by
    have h1 : MulAut.conj e • E = E := Subgroup.conj_smul_eq_self_of_mem he
    have h2 := derivedIter_conj e E n
    rw [h1] at h2
    rw [h2]
    exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj e) _ hx
  have : Finite (derivedIter E n) := Finite.of_injective _ (Subgroup.inclusion_injective hPE)
  refine ⟨derivedIter E n, this, hn, ?_⟩
  have hsub : (S : Set G) ⊆ derivedIter E n := fun x hx ↦ by
    obtain ⟨⟨hfT, hfo⟩, hfx⟩ := hf x hx
    have h1 : f x ∈ E := hTE _ hfT (by
      refine orderOf_dvd_iff_pow_eq_one.1 (Dvd.dvd.mul_left ?_ _)
      exact Finset.dvd_prod_of_mem (fun x ↦ orderOf (f x)) hx)
    have h2 : f x * p * (f x)⁻¹ * p⁻¹ ∈ derivedIter E n :=
      mul_mem (hconj _ h1 _ hp) (inv_mem hp)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ T, p = q * t :=
      ⟨q⁻¹ * p, QuotientGroup.eq.1 hpq.symm, by group⟩
    have h3 : f x * (q * t) * (f x)⁻¹ * (q * t)⁻¹ = f x * q * (f x)⁻¹ * q⁻¹ := by
      have h4 : t * (f x)⁻¹ * t⁻¹ = (f x)⁻¹ := by
        rw [hcomm t ht _ (T.inv_mem hfT)]
        group
      calc f x * (q * t) * (f x)⁻¹ * (q * t)⁻¹ = f x * q * (t * (f x)⁻¹ * t⁻¹) * q⁻¹ := by group
        _ = _ := by rw [h4]
    rw [h3] at h2
    exact hfx ▸ h2
  rw [← hSB, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- **Theorem of Schur.** If the elements of a subgroup `T` of finite index in `G` commute with the
elements of the subgroup `C`, then the commutator subgroup of `C` is finite. -/
theorem finite_commutator_of_finiteIndex_central (T C : Subgroup G) [T.FiniteIndex]
    (hC : ∀ t ∈ T, ∀ c ∈ C, t * c = c * t) : Finite (⁅C, C⁆ : Subgroup G) := by
  have : Finite (G ⧸ T) := inferInstance
  have h1 : (commutatorSet C).Finite := by
    have h2 : ∀ c c' : C, c⁻¹ * c' ∈ T.subgroupOf C → ∀ x : C, ⁅c, x⁆ = ⁅c', x⁆ ∧
        ⁅x, c⁆ = ⁅x, c'⁆ := fun c c' h x ↦ by
      obtain ⟨t, ht, rfl⟩ : ∃ t : C, (t : G) ∈ T ∧ c' = c * t := ⟨c⁻¹ * c', h, by group⟩
      have h3 : ∀ y : C, t * y = y * t := fun y ↦ Subtype.ext (hC t ht y y.2)
      have h4 : t * x * t⁻¹ = x := by rw [h3 x]; group
      have h5 : t * x⁻¹ * t⁻¹ = x⁻¹ := by rw [h3 x⁻¹]; group
      simp only [commutatorElement_def]
      constructor
      · calc c * x * c⁻¹ * x⁻¹ = c * (t * x * t⁻¹) * c⁻¹ * x⁻¹ := by rw [h4]
          _ = _ := by group
      · calc x * c * x⁻¹ * c⁻¹ = x * c * (t * x⁻¹ * t⁻¹) * c⁻¹ := by rw [h5]
          _ = _ := by group
    have h6 : Finite (C ⧸ T.subgroupOf C) := inferInstance
    refine (Set.finite_range fun p : (C ⧸ T.subgroupOf C) × (C ⧸ T.subgroupOf C) ↦
      ⁅p.1.out, p.2.out⁆).subset ?_
    rintro _ ⟨x, y, rfl⟩
    refine ⟨(x, y), ?_⟩
    have h7 := (h2 _ _ (QuotientGroup.eq.1 (Quotient.out_eq (x : C ⧸ T.subgroupOf C)))
      (Quotient.out (y : C ⧸ T.subgroupOf C))).1
    have h8 := (h2 _ _ (QuotientGroup.eq.1 (Quotient.out_eq (y : C ⧸ T.subgroupOf C))) x).2
    exact h7.trans h8
  have : Finite (commutatorSet C) := h1.to_subtype
  have h9 : ⁅C, C⁆ = (_root_.commutator C).map C.subtype := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, C.range_subtype]
  rw [h9]
  exact Finite.of_surjective _ (C.subtype.subgroupMap_surjective (_root_.commutator C))

end Perfect

end TopComb
